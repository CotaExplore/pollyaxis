/** Source-derived syntax interfaces only. Types, callable selection and proof authority are separate. */
import type { SyntaxNode, ParseDiagnostic, ParseResult } from './ast.ts';
import { GroupingEnvironment, LOGICAL_GROUPS, LOGICAL_EDGES, LOGICAL_OPERATORS,
  type SyntaxOperator, type SyntaxGroup, type Fixity } from './grouping.ts';

export type DependencySyntaxModule={node:SyntaxNode;source:string};
export type ExternalSyntaxModule = {
  name:string; groups:SyntaxGroup[]; operators:SyntaxOperator[];
  exports:Record<string,string>; precedence:[string,string][];
};
type Binding = {origin:string;kind:string;node?:SyntaxNode;scope:Scope;namespace?:string};
type Scope = {id:string;parent?:Scope;items:SyntaxNode[];bindings:Map<string,Binding[]>;imports:SyntaxNode[];exports:SyntaxNode[]};
export type SyntaxInterfaces = {
  environment?:GroupingEnvironment; diagnostics:ParseDiagnostic[];
  scopes:Map<SyntaxNode,Scope>; operators:Map<string,SyntaxOperator>;
  candidates:(chain:SyntaxNode,occurrence:SyntaxNode)=>SyntaxOperator[]|undefined;
};
function flatten(items:SyntaxNode[]):SyntaxNode[] {
  return items.flatMap(n=>n.kind==='recursive'?[n,...flatten(n.items??[])]:[n]);
}
const last=(name:string)=>name.split('::').at(-1)!;

export function collectSyntaxInterfaces(tree:ParseResult, external:ExternalSyntaxModule[]=[], normalize:(text:string)=>string=x=>x, dependencies:DependencySyntaxModule[]=[],sourceIdentity?:string):SyntaxInterfaces {
  const diagnostics:ParseDiagnostic[]=[],modules=new Map<string,Scope>(),scopes=new Map<SyntaxNode,Scope>();
  const groups=new Map(LOGICAL_GROUPS.map(g=>[g.origin,g])),operators=new Map<string,SyntaxOperator>();
  const edges:[string,string][]=[...LOGICAL_EDGES];
  const origins=new Map<SyntaxNode,string>();
  const mark=(node:SyntaxNode,source:string)=>{origins.set(node,source);for(const child of node.children??[])mark(child,source);};
  dependencies.forEach(d=>mark(d.node,d.source));
  const allItems=[...tree.items,...dependencies.map(d=>d.node)];
  const report=(node:SyntaxNode,code:string,message:string,judgement:ParseDiagnostic['judgement']='established-invalidity')=>
    diagnostics.push({code,message,span:node.span,phase:'syntax',judgement,...(origins.has(node)?{source:origins.get(node)}:{})});
  function makeScope(id:string,items:SyntaxNode[],parent?:Scope,names:string[]=[]):Scope {
    const flat=flatten(items),scope:Scope={id,parent,items:flat,bindings:new Map(),imports:flat.filter(n=>n.kind==='import'),exports:flat.filter(n=>n.kind==='export')};
    const add=(name:string,b:Binding)=>scope.bindings.set(name,[...(scope.bindings.get(name)??[]),b]);
    for(const n of flat)if(n.name&&n.kind!=='module')add(n.name,{origin:`${id}::${n.name}`,kind:n.kind,node:n,scope});
    for(const name of names)add(name,{origin:`${id}::${name}`,kind:'bound',scope});
    return scope;
  }
  const root=makeScope(sourceIdentity===undefined?'$source':`unit:${sourceIdentity}`,tree.items.filter(n=>n.kind!=='module'));
  for(const item of allItems)if(item.kind==='module') {
    if(modules.has(item.name!))report(item,'E_SYNTAX_MODULE','Duplicate module cannot supply unique syntax metadata');
    else modules.set(item.name!,makeScope(item.name!,item.items??[]));
  }
  const externalByName=new Map<string,ExternalSyntaxModule>();
  for(const m of external) {
    if(externalByName.has(m.name))throw new Error('Duplicate external syntax module '+m.name);
    externalByName.set(m.name,m);
    for(const g of m.groups) {
      const old=groups.get(g.origin);if(old&&old.association!==g.association)throw new Error('Conflicting supplied syntax group '+g.origin);
      groups.set(g.origin,g);
    }
    for(const op of m.operators)operators.set(op.origin,op);
    edges.push(...m.precedence);
  }
  const seen=new Set<Scope>();
  function assign(n:SyntaxNode,scope:Scope):void {
    if(n.kind==='module')scope=modules.get(n.name!)??scope;
    else if(n.kind==='local')scope=makeScope(`${scope.id}::local@${n.span.start}`,n.items??[],scope);
    else if(['fn','predicate','operation','lambda','proof','external-evidence','callable-descriptor','operator-declaration','external','record','variant','alias','relation','constructor'].includes(n.kind)) {
      const names=[...(n.parameters??[]),...(n.genericParameters??[])].flatMap(p=>p.name?[p.name]:[]);
      if(n.kind==='proof'||n.kind==='external-evidence'||n.kind==='relation')for(const child of n.children??[]) {
        if(child.kind==='proof-assumptions')names.push(...(child.children??[]).flatMap(p=>p.name?[p.name]:[]));
        else if(['evidence-step','term','condition','observation'].includes(child.kind)&&child.name)names.push(child.name);
      }
      scope=makeScope(`${scope.id}::${n.name??n.kind}@${n.span.start}`,[],scope,names);
    }
    if(n.kind==='quantifier') {
      scopes.set(n,scope);const [binder,domain,body]=n.children!;
      assign(domain,scope);assign(body,makeScope(`${scope.id}::quantifier@${n.span.start}`,[],scope,[binder.name!]));return;
    }
    if(n.kind==='match-arm') {
      const payload=(n.children??[]).find(x=>x.kind==='pattern-bindings');
      const names=(payload?.children??[]).filter(x=>x.name!=='_'||x.escaped).flatMap(x=>x.name?[x.name]:[]);
      scope=makeScope(`${scope.id}::arm@${n.span.start}`,[],scope,names);
    }
    scopes.set(n,scope);seen.add(scope);
    for(const child of n.children??[])assign(child,scope);
  }
  for(const item of allItems)assign(item,root);
  seen.add(root);for(const scope of modules.values())seen.add(scope);
  // Resolve only names supplying syntax metadata; ordinary bindings block name fallback.
  function distinct(bindings:Binding[]):Binding[]{return [...new Map(bindings.map(b=>[b.origin,b])).values()];}
  function publicName(moduleName:string,name:string,active:Set<string>):Binding[]|undefined {
    if(moduleName==='Logic'&&!modules.has(moduleName)&&!externalByName.has(moduleName)) {
      const origin=`Logic::${name}`;
      return name!=='Implies'&&groups.has(origin)?[{origin,kind:'group-declaration',scope:root}]:[];
    }
    const scope=modules.get(moduleName),ext=externalByName.get(moduleName);
    if(!scope) {
      if(!ext)return undefined;
      const origin=ext.exports[name];if(!origin)return [];
      return [{origin,kind:groups.has(origin)?'group-declaration':operators.has(origin)?'operator-declaration':'external',scope:root}];
    }
    const key=`public:${moduleName}:${name}`;if(active.has(key))return [];
    const next=new Set(active).add(key),results:Binding[]=[];let unknown=false;
    for(const exp of scope.exports)for(const entry of exp.children??[])if((entry.alias??last(entry.name!))===name) {
      const found=resolve(scope,entry.name!,next,true);
      if(found===undefined)unknown=true;else results.push(...found);
    }
    return unknown?undefined:distinct(results);
  }
  function local(scope:Scope,name:string,active:Set<string>):{found:boolean;values:Binding[]|undefined} {
    const results=[...(scope.bindings.get(name)??[])];let matched=results.length>0,unknown=false;
    for(const imp of scope.imports) {
      if(imp.category==='namespace') {
        if((imp.alias??last(imp.namespace!))===name) {
          matched=true;results.push({origin:`namespace:${imp.namespace}`,kind:'namespace',namespace:imp.namespace,scope});
        }
      } else {
        const list=(imp.children??[]).find(n=>n.kind==='import-list');
        for(const entry of list?.children??[])if((entry.alias??last(entry.name!))===name) {
          matched=true;const found=publicPath(imp.namespace!,entry.name!.split('::'),active);
          if(found===undefined)unknown=true;else results.push(...found);
        }
      }
    }
    return {found:matched,values:unknown?undefined:distinct(results)};
  }
  function publicPath(moduleName:string,parts:string[],active:Set<string>):Binding[]|undefined {
    const found=publicName(moduleName,parts[0],active);
    if(found===undefined||parts.length===1)return found;
    const out:Binding[]=[];
    for(const b of found)if(b.kind==='namespace') {
      const rest=publicPath(b.namespace!,parts.slice(1),active);if(rest===undefined)return undefined;out.push(...rest);
    }
    return distinct(out);
  }
  function resolve(scope:Scope,name:string,active=new Set<string>(),own=false):Binding[]|undefined {
    const key=`lookup:${scope.id}:${name}:${own}`;if(active.has(key))return [];
    const next=new Set(active).add(key),parts=name.split('::');
    for(let s:Scope|undefined=scope;s;s=s.parent) {
      const found=local(s,parts[0],next);
      if(found.found) {
        if(found.values===undefined||parts.length===1)return found.values;
        const out:Binding[]=[];
        for(const b of found.values)if(b.kind==='namespace') {
          const f=publicPath(b.namespace!,parts.slice(1),next);if(f===undefined)return undefined;out.push(...f);
        }
        return distinct(out);
      }
    }
    if(parts.length===1)return [];
    const out:Binding[]=[];let unknown=false,matched=false;
    let owner=scope;while(owner.parent)owner=owner.parent;
    for(let split=1;split<parts.length;split++) {
      const moduleName=parts.slice(0,split).join('::');
      if(!modules.has(moduleName)&&!externalByName.has(moduleName)&&moduleName!=='Logic')continue;
      matched=true;
      const f=moduleName===owner.id?resolve(owner,parts.slice(split).join('::'),next,true):publicPath(moduleName,parts.slice(split),next);
      if(f===undefined)unknown=true;else out.push(...f);
    }
    if(!matched)return undefined;
    return unknown?undefined:distinct(out);
  }
  function oneGroup(scope:Scope,name:string,node:SyntaxNode):string|undefined {
    const result=resolve(scope,name);
    if(result?.length===1&&result[0].kind==='group-declaration')return result[0].origin;
    report(node,'E_GROUP_INTERFACE',`Grouping reference ${name} is not established uniquely`,result===undefined?'unresolved':'established-invalidity');return undefined;
  }
  const declarationScopes=[root,...modules.values()];
  for(const scope of declarationScopes)for(const n of scope.items)if(n.kind==='group-declaration') {
    if(!['left','right','none'].includes(n.association??'')){report(n,'E_ASSOCIATION','Association must be left, right or none');continue;}
    if((scope.bindings.get(n.name!)?.length??0)!==1){report(n,'E_GROUP_INTERFACE','Duplicate grouping origin');continue;}
    groups.set(`${scope.id}::${n.name}`,{origin:`${scope.id}::${n.name}`,association:n.association as SyntaxGroup['association']});
  }
  for(const scope of declarationScopes)for(const n of scope.items) {
    if(n.kind==='precedence') {
      const refs=(n.children??[]).filter(x=>x.kind==='reference');
      const a=oneGroup(scope,refs[0].value!,n),b=oneGroup(scope,refs[1].value!,n);
      if(a&&b)edges.push([a,b]);
    } else if(n.kind==='operator-declaration') {
      const group=oneGroup(scope,n.groupName!,n);
      if(group)operators.set(`${scope.id}::${n.name}`,{origin:`${scope.id}::${n.name}`,glyph:normalize(n.value!),fixity:n.fixity as Fixity,group});
    }
  }
  let environment:GroupingEnvironment|undefined;
  try{environment=new GroupingEnvironment([...groups.values()],edges);}
  catch(error){const n=tree.items[0]??{kind:'source',span:tree.span};report(n,'E_PRECEDENCE',(error as Error).message);}
  function candidates(chain:SyntaxNode,occurrence:SyntaxNode):SyntaxOperator[]|undefined {
    if(!occurrence.qualifier&&LOGICAL_OPERATORS.some(o=>o.glyph===occurrence.value))return LOGICAL_OPERATORS.filter(o=>o.glyph===occurrence.value);
    const scope=scopes.get(chain)??root;
    if(occurrence.qualifier) {
      const qualifier=occurrence.qualifier, parts=qualifier.split('::');
      let moduleNames:string[]=[];
      const qualified=(bindings:Binding[],remaining:string[]):Binding[]|undefined=>{
        if(bindings.length!==1)return bindings;
        const b=bindings[0];if(!remaining.length)return bindings;
        return b.kind==='namespace'?publicPath(b.namespace!,remaining,new Set()):[];
      };
      let blocked=false;let interpretations:Binding[]=[];
      for(let s:Scope|undefined=scope;s;s=s.parent) {
        const bound=local(s,parts[0],new Set());if(!bound.found)continue;
        blocked=true;if(bound.values===undefined)return undefined;
        const found=qualified(bound.values,parts.slice(1));if(found===undefined)return undefined;interpretations=found;break;
      }
      if(!blocked){
        for(let split=1;split<=parts.length;split++){
          const name=parts.slice(0,split).join('::');
          if(!modules.has(name)&&!externalByName.has(name))continue;
          if(split===parts.length)interpretations.push({origin:`namespace:${name}`,kind:'namespace',scope:root,namespace:name});
          else {const x=publicPath(name,parts.slice(split),new Set());if(x===undefined)return undefined;interpretations.push(...x);}
        }
        if(!interpretations.length)return undefined;
      }
      interpretations=distinct(interpretations);
      if(interpretations.length>1){
        report(occurrence,'E_NAMESPACE_AMBIGUOUS',`Several namespace interpretations compete for ${qualifier}`,'established-ambiguity');return [];
      }
      if(blocked&&!interpretations.length||interpretations.some(b=>b.kind!=='namespace')){
        report(occurrence,'E_OPERATOR_NAMESPACE',`The visible binding for ${qualifier} does not resolve to an operator namespace`);return [];
      }
      moduleNames=interpretations.filter(b=>b.kind==='namespace').map(b=>b.namespace!);
      const out:SyntaxOperator[]=[];
      let owner=scope;while(owner.parent)owner=owner.parent;
      for(const moduleName of moduleNames) {
        const m=modules.get(moduleName),ext=externalByName.get(moduleName);
        if(!m&&!ext)return undefined;
        if(m&&m.id===owner.id){
          // A hierarchical module name grants no access to a different module's private declarations.
          for(const declaration of m.items)if(declaration.kind==='operator-declaration'){
            const op=operators.get(`${m.id}::${declaration.name}`);if(op&&op.glyph===occurrence.value)out.push(op);
          }
          continue;
        }
        const names=m?m.exports.flatMap(x=>(x.children??[]).map(e=>e.alias??last(e.name!))):Object.keys(ext!.exports);
        for(const name of names) {
          const found=publicName(moduleName,name,new Set());if(found===undefined)return undefined;
          for(const b of found){const op=operators.get(b.origin);if(op&&op.glyph===occurrence.value)out.push(op);}
        }
      }
      return [...new Map(out.map(op=>[op.origin,op])).values()];
    }
    const out:SyntaxOperator[]=[];let incomplete=false;
    for(let s:Scope|undefined=scope;s;s=s.parent) {
      for(const n of s.items)if(n.kind==='operator-declaration'&&normalize(n.value??'')===occurrence.value) {
        const op=operators.get(`${s.id}::${n.name}`);if(op)out.push(op);else incomplete=true;
      }
      for(const imp of s.imports)if(imp.category==='selected') {
        const list=(imp.children??[]).find(n=>n.kind==='import-list');
        for(const entry of list?.children??[])if(entry.activation) {
          const found=publicPath(imp.namespace!,entry.name!.split('::'),new Set());
          if(found===undefined){incomplete=true;continue;}
          for(const b of found){const op=operators.get(b.origin);if(op&&op.glyph===occurrence.value)out.push(op);}
        }
      }
    }
    return incomplete?undefined:[...new Map(out.map(op=>[op.origin,op])).values()];
  }
  return {environment,diagnostics,scopes,operators,candidates};
}
