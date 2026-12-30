/** Source-linked, bounded mathematical checking for the adopted Appendix D and F rules.
 * It preserves unsupported obligations; it cannot authorise general execution.
 */
import type {SyntaxNode} from './ast.ts';
import {BindingGraph,type BindingSymbol} from './bindings.ts';
import type {SourceProcessingResult,SourceOptions} from './source-pipeline.ts';
import {checkProgramme,prepareProgrammeSources,type StaticResult,type StaticObligation} from './static-checker.ts';
import {snapshotInterfaces,standardInterfaces,standardOrigin,interfaceDigest,STANDARD_REVISION,evaluateNativeInterface,evaluateNativeCallback,parseNativeNumericLiteral,nativeValueType,nativeValueTerm,evaluateNativeTerm,nativeInterfaceAuthority,nativeEqualityInterface,type NativeValue,type NativeEvaluation,type NativeConsumer,type NativeCallback,type NativeReference,type InterfaceEnvironment} from './interfaces.ts';
import {createHash} from 'node:crypto';
import type {Unicode18Tables} from './unicode18-profile.ts';
import {diagnostic,linkCause,type Diagnostic} from './diagnostics.ts';
import {entail,truth,falsity,termVariables,atomsOf,freeVariables,formulaEqual,formulaKey,formulaScopes,termEqual,domainKey,substituteFormula,substituteTerm,SubstitutionError,validateFormula,validateTerm,type Formula,type Decision,type Term,type VariableTerm,type DomainReference} from './propositions.ts';
import {checkContract,checkCallableView,clauseFormationGoal,checkClauseFormation,type ClauseFormationTarget,type ClauseFormationCertificate,type ClauseFormationEvidence,type ContractMode,type CallableObservationContract} from './contracts.ts';
import {verifyProof,trustedSchemaStatement,wellFoundedStatement,domainCoverageStatement,coinductionStatement,instantiateStatement,instantiateDerivedFormula,normaliseProofFormula,type ProofNode,type ProofRule,type ProofResult,type ProofContext,type ProofData,type DerivedRule,type TrustedSchema} from './proof-kernel.ts';
import {observationDemand,externalDeclarationDemand,standardDemandProviders,constructorObservationFormula,assessObservation,demandRequirements,demandUseKey,demandTerm,substituteDemand,validateDemand,resolveDemandValue,resolveDemandApplication,bindDemandCall,type DemandOptions,type DemandResult,type DemandBindings,type DemandArgument,type DemandProvider,type Demand,type DemandGoverningRule} from './observation-demand.ts';
import {searchProviderEquationWitnesses,type ProviderEquationWitness} from './provider-observation-equations.ts';
import {decideFiniteQuantifier,evaluateEvidence,verifyEvidenceTransfer,type FiniteDomain,type EvidenceSnapshot,type ScopedFact,type ScopedInference,type EvidenceTransfer,type TransferVerification,type TransferResult} from './evidence.ts';
import {verifyCertificate,verifyTypedCertificate,CERTIFICATE_SCHEMA,TYPED_CERTIFICATE_SCHEMA,type CertificateOutcome} from './certificate-codec.ts';
import type {SourceSpan} from './source.ts';
import {termKey,substitute,termOrigins,kindKey,atom,application,callable,rigid,TYPE,type TypeTerm,type GenericParameter} from './types.ts';
import {resolveOperator,type OperatorCandidate,type OperatorSelection,type ScopedOperatorEvidence,type OperatorApplicabilityProof,type OperatorEquivalenceCertificate} from './operators.ts';
import {installOperatorApplications,elaborateOperatorTree,type SourceOperatorRequest,type OperatorTree} from './source-operators.ts';
import {evaluateDimensionalInterface,evaluateDimensionalIndex,observeDimensionalValue,resolveDimensionalObject,bindDimensionalObject,admittedAxisReference,dimensionalHandleOrigin,isDimensionalObject,sameDimensionalSpace,sameDimensionalConstruction,dimensionalResultToNative,checkDimensionalClaim,observeDimensionalMembers,type DimensionalEnvironment,type DimensionalBinding,type DimensionalSpace} from './dimensions.ts';
import {inspectSourceRecursion,sourceRecursionCarrierFinality,observeSourceRecursion,sourceRecursionDemand,sourceRecursionCondition,sourceRecursionImportedCallable,sourceRecursionEntryOrigin,type SourceRecursionOptions,type SourceRecursionReport,type SourceRecursionGroup,type SourceRecursionObservation,type SourceRecursionArgument,type SourceRecursionNativeConsumer} from './source-recursion.ts';
import type {RetainedInvocationEvidence} from './source-callback-contract.ts';
import {recursionJson} from './recursion-certificates.ts';
import {validateProviderObservationDemand,type ProviderObservationCall,type ProviderObservationData} from './providers.ts';

export type MathematicalStatus='established'|'refuted'|'unresolved'|'invalid'|'contradictory';
export type RequirementOccurrence={proposition:Formula;role:string;classification:'static-required'|'runtime-checkable';source:string;span:SourceSpan;scope:string;guard?:Formula;domains:DomainReference[];references:string[];protectedUse:{source:string;span:SourceSpan};rule:string;governing?:DemandGoverningRule;quantified?:boolean;quantifiers?:{kind:'forall'|'exists';binder:VariableTerm;domain:DomainReference}[]};
export type LocalProofDischarge={proposition:Formula;discharged?:Formula;guard?:Formula;premises:Formula[];proof:NativeReference;trust:string[];check:{source:string;digest:string;span:SourceSpan;scope:string};protectedUse:{source:string;span:SourceSpan;scope:string}};
export type MathematicalCheck={proofCategory?:ProofResult['category'];countermodel?:ProofResult['countermodel'];localEvidence?:LocalProofDischarge[];formationEvidence?:ClauseFormationEvidence;source:string;span:SourceSpan;clause:string;kind:'check'|'proof'|'contract'|'formation'|'observation'|'view'|'interface'|'interpretation';origin?:string;status:MathematicalStatus;formula?:Formula;assumptions?:string[];trust?:string[];signatureFacts?:Formula[];mode?:ContractMode;published?:Formula[];requirements?:Formula[];occurrences?:RequirementOccurrence[];observation?:DemandResult;reason?:string;mechanism:string};
export type ObligationResolution={id:string;role:string;clause:string;source:string;span:SourceSpan;classification:StaticObligation['classification']|'runtime-checkable';status:'established'|'invalid'|'unresolved'|'retained-conditional'|'runtime-deferred'|'later-task';mechanism?:string;reason?:string;proposition?:Formula;signatureFacts?:Formula[];scope?:string;provenance?:string[];protectedUse?:{source:string;span:SourceSpan};runtimeContract?:RuntimeCheckingContract;task?:number};
/** E.1 formation status does not assert that the retained applicability conditions hold. */
export type OperatorApplicabilityInterface={origin:string;revision:string;scope:string;status:MathematicalStatus;conditions:Formula[];source:{id:string;sha256:string;span:SourceSpan}};
export type RetainedCallableInterface={localEvidence?:LocalProofDischarge[];formationEvidence?:ClauseFormationEvidence;path:string[];origin:string;scope:string;revision:string;status:MathematicalStatus;type:TypeTerm;parameters:{origin:string;type:TypeTerm}[];mode:ContractMode;callerConditions:Formula[];applicability?:OperatorApplicabilityInterface;signatureFacts:Formula[];occurrences:RequirementOccurrence[];observations?:DemandResult;captures:{origin:string;value?:Term}[];guard?:Formula;family?:{source:{id:string;span:SourceSpan};expression:string;term?:Term;reason:string}};
export type PredicateAbstraction={origin:string;revision:string;scope:string;genericArguments:TypeTerm[];proposition:Formula;expansion:Formula;requirements:Formula[];signatureFacts:Formula[];source:{id:string;span:SourceSpan}};
export type MathematicalInterface={localEvidence?:LocalProofDischarge[];formationEvidence?:ClauseFormationEvidence;module:string;name:string;origin:string;scope:string;revision:string;status:MathematicalStatus;category:string;type:TypeTerm;parameters:{origin:string;type:TypeTerm}[];mode?:ContractMode;callerConditions:Formula[];applicability?:OperatorApplicabilityInterface;signatureFacts:Formula[];observations?:DemandResult;occurrences:RequirementOccurrence[];valueObservation?:DemandResult;valueRequirements:Formula[];valueOccurrences:RequirementOccurrence[];captures:string[];callables:RetainedCallableInterface[];assumptions?:Record<string,Formula>;conclusion?:Formula;abstractions?:PredicateAbstraction[];trust:string[];source:{id:string;sha256:string;span:SourceSpan}};
export type MathematicalAdmission={status:'admitted'|'invalid'|'unresolved'|'engine-failure';scope:'Task 7 mathematical schemas, Task 8 operator and dimensional contracts, and Task 9 recursive interpretations';staticRequired:string[];conditional:string[];runtimeDeferred:string[];laterTasks:{id:string;task:number}[]};
export type SourceEvidenceInterface={origin:string;revision:string;scope:string;parameters:VariableTerm[];genericParameters:GenericParameter[];declaredAssumptions:Record<string,Formula>;signatureFacts:Formula[];formationDefinitions:Record<string,string>;conclusion:Formula;nodes:ProofNode[];target:string;rules:NonNullable<ProofResult['usedRules']>;trustStatements:Record<string,Formula[]>;trustSchemas:Record<string,{origin:string;revision:string;scope:string;consumerScopes:string[];parameters:VariableTerm[];typeParameters:string[];assumptions:Record<string,Formula>;conclusion:Formula}>;provenance:string[];snapshot:EvidenceSnapshot};
export type MathematicalTransfer={record:EvidenceTransfer;source:EvidenceSnapshot;target:EvidenceSnapshot;verification?:TransferVerification};
export type RecursiveObservationRecord={source:string;span:SourceSpan;origin:string;observation:string;arguments:unknown[];status:SourceRecursionObservation['status'];completion?:SourceRecursionObservation['completion'];targetDigest?:string;value?:unknown;reason?:string;conditionMechanisms?:unknown[]};
export type MathematicalResult={profile:string;status:'checked'|'invalid'|'unresolved'|'engine-failure';semanticAdmission:'not-checked';mathematicalAdmission:MathematicalAdmission;interfaces:MathematicalInterface[];sourceEvidence:Record<string,SourceEvidenceInterface>;evidenceTransfers:TransferResult[];recursion:SourceRecursionReport;recursiveObservations:RecursiveObservationRecord[];static:StaticResult;checks:MathematicalCheck[];obligations:ObligationResolution[];diagnostics:Diagnostic[];capabilityGaps:string[];checkedLayers:string[];pendingLayers:string[]};
export type RuntimeCheckingContract={origin:string;revision:string;scope:string;governingRule:'15.3.1:membership'|'15.3.1:identity'|'15.3.1:correspondence'|'F.6:predicate-decision';proposition:Formula;guard:Formula;protectedUse:{source:string;span:SourceSpan;sourceDigest:string};procedure:{origin:string;revision:string};coverage:Formula;termination:Formula;correspondence:Formula;certificate:{nodes:ProofNode[];target:string}};
/** A consuming semantic interface supplies this classification independently of a certificate. */
export type RuntimeCheckingPosition={classification:'runtime-checkable';governingRule:RuntimeCheckingContract['governingRule'];proposition:Formula;guard:Formula;scope:string;source:string;span:SourceSpan;sourceDigest:string;procedure:{origin:string;revision:string}};
/** Exact independent dimensional role evidence is bound to its protected source. */
export function dimensionalRequirementClaim(proposition:Formula,source:string,span:SourceSpan,sourceDigest:string,scope:string):string {
 return `source-dimensional-role:${createHash('sha256').update(JSON.stringify([source,span,sourceDigest,scope,formulaKey(proposition)])).digest('hex')}`;
}
export function runtimeCheckingGoal(contract:RuntimeCheckingContract):Formula {
 const identity=JSON.stringify([contract.origin,contract.revision,contract.scope,contract.governingRule,formulaKey(contract.proposition),formulaKey(contract.guard),contract.protectedUse.source,contract.protectedUse.sourceDigest,contract.protectedUse.span,contract.procedure.origin,contract.procedure.revision]);
 const claim=(role:string,statement:Formula):Formula=>({tag:'atom',origin:`RuntimeCheck:${role}:${identity}:${formulaKey(statement)}`});
 return {tag:'and',left:claim('complete-coverage',contract.coverage),right:{tag:'and',left:claim('termination',contract.termination),right:claim('proposition-result-correspondence',contract.correspondence)}};
}
/** F.6 requires a language rule and a complete independently checked decision contract. */
export function checkRuntimeContract(contract:RuntimeCheckingContract,expected:RuntimeCheckingPosition,context:ProofContext):ProofResult {
 const bad=(reason:string):ProofResult=>({status:'invalid',reason,category:'invalidity',usedAssumptions:[],usedTrust:[]});
 if(!['15.3.1:membership','15.3.1:identity','15.3.1:correspondence','F.6:predicate-decision'].includes(contract.governingRule)||!contract.origin||!contract.revision||!contract.procedure.origin||!contract.procedure.revision)return bad('Runtime checking contract has no admitted governing rule or procedure identity');
 if(expected.classification!=='runtime-checkable'||contract.governingRule!==expected.governingRule||!formulaEqual(contract.guard,expected.guard)||!same(contract.procedure,expected.procedure))return bad('Runtime checking differs from the independently admitted position, guard or procedure');
 if(contract.scope!==expected.scope||context.scope!==expected.scope||contract.protectedUse.source!==expected.source||contract.protectedUse.sourceDigest!==expected.sourceDigest||!same(contract.protectedUse.span,expected.span)||!formulaEqual(contract.proposition,expected.proposition))return bad('Runtime checking contract differs from the exact protected use, proposition or scope');
 const result=verifyProof(contract.certificate.nodes,contract.certificate.target,runtimeCheckingGoal(contract),{...context,assumptions:{}});
 return result.status==='established'&&result.usedAssumptions.length?bad('Runtime contract has undischarged conditional theorem premises'):result;
}
export type ExternalEvidenceAuthority={providerEntry:string;revision:string;sourceScope:string;consumerScopes:string[];trustedRoot?:string;conclusion:Formula;certificate?:string;
 declarationOrigin?:string;sourceDigest?:string;parameters?:VariableTerm[];genericParameters?:GenericParameter[];assumptions?:Record<string,Formula>;
 certificateSchema?:typeof CERTIFICATE_SCHEMA|typeof TYPED_CERTIFICATE_SCHEMA;certificateTarget?:string;provenance?:string[]};
export type PredicateInterface={origin:string;revision:string;parameters:Extract<Term,{tag:'variable'}>[];proposition:Formula};
export type SourceRuleInstance={sourceDigest:string;ruleOrigin:string;conclusion:Formula;data:ProofData};
export type MathematicalOptions=import('./descriptor-equality.ts').StructureEqualityOptions&{clauseFormationCertificates?:Record<string,ClauseFormationCertificate>;domains?:Record<string,FiniteDomain<boolean>|FiniteDomain<Term>>;trusted?:Record<string,Formula>;allowedTrust?:ReadonlySet<string>;externalEvidence?:Record<string,ExternalEvidenceAuthority>;maxAtoms?:number;maxInstances?:number;signatureFacts?:Record<string,Formula[]>;providers?:readonly DemandProvider[];predicateInterfaces?:Record<string,PredicateInterface>;proofContexts?:Record<string,Partial<ProofContext>>;ruleInstances?:Record<string,SourceRuleInstance>;runtimeContracts?:Record<string,RuntimeCheckingContract>;runtimePositions?:Record<string,RuntimeCheckingPosition>;runtimeContexts?:Record<string,ProofContext>;evidenceTransfers?:readonly MathematicalTransfer[];native?:Omit<NativeConsumer,'environment'|'scope'>;nativeValues?:Record<string,{reference:NativeReference;value:NativeValue}>;operatorProofs?:readonly OperatorApplicabilityProof[];operatorEquivalences?:readonly OperatorEquivalenceCertificate[];dimensions?:Omit<DimensionalEnvironment,'native'>;recursion?:SourceRecursionOptions};
/** Authenticated access to the existing checked-source semantics. An adapter is
 * an evaluation capability, not an assertion of whole-programme admission. */
export type CheckedSourceRuntimeCall={node?:SyntaxNode;scope:string;type?:TypeTerm;category:string;effects:readonly string[];consumer:NativeConsumer;dimensions?:DimensionalEnvironment;providerObservation?:ProviderObservationCall;declaration?:{origin:string;sourceDigest:string;providerEntry:string;type:TypeTerm}};
export type CheckedRuntimeDecision={node:SyntaxNode;scope:string;obligations:readonly ObligationResolution[];contract:RuntimeCheckingContract;proposition:Formula;guard:Formula;readBinding:(origin:string)=>NativeEvaluation;readArgument:(index:number)=>NativeEvaluation};
export type CheckedMechanismFailure={origin:string;source:string;sourceDigest:string;span:SyntaxNode['span'];scope:string;arguments:string[];observation:string;route:number;equationWitness?:ProviderEquationWitness;invocationCondition?:Formula;conditionPath?:string;failure:NativeEvaluation};
export type CheckedSourceRuntime={identity?:string;callerScope?:string;entrySite?:SyntaxNode;entryScope?:string;discharge?:(decision:CheckedRuntimeDecision)=>NativeEvaluation;dimensions?:Omit<DimensionalEnvironment,'native'>;invoke?(origin:string,args:readonly NativeValue[],context:CheckedSourceRuntimeCall):NativeEvaluation|undefined;observe?(value:NativeValue,observation:string):import('./interfaces.ts').NativeCondition|undefined;cancelled?():boolean;continuationPending?():boolean;recordMechanismFailure?:(failure:CheckedMechanismFailure)=>void};
export interface CheckedSourceEvaluator {
 readonly graph:BindingGraph;readonly staticResult:StaticResult;readonly environment:InterfaceEnvironment;
 checkSource(runtime?:CheckedSourceRuntime):NativeEvaluation;
 evaluateCheckedExpression(node:SyntaxNode,bindings:ReadonlyMap<string,NativeValue>,expectedType?:TypeTerm,substitutions?:ReadonlyMap<string,TypeTerm>):NativeEvaluation;
 invoke(origin:string,args:readonly NativeValue[],substitutions?:ReadonlyMap<string,TypeTerm>,runtime?:CheckedSourceRuntime,observation?:'complete'|'value'|{kind:'prefix';length:number}):NativeEvaluation;
 observe(value:NativeValue,observation?:string):import('./interfaces.ts').NativeCondition;
 describe(value:NativeValue):CheckedSourceValue|undefined;
 describeCallable(value:NativeValue):{type:TypeTerm}|undefined;
 entryType(origin:string,reference?:SyntaxNode):TypeTerm|undefined;
 construct(type:TypeTerm,representation:{kind:'record';fields:ReadonlyMap<string,NativeValue>}|{kind:'variant';constructor:string;payload:readonly NativeValue[]}):NativeEvaluation;
}
export type CheckedSourceValue={kind:'record';type:string;fields:ReadonlyMap<string,()=>NativeEvaluation>}|{kind:'variant';type:string;constructor:string;payload:readonly (()=>NativeEvaluation)[]};
const checkedEvaluators=new WeakMap<MathematicalResult,MathematicalChecker>();
// Preserve relation syntax, typed declarations and reference resolution before
// exposing the mutable inspection graph. A fresh inspection cannot bless drift.
const relationOrigins=new WeakMap<BindingGraph,Map<SyntaxNode,string>>();
function relationStamp(graph:BindingGraph,stat:StaticResult,node:SyntaxNode):string {
 const links:unknown[]=[],seen=new Set<SyntaxNode>(),pending=[node];
 while(pending.length){
  const n=pending.pop()!;
  if(seen.has(n))continue;
  seen.add(n);
  const d=graph.declarations.get(n);
  if(d)links.push([d.name,d.origin,d.category,stat.declarations.find(x=>x.origin===d.origin)]);
  if(n.kind==='reference'||n.kind==='identifier'){
   const r=graph.resolve(n);
   links.push(r.status==='resolved'?r.access.map(a=>a.symbol.origin):r.status);
  }
  pending.push(...(n.children??[]));
  if(n.body)pending.push(n.body);
 }
 return createHash('sha256').update(JSON.stringify([node,links,stat.sources],(_,v)=>typeof v==='bigint'?String(v):v)).digest('hex');
}
function retainRelationOrigins(graph:BindingGraph,stat:StaticResult){
 const stamps=new Map<SyntaxNode,string>();
 for(const symbol of graph.symbols.values())if(symbol.category==='relation'&&symbol.node)
  stamps.set(symbol.node,relationStamp(graph,stat,symbol.node));
 if(stamps.size)relationOrigins.set(graph,stamps);
}
const expressionOwners=new WeakMap<CheckedSourceEvaluator['evaluateCheckedExpression'],CheckedSourceEvaluator>();
/** A host callback with the same signature cannot justify symbolic elimination. */
export function ownsCheckedExpression(graph:BindingGraph,stat:StaticResult,node:SyntaxNode,evaluate:CheckedSourceEvaluator['evaluateCheckedExpression']):boolean {
 const owner=expressionOwners.get(evaluate);
 return !!owner&&owner.graph===graph&&owner.staticResult===stat&&relationOrigins.get(graph)?.get(node)===relationStamp(graph,stat,node);
}
export function createCheckedSourceEvaluator(result:MathematicalResult):CheckedSourceEvaluator|undefined {
 const adapter=checkedEvaluators.get(result)?.executionAdapter();
 if(adapter)expressionOwners.set(adapter.evaluateCheckedExpression,adapter);
 return adapter;
}
type QuantifiedSource={node:SyntaxNode;body:SyntaxNode;values:Map<string,Form>;active:Set<string>};
type Form={observed?:NativeEvaluation[];formula?:Formula;term?:Term;type?:TypeTerm;argument?:DemandArgument;native?:NativeValue;nativeArgument?:{node:SyntaxNode;values:Map<string,Form>;active?:Set<string>};nativeThunk?:()=>NativeEvaluation|undefined;capturePreparation?:()=>NativeEvaluation|undefined;captureOperations?:boolean;captureIdentity?:number;nativeFailure?:NativeEvaluation;gap?:string};
type NativeElement=(()=>NativeEvaluation|undefined)&{argument?:DemandArgument;value?:NativeValue};
type NativeSequence={elementType:string;items:NativeElement[];provenance?:Pick<NativeEvaluation,'obligations'|'usedInterfaces'>};
type NativeListParts={elementType:string;tag:'empty'}|{elementType:string;tag:'item';head:NativeElement;tail:NativeElement};
type SourceAdmission={origin:string;signatureFacts:Formula[];status:'established'|'refuted'|'invalid'|'unresolved';reason?:string};
type SourceAdmissionContext={premises:Formula[];signatureFacts:Formula[]};
type LocalProofWitness={evidence:RetainedInvocationEvidence;record:LocalProofDischarge};
class ProofInstantiationError extends Error {}
const same=(a:unknown,b:unknown)=>JSON.stringify(a)===JSON.stringify(b);
const containedNativeValues=(value:NativeValue):readonly NativeValue[]=>value.tag==='option'?(value.value===null?[]:[value.value]):value.tag==='result'?[value.value]:value.tag==='list'||value.tag==='finite-set'?value.items:value.tag==='finite-map'?value.entries.flatMap(entry=>[entry.key,entry.value]):[];
const all=(xs:Formula[]):Formula=>xs.reduce((a,f)=>a.tag==='true'?f:{tag:'and',left:a,right:f},truth);
const clean=(node:SyntaxNode):SyntaxNode=>node.kind==='group'?clean(node.children![0]):node;
const ref=(n:SyntaxNode)=>n.kind==='reference'?n:n.children?.find(c=>c.kind==='reference');
const proofArgs=(n:SyntaxNode)=>n.children?.find(c=>c.kind==='expression-list')?.children??[];
const proofApplication=(n:SyntaxNode)=>n.children?.find(c=>c.kind==='proof-application');
const resultStatus=(decision:Decision):MathematicalStatus=>decision.status==='established'?'established':decision.status==='refuted'?'refuted':'unresolved';
// A refuted implication is an invalid supplied proof. Keep the countermodel
// separate from a decision about the truth of an actual source condition.
const proofDiagnostic=(result?:ProofResult)=>({
 ...(result?.category?{proofCategory:result.category}:{}),
 ...(result?.countermodel!==undefined?{countermodel:result.countermodel}:{}),
});
const fixedRules:Record<string,ProofRule>={andIntroduction:'and-intro',andEliminationLeft:'and-left',andEliminationRight:'and-right',impliesElimination:'implies-elim',orIntroductionLeft:'or-left',orIntroductionRight:'or-right',truthIntroduction:'truth',finiteBoolean:'finite-boolean',impliesIntroduction:'implies-intro',orElimination:'or-elim',notIntroduction:'not-intro',notElimination:'not-elim',forallIntroduction:'forall-intro',forallElimination:'forall-elim',existsIntroduction:'exists-intro',existsElimination:'exists-elim',equalityReflexivity:'eq-refl',equalitySymmetry:'eq-symm',equalityTransitivity:'eq-trans',equalityCongruence:'eq-congruence',equalitySubstitution:'eq-substitute',exactRational:'rational',finiteDomain:'finite-domain',induction:'induction',coinduction:'coinduction'};

export type ProofSchema={origin:string;revision:string;scope:string;target:Formula;assumptions:Record<string,Formula>;signatureFacts:Formula[];status:MathematicalStatus;result?:ProofResult;reason?:string;parameterCount:number;parameterOrigins:string[];parameters:VariableTerm[];genericCount:number;genericParameters:GenericParameter[];node?:SyntaxNode;nodes?:ProofNode[];targetId?:string;context:ProofContext;derivedRules:Record<string,DerivedRule>;provenance:string[]};
/** Captured contract values substitute exact origins; proof schemas use the
 * stronger checked-derivation instantiation below. */
function substituteProofFormula(formula:Formula,bindings:ReadonlyMap<string,Form>,types:ReadonlyMap<string,string>=new Map()):Formula {
 const term=(t:Term):Term=>t.tag==='application'?{...t,type:types.get(t.type)??t.type,args:t.args.map(term)}:{...t,type:types.get(t.type)??t.type};
 const domain=(d:DomainReference):DomainReference=>({...d,elementType:types.get(d.elementType)??d.elementType,...(d.term?{term:term(d.term)}:{})});
 const typed=(f:Formula):Formula=>{
  if(f.tag==='atom')return bindings.get(f.origin)?.formula??f;
  if(f.tag==='not')return {...f,arg:typed(f.arg)};
  if('left' in f)return {...f,left:typed(f.left),right:typed(f.right)};
  if(f.tag==='predicate')return {...f,args:f.args.map(term)};
  if(f.tag==='member')return {...f,domain:domain(f.domain),term:term(f.term)};
  if(f.tag==='equal')return {...f,equality:{...f.equality,type:types.get(f.equality.type)??f.equality.type},first:term(f.first),second:term(f.second)};
  if(f.tag==='compare')return {...f,first:term(f.first),second:term(f.second)};
  if(f.tag==='forall'||f.tag==='exists')return {...f,binder:term(f.binder) as VariableTerm,domain:domain(f.domain),body:typed(f.body)};
  return f;
 };
 return substituteFormula(typed(formula),new Map([...bindings].flatMap(([origin,value])=>value.term?[[origin,value.term] as const]:[])));
}
// The cause travels with the exact failed native evaluation, including
// propagation through calls. It supplies evidence only, never admission.
const conditionFailure=Symbol('source condition failure');
export function conditionDiagnostic(result:NativeEvaluation):Diagnostic|undefined {
 return (result as NativeEvaluation&{[conditionFailure]?:Diagnostic})[conditionFailure];
}
class LocatedProofFailure extends Error {
 readonly site:Diagnostic['primary'];
 constructor(source:string,node:SyntaxNode,message:string){
  super(message);this.site={source,span:node.span};
 }
}
class MathematicalChecker {
 private readonly failedProofs=new Map<string,Diagnostic>();
 readonly graph:BindingGraph;readonly checks:MathematicalCheck[]=[];readonly diagnostics:Diagnostic[]=[];readonly gaps=new Set<string>();readonly proofs=new Map<string,ProofSchema>();readonly externalProves=new Map<string,{status:MathematicalStatus;schema:ProofSchema;consumerScopes:string[];providerEntry:string;revision:string}>();readonly contracts=new Map<string,MathematicalCheck>();private visitingContracts=new Set<string>();private visitingProofs=new Set<string>();private readonly kernelInterface=standardInterfaces().modules.find(x=>x.name==='Logic')!;
 readonly parsed:SourceProcessingResult[];readonly staticResult:StaticResult;readonly environment:InterfaceEnvironment;readonly options:MathematicalOptions;
 private readonly nativeCallbacks=new Map<string,NativeCallback>();
 private standardProviders?:DemandProvider[];
 private readonly nativeRetainedCallbacks=new Map<string,NativeCallback>();
 private readonly nativeInterfaceValues=new Map<string,Map<string,Form>>();
 private readonly nativeElementIdentities=new WeakMap<NativeElement,number>();
 private readonly nativeElementForms=new WeakMap<NativeElement,Form>();
 private nextNativeElementIdentity=0;
 private executionRuntime:CheckedSourceRuntime|undefined;
 private executionEffects:readonly string[]=[];
 private executionActive=false;
 private executionCaptureObservations:Map<SyntaxNode,NativeEvaluation>|undefined;
 private readonly completedCaptureFrames=new WeakSet<Map<SyntaxNode,NativeEvaluation>>();
 private readonly operationCaptureFrames=new WeakSet<Map<SyntaxNode,NativeEvaluation>>();
 private readonly captureFrameIdentities=new WeakMap<Map<SyntaxNode,NativeEvaluation>,number>();
 private materializingCaptureOperation=0;
 private nextCaptureIdentity=0;
 private providerRouteProbe=0;
 private importedValueCounter=0;
 private executionObligations:ObligationResolution[]=[];
 private executionFacts:Formula[]=[];
 private readonly clauseFormationAuthority=new Map<string,ClauseFormationEvidence>();
 private activeClauseFormations:{evidence:ClauseFormationEvidence;clause:ClauseFormationTarget['clauses'][number];values:Map<string,Form>}[]=[];
 private readonly returnedSourceValues=new Map<string,{node:SyntaxNode;runtime:CheckedSourceRuntime}>();
 private executionObservation:{origin:string;observation:'complete'|'value'|{kind:'prefix';length:number}}|undefined;
 private readonly predicateAbstractions=new Map<string,{origin:string;definition:SyntaxNode;bindings:Map<string,Form>;genericArguments:TypeTerm[];proposition:Formula;expansion:Formula}>();
 private proofFormation=0;
 // Lexical evidence belongs to the particular occurrence. Alpha-equivalent
 // siblings can have different captures and different observations.
 private readonly sourceQuantifiers=new WeakMap<Formula,QuantifiedSource>();
 private readonly sourceRequirementDomains=new WeakMap<DomainReference,QuantifiedSource>();
 private readonly formedDomains=new WeakMap<DomainReference,FiniteDomain<Term>>();
 private readonly formedMembers=new WeakMap<Term,NativeValue>();
 private propositionObservations?:NativeEvaluation[];
 private symbolicBody=0;
 private memberDepth=0;
 private runtimeConditionFormation=0;
 private readonly nativeCallableSources=new Map<string,{definition:SyntaxNode;values:Map<string,Form>;type:TypeTerm}>();
 private readonly nativeCallableDescriptions=new Map<string,{reference:NativeReference;type:TypeTerm;declaration?:{origin:string;scope:string}}>();
 private readonly nativeOperationInterfaces=new Map<string,(args:readonly NativeValue[])=>NativeEvaluation>();
 private readonly operatorTypes=new WeakMap<SyntaxNode,TypeTerm>();
 private readonly applicabilityFormation=new Map<string,{status:MathematicalStatus;conditions:Formula[]}>();
 private readonly dimensionalValues:Record<string,DimensionalBinding>;
 private readonly sourceDimensionalObjects=new WeakSet<object>();
 private readonly dimensionalScopes:string[]=[];
 private readonly sourceRecords=new Map<string,{type:string;scope:string;fields:Map<string,()=>NativeEvaluation|undefined>}>();
 private readonly sourceVariants=new Map<string,{type:string;scope:string;constructor:string;payload:NativeElement[];descriptor?:TypeTerm}>();
 recursion:SourceRecursionReport;
 readonly recursiveObservations:RecursiveObservationRecord[]=[];
 private readonly recordedRecursionObservations=new Set<string>();
 private readonly recursiveDemandObservers=new Map<string,()=>NativeEvaluation|undefined>();
 private readonly recursiveListReads=new WeakMap<object,Map<number,unknown>>();
 constructor(parsed:SourceProcessingResult[],staticResult:StaticResult,environment:InterfaceEnvironment,options:MathematicalOptions={}){
  this.parsed=parsed;this.staticResult=staticResult;this.environment=environment;this.options=options;this.graph=new BindingGraph(parsed,environment);
  this.dimensionalValues={...options.dimensions?.values};
  const calls=new Map(staticResult.calls.map(call=>[`${call.source}:${call.span.start}:${call.span.end}`,call])),expressions=new Map(staticResult.expressions.map(expression=>[`${expression.source}:${expression.span.start}:${expression.span.end}`,expression]));
  for(const node of this.graph.nodeScopes.keys()){const key=`${this.source(node)}:${node.span.start}:${node.span.end}`,expression=expressions.get(key),call=calls.get(key);if(expression?.value.typeSubstitution)this.graph.callSubstitutions.set(node,new Map(Object.entries(expression.value.typeSubstitution)));if(call?.status==='solved')this.graph.callSubstitutions.set(node,new Map(Object.entries(call.substitution)));}
  installOperatorApplications(this.graph,staticResult.operators??[]);
  this.recursion=inspectSourceRecursion(this.graph,staticResult,options.recursion??{});
 }
 executionAdapter():CheckedSourceEvaluator {
  return Object.freeze({graph:this.graph,staticResult:this.staticResult,environment:this.environment,
   checkSource:(runtime?:CheckedSourceRuntime)=>this.executeSourceChecks(runtime),
   evaluateCheckedExpression:(node:SyntaxNode,bindings:ReadonlyMap<string,NativeValue>,expected?:TypeTerm,substitutions?:ReadonlyMap<string,TypeTerm>)=>this.evaluateCheckedExpression(node,bindings,expected,substitutions),
   invoke:(origin:string,args:readonly NativeValue[],substitutions?:ReadonlyMap<string,TypeTerm>,runtime?:CheckedSourceRuntime,observation?:'complete'|'value'|{kind:'prefix';length:number})=>this.executeCheckedDefinition(origin,args,substitutions,runtime,observation),
   observe:(value:NativeValue,observation='complete')=>this.observeCheckedValue(value,observation),
   describe:(value:NativeValue)=>this.describeCheckedValue(value),
   describeCallable:(value:NativeValue)=>this.describeCheckedCallable(value),
   entryType:(origin:string,reference?:SyntaxNode)=>this.checkedEntryType(origin,reference),
   construct:(type:TypeTerm,representation:Parameters<CheckedSourceEvaluator['construct']>[1])=>this.constructCheckedValue(type,representation)});
 }
 retainExecutionObligations(obligations:readonly ObligationResolution[]):void {this.executionObligations=obligations.filter(obligation=>obligation.status==='runtime-deferred'&&!!obligation.runtimeContract);}
 private sameDimensionalBinding(a:DimensionalBinding,b:DimensionalBinding):boolean {
  return a.type===b.type&&same(a.reference,b.reference)&&(sameDimensionalConstruction(a.value,b.value)||
   a.value.tag==='space'&&b.value.tag==='space'&&sameDimensionalSpace(a.value,b.value));
 }
 // Check the entire import first. In particular, source checks run before
 // entry invocation and must not replace a retained reader on either route.
 private importDimensions(runtime?:CheckedSourceRuntime):NativeEvaluation|undefined {
  const incoming=Object.entries(runtime?.dimensions?.values??{});
  for(const [key,binding] of incoming){
   const old=this.dimensionalValues[key];
   if(old&&(old.type!==binding.type||!same(old.reference,binding.reference)))return this.nativeFailure('engine-failure','Dimensional binding origin is already assigned to a different exact value');
   if(old&&!this.sameDimensionalBinding(old,binding))return {...this.nativeFailure('refuted','Retained dimensional handle conflicts with the caller registry'),category:'invalidity'};
  }
  for(const [key,binding] of incoming){
   const old=this.dimensionalValues[key];
   this.dimensionalValues[key]=old?{...old,consumerScopes:[...new Set([...old.consumerScopes,...binding.consumerScopes])]}:binding;
  }
 }
 private executeSourceChecks(runtime?:CheckedSourceRuntime):NativeEvaluation {
  const prior={runtime:this.executionRuntime,active:this.executionActive,effects:this.executionEffects,facts:this.executionFacts};this.executionRuntime=runtime;this.executionActive=true;this.executionEffects=[];this.executionFacts=[];
  try{const conflict=this.importDimensions(runtime);if(conflict)return conflict;
   const top=(items:SyntaxNode[]):SyntaxNode[]=>items.flatMap(node=>node.kind==='module'?top(node.items??[]):node.kind==='check'?[node]:[]),results:NativeEvaluation[]=[];
   for(const node of this.parsed.flatMap(source=>top(source.items))){if(!this.executionObligations.some(obligation=>obligation.source===this.source(node)&&obligation.runtimeContract!.protectedUse.span.start>=node.span.start&&obligation.runtimeContract!.protectedUse.span.end<=node.span.end))continue;
    const body=node.body??node.children?.[0];if(!body)return this.nativeFailure('unresolved','Deferred source check has no exact checked expression');const result=this.nativeValue(body);if(!result||result.status!=='established'||result.value?.tag!=='boolean'||typeof result.value.value!=='boolean')return result??this.nativeFailure('unresolved','Deferred source check has no Boolean observation');if(!result.value.value)return this.nativeFailure('refuted','A required source check is false under its actual runtime decision');results.push(result);
   }return {status:'established',value:{tag:'unit'},obligations:results.flatMap(result=>result.obligations),usedInterfaces:results.flatMap(result=>result.usedInterfaces)};
  }catch(error){return this.nativeFailure('engine-failure',error instanceof Error?error.message:String(error));}
  finally{this.executionRuntime=prior.runtime;this.executionActive=prior.active;this.executionEffects=prior.effects;this.executionFacts=prior.facts;}
 }
 private runtimePosition(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):{failure?:NativeEvaluation;facts:Formula[];decisions:NativeEvaluation[]} {
  const obligations=this.executionObligations.filter(obligation=>{const use=obligation.runtimeContract!.protectedUse;return use.source===this.source(node)&&use.span.start===node.span.start&&use.span.end===node.span.end;}),facts:Formula[]=[],decisions:NativeEvaluation[]=[];
  if(!obligations.length)return {facts,decisions};const grouped=new Map<string,ObligationResolution[]>();for(const obligation of obligations){const key=JSON.stringify(obligation.runtimeContract),group=grouped.get(key)??[];group.push(obligation);grouped.set(key,group);}
  const read=(origin:string):NativeEvaluation=>{const bound=values.get(origin);return bound?.native?this.nativeResult(bound.native):bound?.nativeThunk?bound.nativeThunk()??this.nativeFailure('unresolved','Runtime argument observation is unavailable'):bound?.nativeArgument?this.nativeValue(bound.nativeArgument.node,bound.nativeArgument.values,bound.nativeArgument.active??active)??this.nativeFailure('unresolved','Runtime argument observation is unavailable'):this.nativeFailure('unresolved',`No exact runtime binding for ${origin}`);};
  for(const selected of grouped.values()){
   const contract=selected[0].runtimeContract!,source=this.parsed.find(source=>source.source===contract.protectedUse.source);if(source?.sourceSha256!==contract.protectedUse.sourceDigest)return {facts,decisions,failure:{...this.nativeFailure('refuted','Runtime contract source digest changed before protected use'),category:'invalidity'}};
   const actual=new Map(values);for(const origin of new Set([...freeVariables(contract.guard),...freeVariables(contract.proposition)])){if(!values.has(origin))continue;const value=read(origin);if(value.status!=='established'||!value.value)return {facts,decisions,failure:value};actual.set(origin,this.nativeForm(value.value,values.get(origin)?.type));}
   const guard=substituteProofFormula(contract.guard,actual),proposition=substituteProofFormula(contract.proposition,actual),guardDecision=this.decide(guard,this.executionFacts);if(guardDecision.status==='refuted')continue;if(guardDecision.status!=='established')return {facts,decisions,failure:this.nativeFailure('unresolved','The exact runtime protected-use guard is not established')};
   const result=this.executionRuntime?.discharge?.({node,scope:contract.scope,obligations:selected,contract,proposition,guard,readBinding:read,readArgument:index=>{const argument=node.kind==='call'?node.children?.[index+1]:node.kind==='index'?node.children?.[index+1]:undefined;return argument?this.nativeValue(argument,values,active)??this.nativeFailure('unresolved','Protected source argument has no native value'):this.nativeFailure('refuted','Runtime decision argument index does not name an exact protected-use argument');}});
   if(!result)return {facts,decisions,failure:this.nativeFailure('unresolved','Certified runtime checking has no independently admitted actual decision procedure')};
   decisions.push(result);if(result.status!=='established'||result.value?.tag!=='boolean'||typeof result.value.value!=='boolean')return {facts,decisions,failure:result.status==='established'?this.nativeFailure('engine-failure','Runtime procedure did not return its exact Boolean result'):result};
   if(!result.value.value)return {facts,decisions,failure:this.nativeFailure('refuted','The certified runtime decision refuted the protected-use condition')};facts.push(proposition);
  }
  return {facts,decisions};
 }
 private nativeLocalChecks(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):NativeEvaluation {
  const results:NativeEvaluation[]=[];
  const finish=(result:NativeEvaluation)=>({...result,obligations:[...results.flatMap(item=>item.obligations),...result.obligations],usedInterfaces:[...results.flatMap(item=>item.usedInterfaces),...result.usedInterfaces]});
  for(const check of (node.items??[]).filter(item=>item.kind==='check')){
   const cached=this.executionCaptureObservations?.get(check);if(cached){results.push(cached);if(cached.status!=='established')return finish(cached);continue;}
   let result:NativeEvaluation;
   if(proofApplication(check)){
    const witnesses=this.localProofWitnesses(check,values),own=witnesses.find(witness=>witness.record.check.source===this.source(check)&&witness.record.check.span.start===check.span.start&&witness.record.check.span.end===check.span.end);
    if(!own)return finish(this.nativeFailure('unresolved','Activated local check lacks its exact independently checked proof'));
    const support:LocalProofWitness[]=[own];
    for(const premise of own.evidence.premises){const grounded=this.localProofGround(premise,witnesses,this.executionFacts);if(!grounded)return finish(this.nativeFailure('unresolved','Activated named local proof has an undischarged premise'));support.push(...grounded);}
    for(const witness of new Set(support))this.retainLocalProof(witness);
    result={status:'established',value:{tag:'unit'},obligations:[],usedInterfaces:[...new Set(support)].map(witness=>witness.evidence.reference)};
   }else{
    const body=check.body??check.children?.[0];if(!body)return finish(this.nativeFailure('unresolved','Activated local check lacks its exact source proposition'));
    const observed=this.nativeValue(body,values,active);
    if(observed&&observed.status!=='established')return finish(observed);
    if(observed?.value?.tag==='boolean'){
     if(!observed.value.value)return finish({...this.nativeFailure('refuted','Activated local check is false'),obligations:observed.obligations,usedInterfaces:observed.usedInterfaces});
     result={...observed,value:{tag:'unit'}};
    }else{
     const formula=this.symbolicRuntimeForm(body,values,active).formula,decision=formula&&this.decide(formula,this.executionFacts);
     if(decision?.status!=='established')return finish(this.nativeFailure(decision?.status==='refuted'?'refuted':'unresolved','Activated local check has no established actual proposition'));
     result=this.nativeResult({tag:'unit'});
    }
   }
   this.executionCaptureObservations?.set(check,result);results.push(result);
  }
  return {status:'established',value:{tag:'unit'},obligations:results.flatMap(result=>result.obligations),usedInterfaces:results.flatMap(result=>result.usedInterfaces)};
 }
 private symbolicRuntimeForm(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):Form {
  const prior=this.executionActive;this.executionActive=false;this.runtimeConditionFormation++;
  try{return this.form(node,values,active);}finally{this.runtimeConditionFormation--;this.executionActive=prior;}
 }
 private evaluationBindings(bindings:ReadonlyMap<string,NativeValue>,substitutions:ReadonlyMap<string,TypeTerm>=new Map()):Map<string,Form> {
  const result=new Map<string,Form>([...substitutions].map(([origin,type])=>[origin,{type}]));
  for(const [origin,value] of bindings)result.set(origin,this.nativeForm(value,this.staticResult.declarations.find(d=>d.origin===origin)?.type));return result;
 }
 evaluateCheckedExpression(node:SyntaxNode,bindings:ReadonlyMap<string,NativeValue>,expectedType?:TypeTerm,substitutions:ReadonlyMap<string,TypeTerm>=new Map()):NativeEvaluation {
  if(!this.graph.nodeScopes.has(node)&&!this.operatorTypes.has(node))return {...this.nativeFailure('refuted','Expression does not belong to this checked source'),category:'invalidity'};
  try {
   const values=this.evaluationBindings(bindings,substitutions);let result=this.nativeValue(node,values);
   if(!result){
    const formed=this.form(node,values);
    if(formed.formula&&!freeVariables(formed.formula).size){
     const decision=this.decide(formed.formula);
     if(decision.status==='established'||decision.status==='refuted')result=this.accompanied(this.nativeResult({tag:'boolean',value:decision.status==='established'}),formed.observed??[]);
    }
   }
   if(!result)return this.nativeFailure('unresolved','The checked expression has no admitted native observation');
   const expected=expectedType&&substitute(expectedType,substitutions);
   if(result.status==='established'&&result.value&&expected&&!(expected.tag==='proposition'&&result.value.tag==='boolean')&&nativeValueType(result.value)!==termKey(expected))return {...this.nativeFailure('refuted','Expression result does not match its exact checked descriptor'),category:'invalidity'};
   return result;
  }catch(error){return this.nativeFailure('engine-failure',error instanceof Error?error.message:String(error));}
 }
 private checkedEntryType(origin:string,reference?:SyntaxNode):TypeTerm|undefined {
  if(reference){if(!this.graph.nodeScopes.has(reference)||this.resolve(reference)?.origin!==origin)return;const typed=this.staticResult.expressions.find(expression=>expression.source===this.source(reference)&&expression.span.start===reference.span.start&&expression.span.end===reference.span.end)?.type;if(typed)return typed;}
  const symbol=this.graph.symbols.get(origin),declared=this.staticResult.declarations.find(declaration=>declaration.origin===origin)?.type??symbol?.external?.type;if(declared)return declared;
  const owner=symbol?.owner&&this.graph.symbols.get(symbol.owner),payload=owner&&owner.external?.constructors?.[symbol!.name];
  if(symbol?.category==='constructor'&&owner&&payload){const generics=owner.external?.generics??[],head=atom(owner.origin,owner.external?.kind??TYPE);return callable(payload,application(head,generics.map(generic=>rigid(generic.origin,generic.kind)),TYPE),'fn',generics);}
 }
 /** J.8 can select a locked dependency directly. This route has an interface
  * identity and caller scope, and does not manufacture a source declaration. */
 private executePublishedEntry(origin:string,args:readonly NativeValue[],substitutions:ReadonlyMap<string,TypeTerm>,runtime?:CheckedSourceRuntime,observation:'complete'|'value'|{kind:'prefix';length:number}='complete'):NativeEvaluation {
  const symbol=this.graph.symbols.get(origin),declared=this.checkedEntryType(origin),type=declared&&substitute(declared,substitutions),site=runtime?.entrySite,scope=runtime?.entryScope??runtime?.callerScope??symbol?.scope.id;
  if(!symbol||!scope||type?.tag!=='callable'||type.generics.length||type.parameters.length!==args.length||type.parameters.some((parameter,i)=>termKey(parameter)!==nativeValueType(args[i]))||site&&!this.graph.nodeScopes.has(site))return {...this.nativeFailure('refuted','Dependency entry lacks an exact checked callable signature, site or arguments'),category:'invalidity'};
  const prior={runtime:this.executionRuntime,effects:this.executionEffects,active:this.executionActive};this.executionRuntime=runtime;this.executionEffects=type.category==='operation'?type.effects:[];this.executionActive=true;
  try{
   if(runtime?.cancelled?.())return this.nativeFailure('unresolved','Execution cancelled before dependency entry');
   const conflict=this.importDimensions(runtime);if(conflict)return conflict;
   const dimensions:DimensionalEnvironment={...this.options.dimensions,...runtime?.dimensions,values:this.dimensionalValues,native:{...this.options.native,environment:this.environment,scope}};
   const admit=(value:NativeValue):NativeEvaluation|undefined=>{
    if(value.tag==='opaque'&&dimensions.values[value.origin]){
     const checked=resolveDimensionalObject(value,{...dimensions,native:{...dimensions.native,scope:runtime?.callerScope??scope}});
     if(checked.status!=='established')return dimensionalResultToNative({...checked,value:undefined});
     const binding=dimensions.values[value.origin];dimensions.values[value.origin]={...binding,consumerScopes:[...new Set([...binding.consumerScopes,scope])]};
    }
    if(value.tag==='callable'){
     const own=this.describeCheckedCallable(value),registered=own?this.nativeCallbacks.get(value.reference.origin):this.options.native?.callbacks?.[value.reference.origin];
     if(!registered||!same(registered.reference,value.reference)||!same(registered.parameterTypes,value.parameterTypes)||registered.resultType!==value.resultType||!own&&!registered.consumerScopes.includes(runtime?.callerScope??scope))return {...this.nativeFailure('refuted','Dependency argument callback lacks exact independent authority'),category:'invalidity'};
     this.nativeCallbacks.set(value.reference.origin,{...registered,consumerScopes:[...new Set([...registered.consumerScopes,scope])]});
    }
    for(const child of containedNativeValues(value)){const failed=admit(child);if(failed)return failed;}
   };
   for(const value of args){const failed=admit(value);if(failed)return failed;}
   const consumer:NativeConsumer={...this.options.native,environment:this.environment,scope,callbacks:{...this.options.native?.callbacks,...Object.fromEntries(this.nativeCallbacks)},observeValue:(value,observation)=>site?this.sourceValueObservation(value,site,observation):this.graph.nodeScopes.size?this.observeCheckedValue(value,observation):runtime?.observe?.(value,observation)??this.options.native?.observeValue?.(value,observation)??{status:'established'}};
   dimensions.native=consumer;
   let result=symbol.category==='constructor'&&symbol.owner?this.nativeConstructorValue(origin,symbol.name,symbol.owner,type.result,args)??(symbol.owner===standardOrigin('Dimensions','DomainPolicy')?evaluateDimensionalInterface(origin,args,dimensions):this.constructCheckedValue(type.result,{kind:'variant',constructor:origin,payload:args})):runtime?.invoke?.(origin,args,{...(site?{node:site}:{}),scope,type:type.result,category:type.category,effects:this.executionEffects,consumer,...(origin===standardOrigin('Dimensions','freshAxis')?{dimensions}:{})});
   result??=(origin===standardOrigin('Dimensions',symbol.name)?evaluateDimensionalInterface(origin,args,dimensions):evaluateNativeInterface(origin,args,consumer))??this.nativeFailure('unresolved','Dependency entry has no admitted implementation');
   if(result.status==='established'&&result.value&&nativeValueType(result.value)!==termKey(type.result))return {...this.nativeFailure('refuted','Dependency entry returned a different descriptor'),category:'invalidity'};
   const retain=(value:NativeValue):NativeEvaluation|undefined=>{
    if(value.tag==='opaque'&&dimensions.values[value.origin]){
     const checked=resolveDimensionalObject(value,dimensions);if(checked.status!=='established')return dimensionalResultToNative({...checked,value:undefined});
     const binding=dimensions.values[value.origin],old=runtime?.dimensions?.values[value.origin];
     if(old&&!this.sameDimensionalBinding(old,binding))return {...this.nativeFailure('refuted','Returned dimensional entry handle conflicts with the caller registry'),category:'invalidity'};
     const retained={...binding,value:old?.value??binding.value,consumerScopes:[...new Set([...old?.consumerScopes??[],...binding.consumerScopes,...(runtime?.callerScope?[runtime.callerScope]:[])])]};
     dimensions.values[value.origin]=retained;if(runtime?.dimensions)runtime.dimensions.values[value.origin]=retained;
    }
    for(const child of containedNativeValues(value)){const failed=retain(child);if(failed)return failed;}
   };
   if(result.status==='established'&&result.value){
    const failed=retain(result.value);if(failed)return {...failed,obligations:[...result.obligations,...failed.obligations],usedInterfaces:[...result.usedInterfaces,...failed.usedInterfaces]};
    if(observation==='complete'){
     const observeDimensions=(value:NativeValue):NativeEvaluation=>{
      if(value.tag==='opaque'&&dimensions.values[value.origin])return observeDimensionalValue(value,'complete',dimensions);
      const observations:NativeEvaluation[]=[];for(const child of containedNativeValues(value)){const checked=observeDimensions(child);if(checked.status!=='established')return checked;observations.push(checked);}
      return {...this.nativeResult(value),obligations:observations.flatMap(checked=>checked.obligations),usedInterfaces:observations.flatMap(checked=>checked.usedInterfaces)};
     };
     const observed=observeDimensions(result.value);result={...result,...observed,value:observed.value,obligations:[...result.obligations,...observed.obligations],usedInterfaces:[...result.usedInterfaces,...observed.usedInterfaces]};
    }
   }
   return result;
  }catch(error){return this.nativeFailure('engine-failure',error instanceof Error?error.message:String(error));}
  finally{this.executionRuntime=prior.runtime;this.executionEffects=prior.effects;this.executionActive=prior.active;}
 }
 private executeCheckedDefinition(origin:string,args:readonly NativeValue[],substitutions:ReadonlyMap<string,TypeTerm>=new Map(),runtime?:CheckedSourceRuntime,observation:'complete'|'value'|{kind:'prefix';length:number}='complete'):NativeEvaluation {
  const symbol=this.graph.symbols.get(origin),matches=(node:SyntaxNode|undefined)=>!!node&&this.graph.nodeScopes.has(node)&&node.kind==='entry'&&node.children?.some(reference=>reference.kind==='reference'&&this.resolve(reference)?.origin===origin),directive=matches(runtime?.entrySite)?runtime!.entrySite:this.parsed.flatMap(source=>source.items).find(matches),definition=symbol?.node??directive;
  if(symbol&&!definition&&(symbol.external||symbol.category==='constructor'&&symbol.owner&&this.graph.symbols.get(symbol.owner)?.external))return this.executePublishedEntry(origin,args,substitutions,runtime,observation);
  if(!symbol||!definition||!['fn','predicate','operation','operator-declaration','external','let','entry','constructor'].includes(definition.kind))return {...this.nativeFailure('refuted','Selected entry is not a checked source callable'),category:'invalidity'};
  const prior={runtime:this.executionRuntime,effects:this.executionEffects,active:this.executionActive,observation:this.executionObservation};this.executionRuntime=runtime;this.executionActive=true;this.executionObservation={origin,observation};
  try {
   if(runtime?.cancelled?.())return this.nativeFailure('unresolved','Execution request cancelled before entry');
   const type=this.checkedEntryType(origin,directive?.children?.find(child=>child.kind==='reference')),instantiated=type&&substitute(type,substitutions);
   if(!instantiated||instantiated.tag!=='callable'||instantiated.parameters.length!==args.length)return {...this.nativeFailure('refuted','Entry argument count or descriptor is invalid'),category:'invalidity'};
   if(instantiated.parameters.some((parameter,i)=>termKey(parameter)!==nativeValueType(args[i])))return {...this.nativeFailure('refuted','Entry arguments do not match exact parameter descriptors'),category:'invalidity'};
   const conflict=this.importDimensions(runtime);if(conflict)return conflict;
   const values=this.evaluationBindings(new Map(),substitutions);
   const formed:Form[]=[];for(const [index,value] of args.entries()){const parameter=definition.parameters?.[index]??definition,transferred=this.importEntryValue(value,parameter,runtime?.callerScope??symbol.scope.id);if(transferred.status!=='established'||!transferred.value)return transferred;formed.push(this.nativeForm(transferred.value,instantiated.parameters[index]));}
   let result:NativeEvaluation|undefined;
   this.executionEffects=instantiated.category==='operation'?instantiated.effects:[];
   const imported=(target:ReturnType<MathematicalChecker['resolve']>,site:SyntaxNode):NativeEvaluation|undefined=>{
    if(!target?.external)return;this.executionEffects=instantiated.category==='operation'?instantiated.effects:[];
    const observed=runtime?.invoke?.(target.origin,args,{node:site,scope:this.graph.nodeScopes.get(site)?.id??symbol.scope.id,type:instantiated.result,category:instantiated.category,effects:this.executionEffects,consumer:this.nativeConsumer(site),...(target.origin===standardOrigin('Dimensions','freshAxis')?{dimensions:this.dimensionalConsumer(site)}:{})});
    if(observed)return observed;if(target.origin===standardOrigin('Dimensions',target.name))return this.dimensionalCall(site,target.origin,[...args]);return evaluateNativeInterface(target.origin,args,this.nativeConsumer(site));
   };
   if(symbol.category==='constructor'&&symbol.owner)result=this.nativeConstructorValue(symbol.origin,symbol.name,symbol.owner,instantiated.result,args)??this.constructCheckedValue(instantiated.result,{kind:'variant',constructor:symbol.origin,payload:args});
   else if(definition.kind==='entry')result=imported(symbol,definition);
   else if(definition.kind==='let'&&definition.body){
    const observed=this.nativeValue(definition.body,values,new Set()),captured=observed?.status==='established'?this.retainedSourceCallable(observed.value):undefined;
    if(observed&&observed.status!=='established')return observed;
    if(captured)result=this.nativeInvokeDefinition(captured.definition,new Map([...captured.values,...values]),formed,new Set(),definition.body);
    else if(observed?.value?.tag==='callable')result=evaluateNativeCallback(observed.value,formed.map(argument=>argument.native!),this.nativeConsumer(definition.body));
    else if(observed?.value?.tag==='opaque'&&this.describeCheckedCallable(observed.value))result=this.nativeOperationInterfaces.get(observed.value.origin)?.(formed.map(argument=>argument.native!));
    else{const resolved=resolveDemandValue(definition.body,this.sourceBindings(values),this.graph),target=resolved?.node,selected=target?.kind==='reference'?this.resolve(target):undefined;if(selected?.external)result=imported(selected,definition.body);else if(target&&['fn','predicate','operation','operator-declaration','lambda'].includes(target.kind))result=this.nativeInvokeDefinition(target,new Map([...values,...this.boundValues(resolved!.bindings)]),formed,new Set(),definition.body);}
   }
   else if(definition.kind==='external'){
    const bound=new Map(values);for(const [index,parameter] of (definition.parameters??[]).entries()){const declared=this.graph.declarations.get(parameter);if(declared)bound.set(declared.origin,formed[index]);}
    const requirements=this.nativeRequirements(definition,bound,new Set());if(requirements)return requirements;
    this.executionEffects=instantiated.category==='operation'?instantiated.effects:[];
    result=this.nativeProviderObservation(definition,definition,origin,definition.parameters??[],bound,new Set(),instantiated.result)??runtime?.invoke?.(origin,args,{node:definition,scope:symbol.scope.id,type:instantiated.result,category:instantiated.category,effects:this.executionEffects,consumer:this.nativeConsumer(definition),declaration:{origin,sourceDigest:this.parsed.find(source=>source.source===symbol.source)?.sourceSha256??'',providerEntry:definition.value??'',type:instantiated}});
   }else result=this.nativeInvokeDefinition(definition,values,formed,new Set());
   if(!result)return this.nativeFailure('unresolved','Entry has no admitted native execution');
   // Both finite wire requests need representable children. Only a complete
   // request also demands the observation contract of an opaque handle.
   if(observation==='complete'||observation==='value'){
    result=this.completeNativeResult(result,definition,new Set(),true)??this.nativeFailure('unresolved','Entry has no finite native representation');
    if(observation==='complete'&&result.status==='established'&&result.value){
     const observed=this.sourceValueObservation(result.value,definition.body??definition,'complete');
     result={...result,...observed,value:observed.value,obligations:[...result.obligations,...observed.obligations],usedInterfaces:[...result.usedInterfaces,...observed.usedInterfaces]};
    }
   }
   if(result.status==='established'&&result.value&&result.completion!=='finite-prefix'&&!(instantiated.result.tag==='proposition'&&result.value.tag==='boolean')&&nativeValueType(result.value)!==termKey(instantiated.result))return {...this.nativeFailure('refuted','Entry returned a value with a different descriptor'),category:'invalidity'};
   return runtime?this.exportSourceResult(result,definition.body??definition,runtime):result;
  }catch(error){return this.nativeFailure('engine-failure',error instanceof Error?error.message:String(error));}
  finally {this.executionRuntime=prior.runtime;this.executionEffects=prior.effects;this.executionActive=prior.active;this.executionObservation=prior.observation;}
 }
 private exportSourceResult(result:NativeEvaluation,node:SyntaxNode,runtime:CheckedSourceRuntime):NativeEvaluation {
  if(result.status!=='established'||!result.value)return result;const value=result.value;
  if(value.tag==='opaque'){
   if(this.sourceRecords.has(value.origin)||this.sourceVariants.has(value.origin))this.returnedSourceValues.set(value.origin,{node,runtime});
   const binding=this.dimensionalValues[value.origin];if(binding&&runtime.callerScope&&runtime.dimensions?.values){
    const transferred=this.transferNative(result,node);if(!transferred||transferred.status!=='established')return transferred??this.nativeFailure('unresolved','Source result has no admitted dimensional return transfer');
    const context=this.dimensionalConsumer(node),checked=resolveDimensionalObject(value,context);if(checked.status!=='established')return dimensionalResultToNative({...checked,value:undefined});
    const actual=this.dimensionalValues[value.origin],existing=runtime.dimensions.values[value.origin];if(existing&&!this.sameDimensionalBinding(existing,actual))return {...this.nativeFailure('refuted','Returned dimensional origin conflicts with the caller registry'),category:'invalidity'};
    const exported={...actual,value:existing?.value??actual.value,consumerScopes:[...new Set([...existing?.consumerScopes??[],...actual.consumerScopes,runtime.callerScope])]};this.dimensionalValues[value.origin]=exported;runtime.dimensions.values[value.origin]=exported;
   }
  }
  const children=value.tag==='option'?(value.value?[value.value]:[]):value.tag==='result'?[value.value]:value.tag==='list'||value.tag==='finite-set'?value.items:value.tag==='finite-map'?value.entries.flatMap(entry=>[entry.key,entry.value]):[];
  for(const child of children){const exported=this.exportSourceResult(this.nativeResult(child),node,runtime);if(exported.status!=='established')return exported;}
  return result;
 }
 private importEntryValue(value:NativeValue,node:SyntaxNode,callerScope:string):NativeEvaluation {
  if(value.tag==='opaque'&&this.dimensionalValues[value.origin]){const context=this.dimensionalConsumer(node),checked=resolveDimensionalObject(value,{...context,native:{...context.native,scope:callerScope}});if(checked.status!=='established')return dimensionalResultToNative({...checked,value:undefined});return this.sourceNative(value,node,true);}
  if(value.tag==='callable'&&!this.describeCheckedCallable(value)){
   const admitted=this.options.native?.callbacks?.[value.reference.origin];
   if(!admitted||!same(admitted.reference,value.reference)||!admitted.consumerScopes.includes(callerScope)||!same(admitted.parameterTypes,value.parameterTypes)||admitted.resultType!==value.resultType)return {...this.nativeFailure('refuted','Entry callback lacks its exact independently admitted reference, signature or caller scope'),category:'invalidity'};
   const scope=this.graph.nodeScopes.get(node)?.id??this.source(node);this.nativeCallbacks.set(value.reference.origin,{...admitted,reference:{...admitted.reference},parameterTypes:[...admitted.parameterTypes],consumerScopes:[...new Set([...admitted.consumerScopes,scope])]});
  }
  const children=value.tag==='option'?(value.value?[value.value]:[]):value.tag==='result'?[value.value]:value.tag==='list'||value.tag==='finite-set'?value.items:value.tag==='finite-map'?value.entries.flatMap(entry=>[entry.key,entry.value]):[];
  for(const child of children){const checked=this.importEntryValue(child,node,callerScope);if(checked.status!=='established')return checked;}
  return this.sourceNative(value,node,true);
 }
 private executionThunk(read:()=>NativeEvaluation|undefined,currentContext?:()=>boolean):()=>NativeEvaluation|undefined {
  const captured={runtime:this.executionRuntime,effects:this.executionEffects,active:this.executionActive,capture:this.executionCaptureObservations};let memo:NativeEvaluation|undefined;
  return ()=>{if(memo)return memo;const prior={runtime:this.executionRuntime,effects:this.executionEffects,active:this.executionActive,capture:this.executionCaptureObservations};
   const current=(currentContext?.()??false)||!!captured.capture&&this.completedCaptureFrames.has(captured.capture);this.executionRuntime=current?prior.runtime:captured.runtime;this.executionEffects=current?prior.effects:captured.effects;this.executionActive=current?prior.active:captured.active;this.executionCaptureObservations=captured.capture;
   try{const result=read();if(captured.active&&result&&result.status!=='unresolved')memo=result;return result;}
   finally{this.executionRuntime=prior.runtime;this.executionEffects=prior.effects;this.executionActive=prior.active;this.executionCaptureObservations=prior.capture;}};
 }
 private captureHasOperation(node:SyntaxNode,values:Map<string,Form>,seen=new Set<SyntaxNode>()):boolean {
  node=this.semantic(node);if(seen.has(node))return false;const next=new Set(seen).add(node);
  if(['lambda','fn','predicate','operation','operator-declaration','callable-descriptor'].includes(node.kind))return false;
  if(node.kind==='reference'||node.kind==='identifier'){
   const symbol=this.resolve(node),bound=symbol&&values.get(symbol.origin);if(bound?.native)return false;
   if(bound?.captureOperations!==undefined)return bound.captureOperations;
   if(bound?.nativeArgument)return this.captureHasOperation(bound.nativeArgument.node,bound.nativeArgument.values,next);
   return symbol?.category==='let'&&!!symbol.node?.body&&this.captureHasOperation(symbol.node.body,values,next);
  }
  if(node.kind==='call'){const type=node.children?.[0]&&this.descriptor(node.children[0],values);if(type?.tag==='callable'&&type.category==='operation')return true;}
  return (node.children??[]).some(child=>this.captureHasOperation(child,values,next));
 }
 /** Prepare only activated operation occurrences of this actual. The cache is
  * private to the actual's invocation; later pure reads reuse established data. */
 private prepareCapturedOperations(node:SyntaxNode,values:Map<string,Form>,active:Set<string>,seen=new Set<SyntaxNode>()):NativeEvaluation {
  node=this.semantic(node);const done=()=>this.nativeResult({tag:'unit'});if(seen.has(node)||!this.captureHasOperation(node,values))return done();const next=new Set(seen).add(node),results:NativeEvaluation[]=[];
  const visit=(child:SyntaxNode,local=values)=>{const result=this.prepareCapturedOperations(child,local,active,next);results.push(result);return result.status==='established'?undefined:result;};
  const observe=(child:SyntaxNode,local=values)=>{const result=this.nativeValue(child,local,active)??this.nativeFailure('unresolved','Captured operation activation lacks its required observation');results.push(result);if(result.status==='established'&&result.value)this.executionCaptureObservations?.set(this.semantic(child),result);return result;};
  const finish=()=>({...done(),obligations:results.flatMap(result=>result.obligations),usedInterfaces:results.flatMap(result=>result.usedInterfaces)});
  const failed=(result:NativeEvaluation)=>{const observed=results.includes(result)?results:[...results,result];return {...result,obligations:observed.flatMap(item=>item.obligations),usedInterfaces:observed.flatMap(item=>item.usedInterfaces)};};
  if(node.kind==='reference'||node.kind==='identifier'){
   const symbol=this.resolve(node),bound=symbol&&values.get(symbol.origin);if(bound?.native)return done();
   if(bound?.capturePreparation)return bound.capturePreparation()??this.nativeFailure('unresolved','Captured operation completion is unavailable');
   if(bound?.nativeArgument)return this.nativeFailure('unresolved','Captured operation lacks its original execution context');
   return symbol?.category==='let'&&symbol.node?.body?this.prepareCapturedOperations(symbol.node.body,values,active,next):done();
  }
  if(node.kind==='local'){
   const checked=this.nativeLocalChecks(node,values,active);results.push(checked);if(checked.status!=='established')return failed(checked);
   for(const child of (node.children??[]).filter(child=>child.kind!=='check')){const failure=visit(child);if(failure)return failed(failure);}return finish();
  }
  if(node.kind==='if'){
   const [guard,yes,no]=node.children??[];if(!guard||!yes||!no)return this.nativeFailure('unresolved','Captured operation conditional is incomplete');
   const failure=visit(guard);if(failure)return failed(failure);const condition=observe(guard);if(condition.status!=='established')return failed(condition);
   if(condition.value?.tag!=='boolean')return failed(this.nativeFailure('unresolved','Captured operation guard has no Boolean observation'));
   const branch=visit(condition.value.value?yes:no);return branch?failed(branch):finish();
  }
  if(node.kind==='match'){
   const [subject,...arms]=node.children??[];if(!subject)return this.nativeFailure('unresolved','Captured operation match has no subject');
   const failure=visit(subject);if(failure)return failed(failure);const result=observe(subject);if(result.status!=='established')return failed(result);
   const own=result.value?.tag==='opaque'?this.sourceVariants.get(result.value.origin):undefined,variant=result.value&&this.nativeConstructor(result.value);
   const constructor=own?.constructor??variant?.origin,payload:Form[]=own?own.payload.map(read=>({...this.nativeElementForms.get(read),nativeThunk:read,argument:read.argument})):variant?.payload.map(value=>this.nativeForm(value))??[];
   if(!constructor)return failed(this.nativeFailure('unresolved','Captured operation match has no exact constructor observation'));
   const selected=arms.find(arm=>arm.category!=='else'&&arm.children?.some(child=>child.kind==='reference'&&this.resolve(child)?.origin===constructor))??arms.find(arm=>arm.category==='else'),body=selected?.children?.at(-1);if(!selected||!body)return failed(this.nativeFailure('unresolved','Captured operation match has no admitted arm'));
   const local=new Map(values),parameters=selected.children?.find(child=>child.kind==='pattern-bindings')?.children??[];
   if(selected.category!=='else'&&parameters.length!==payload.length)return failed(this.nativeFailure('refuted','Captured operation match payload does not match its constructor'));
   for(const [index,parameter] of parameters.entries()){const symbol=this.graph.declarations.get(parameter);if(symbol)local.set(symbol.origin,{...payload[index],type:this.descriptor(parameter,values)});}
   const branch=visit(body,local);return branch?failed(branch):finish();
  }
  for(const child of node.children??[]){const failure=visit(child);if(failure)return failed(failure);}
  if(node.kind==='call'){const type=node.children?.[0]&&this.descriptor(node.children[0],values);if(type?.tag==='callable'&&type.category==='operation'){this.materializingCaptureOperation++;try{const result=observe(node);if(result.status!=='established')return failed(result);}finally{this.materializingCaptureOperation--;}}}
  return finish();
 }
 private delayedNativeArgument(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):Form {
  const form:Form={type:this.descriptor(node,values),nativeArgument:{node,values,active:new Set(active)},argument:{node,bindings:this.sourceBindings(values),active:new Set(active)}};
  if(this.executionActive){const previous=this.executionCaptureObservations,subtree=new Set<SyntaxNode>();const visit=(child:SyntaxNode)=>{subtree.add(this.semantic(child));for(const part of child.children??[])visit(part);};visit(node);
   // A nested actual may reuse observations of its own source occurrence from
   // this enclosing actual. A separately instantiated source body gets no cache.
   this.executionCaptureObservations=new Map([...(previous??[])].filter(([observed])=>subtree.has(observed)));
   try{form.captureOperations=this.captureHasOperation(node,values);if(form.captureOperations){form.captureIdentity=this.nextCaptureIdentity++;this.operationCaptureFrames.add(this.executionCaptureObservations);}let prepared=!form.captureOperations;
    form.nativeThunk=this.executionThunk(()=>this.nativeValue(node,values,active),()=>prepared);
    form.capturePreparation=this.executionThunk(()=>{const result=this.prepareCapturedOperations(node,values,active);if(result.status==='established'){prepared=true;if(this.executionCaptureObservations)this.completedCaptureFrames.add(this.executionCaptureObservations);}return result;});
   }
   finally{this.executionCaptureObservations=previous;}
  }
  return form;
 }
 private capturedObservationIdentity():number|undefined {
  const frame=this.executionCaptureObservations;if(!this.executionActive||!frame||!this.operationCaptureFrames.has(frame))return;
  let identity=this.captureFrameIdentities.get(frame);if(identity===undefined){identity=this.nextCaptureIdentity++;this.captureFrameIdentities.set(frame,identity);}return identity;
 }
 private observeCheckedValue(value:NativeValue,observation:string):NativeEvaluation {
  const node=this.graph.nodeScopes.keys().next().value as SyntaxNode|undefined;
  if(!node)return this.nativeFailure('unresolved','No checked source observation scope is available');
  return this.sourceValueObservation(value,node,observation);
 }
 private describeCheckedValue(value:NativeValue):CheckedSourceValue|undefined {
  if(value.tag!=='opaque')return;
  const returned=this.returnedSourceValues.get(value.origin),observe=(result:NativeEvaluation)=>returned?this.exportSourceResult(result,returned.node,returned.runtime):result;
  const record=this.sourceRecords.get(value.origin);if(record&&record.type===value.type&&record.scope===value.scope)return {kind:'record',type:record.type,fields:new Map([...record.fields].map(([name,read])=>[name,()=>observe(read()??this.nativeFailure('unresolved','Source record field lacks an admitted observation'))]))};
  const variant=this.sourceVariants.get(value.origin);if(variant&&variant.type===value.type&&variant.scope===value.scope)return {kind:'variant',type:variant.type,constructor:variant.constructor,payload:variant.payload.map(read=>()=>observe(read()??this.nativeFailure('unresolved','Source variant payload lacks an admitted observation')))};
 }
 private describeCheckedCallable(value:NativeValue):{type:TypeTerm}|undefined {
  if(value.tag!=='callable'&&value.tag!=='opaque')return;
  const retained=this.nativeCallableDescriptions.get(value.tag==='callable'?value.reference.origin:value.origin);if(!retained||nativeValueType(value)!==termKey(retained.type))return;
  if(retained.type.tag!=='callable')return;
  if(value.tag==='callable'){
   if(retained.type.category==='operation'||!same(value.reference,retained.reference))return;
  }else if(retained.type.category!=='operation'||value.scope!==retained.reference.scope)return;
  return {type:retained.type};
 }
 private retainedSourceCallable(value:NativeValue|undefined):{definition:SyntaxNode;values:Map<string,Form>;type:TypeTerm}|undefined {
  if(!value||!this.describeCheckedCallable(value))return;return this.nativeCallableSources.get(value.tag==='callable'?value.reference.origin:(value as Extract<NativeValue,{tag:'opaque'}>).origin);
 }
 private constructCheckedValue(type:TypeTerm,representation:Parameters<CheckedSourceEvaluator['construct']>[1]):NativeEvaluation {
  const head=type.tag==='apply'?type.head:type,origin=head.tag==='atom'?head.origin:undefined,symbol=origin?this.graph.symbols.get(origin):undefined,definition=symbol?.node;
  const category=definition?.kind??symbol?.external?.representation;
  if(!symbol||!['record','variant'].includes(category??''))return {...this.nativeFailure('refuted','No checked source representation authorises this descriptor'),category:'invalidity'};
  const substitutions=new Map<string,TypeTerm>();
  const generics=definition?(definition.genericParameters??[]).map(generic=>this.graph.declarations.get(generic)?.origin):symbol.external?.generics?.map(generic=>generic.origin)??[];
  if(generics.length!==(type.tag==='apply'?type.arguments.length:0))return {...this.nativeFailure('refuted','Representation descriptor lacks its exact generic arguments'),category:'invalidity'};
  if(type.tag==='apply')for(const [i,name] of generics.entries())if(name)substitutions.set(name,type.arguments[i]);
  const descriptor=termKey(type),valueOrigin=`source-import:${++this.importedValueCounter}:${origin}`,scope=symbol.scope.id;
  if(representation.kind==='record'){
   if(category!=='record')return {...this.nativeFailure('refuted','Descriptor does not authorise a record'),category:'invalidity'};
   const fields=definition?(definition.children?.find(child=>child.kind==='field-list')?.children??[]).map(field=>({name:field.name!,type:this.staticResult.declarations.find(d=>d.origin===this.graph.declarations.get(field)?.origin)?.type})):Object.entries(symbol.external?.fields??{}).map(([name,type])=>({name,type}));
   if(fields.length!==representation.fields.size||fields.some(field=>!representation.fields.has(field.name)))return {...this.nativeFailure('refuted','Record fields do not match their checked declaration'),category:'invalidity'};
   for(const field of fields){const input=representation.fields.get(field.name);if(!input||!field.type||termKey(substitute(field.type,substitutions))!==nativeValueType(input))return {...this.nativeFailure('refuted','Record field has a different checked descriptor'),category:'invalidity'};}
   if(origin===standardOrigin('Core','Unit'))return this.nativeResult({tag:'unit'});
   if(origin===standardOrigin('Integer','Division')){const quotient=representation.fields.get('quotient'),remainder=representation.fields.get('remainder');if(quotient?.tag==='integer'&&remainder?.tag==='natural')return this.nativeResult({tag:'division',quotient:quotient.value,remainder:remainder.value});}
   this.sourceRecords.set(valueOrigin,{type:descriptor,scope,fields:new Map([...representation.fields].map(([name,value])=>[name,()=>this.nativeResult(value)]))});
  }else{
   if(category!=='variant')return {...this.nativeFailure('refuted','Descriptor does not authorise a variant'),category:'invalidity'};
   const constructor=this.graph.symbols.get(representation.constructor),constructorType=this.staticResult.declarations.find(d=>d.origin===constructor?.origin)?.type??constructor?.external?.type,payloadTypes=constructorType?.tag==='callable'?constructorType.parameters:constructor?symbol.external?.constructors?.[constructor.name]:undefined;
   if(!constructor||constructor.owner!==origin||!payloadTypes||payloadTypes.length!==representation.payload.length||payloadTypes.some((p,i)=>termKey(substitute(p,substitutions))!==nativeValueType(representation.payload[i])))return {...this.nativeFailure('refuted','Variant constructor or payload does not match checked source'),category:'invalidity'};
   const native=this.nativeConstructorValue(constructor.origin,constructor.name,origin!,type,representation.payload);if(native)return native;
   this.sourceVariants.set(valueOrigin,{type:descriptor,scope,constructor:representation.constructor,payload:representation.payload.map(value=>()=>this.nativeResult(value))});
  }
  return this.nativeResult({tag:'opaque',type:descriptor,origin:valueOrigin,scope});
 }
 private semantic(node:SyntaxNode):SyntaxNode {node=clean(node);return this.graph.operatorApplications.get(node)??node;}
 /** E.6 consumes the exact mathematical applicability independently of invocation. */
 resolveSourceOperator(request:SourceOperatorRequest):OperatorSelection {
  const typed=(tree:OperatorTree):SyntaxNode=>{const node=elaborateOperatorTree(this.graph,tree,request.node);this.operatorTypes.set(node,tree.type);return node;};
  const args=request.arguments.map(typed),assumptions:Record<string,Formula>={};
  for(let lexical=this.graph.nodeScopes.get(request.node);lexical;lexical=lexical.parent){
   const owner=lexical.node;if(owner&&['fn','lambda','predicate','operator-declaration'].includes(owner.kind)){
    for(const [i,clause] of [...(owner.children?.find(c=>c.kind==='applicability-clause')?.children??[]),...(owner.contract?.children??[])].entries()){const form=this.form(clause);if(form.formula)assumptions[`${lexical.id}:declared:${i}`]=form.formula;}
    const origin=this.graph.declarations.get(owner)?.origin;if(origin)for(const [i,fact] of (this.options.signatureFacts?.[origin]??[]).entries())assumptions[`${origin}:signature:${i}`]=fact;
   }
  }
  const scope={scope:request.scope,occurrence:`${request.source}:${request.operator.span.start}:${request.operator.span.end}`,
   domain:JSON.stringify(args.map((node,i)=>({term:demandTerm(node,new Map(),this.graph),type:termKey(request.arguments[i].type)}))),assumptions,
   dependencies:Object.fromEntries([...this.parsed.map(p=>[p.source,p.sourceSha256]),...this.environment.modules.map(m=>[m.origin,interfaceDigest(m)])])};
  const candidates:OperatorCandidate[]=[],checkedEvidence:ScopedOperatorEvidence[]=[];
  for(const candidate of request.candidates){
   const values=new Map<string,Form>();for(const [origin,type] of Object.entries(candidate.substitution))values.set(origin,{type});
   for(const [i,parameter] of (candidate.definition?.parameters??[]).entries()){
    const symbol=this.graph.declarations.get(parameter);if(!symbol||!args[i])continue;
    values.set(symbol.origin,{term:this.term(args[i],new Map(),new Set(),false),type:request.arguments[i].type,nativeArgument:{node:args[i],values:new Map(),active:new Set()},argument:{node:args[i],bindings:new Map(),active:new Set()}});
   }
   const written=candidate.definition?.children?.find(n=>n.kind==='applicability-clause')?.children??[];
   const forms=written.map(clause=>this.form(clause,values,new Set([candidate.origin])));
   const needs=written.map(clause=>demandRequirements(this.demand(clause,'complete',this.sourceBindings(values)).equation)),grounded=new Set<number>();
   for(let changed=true;changed;){changed=false;for(let i=0;i<forms.length;i++)if(!grounded.has(i)&&forms[i].formula&&!needs[i].gaps.length){
    const premises=[...Object.values(assumptions),...[...grounded].map(j=>forms[j].formula!)];
    if(needs[i].formulas.every(f=>this.decide(f,premises).status==='established')){grounded.add(i);changed=true;}
   }}
   const applicability=candidate.definition&&grounded.size===forms.length?all(forms.map(f=>f.formula!)):{tag:'atom' as const,origin:`UnformedOperatorApplicability:${candidate.origin}:${scope.domain}`};
   const instance=JSON.stringify(Object.entries(candidate.substitution).map(([key,value])=>[key,termKey(value)]).sort(([a],[b])=>a.localeCompare(b)));
   const invocation=all((candidate.definition?.contract?.children??[]).map(clause=>this.form(clause,values,new Set([candidate.origin]))).flatMap(f=>f.formula?[f.formula]:[]));
   const meaning=candidate.definition?{parameters:candidate.type.parameters.map(termKey),result:termKey(candidate.type.result),definition:JSON.stringify([candidate.revision,candidate.definition]),caller:JSON.stringify([candidate.definition.contract??null,invocation]),observation:JSON.stringify(this.demand(candidate.definition.body??candidate.definition).equation),identities:JSON.stringify([candidate.origin,candidate.revision,request.arguments.map(t=>termKey(t.type))])}:undefined;
   candidates.push({origin:candidate.origin,revision:candidate.revision,instance,signature:candidate.signature,applicability,invocation,meaning,provenance:[candidate.origin,candidate.revision,'E.6']});
   const decision=this.decide(applicability,Object.values(assumptions));
   checkedEvidence.push({origin:candidate.origin,revision:candidate.revision,instance,scope,proposition:applicability,status:decision.status,provenance:[candidate.revision,decision.method],reason:forms.find(f=>f.gap)?.gap});
  }
  const context={...this.proofContext(request.node,assumptions),scope:scope.scope};
  return resolveOperator({scope,candidates,checkedEvidence,context,proofs:this.options.operatorProofs,certificates:this.options.operatorEquivalences,generic:request.generic});
 }
 private source(n:SyntaxNode){return this.graph.nodeScopes.get(n)?.source??this.parsed[0]?.source??'unknown';}
 private formationDefect(n:SyntaxNode):Diagnostic|undefined {
  return this.staticResult.diagnostics.find(d=>d.primary.source===this.source(n)&&d.primary.span.start>=n.span.start&&d.primary.span.end<=n.span.end&&['established-invalidity','established-ambiguity','established-contradiction'].includes(d.judgement));
 }
 private log(n:SyntaxNode,kind:MathematicalCheck['kind'],clause:string,status:MathematicalStatus,mechanism:string,fields:Partial<MathematicalCheck>={},failedPremise?:string){
  const entry:MathematicalCheck={source:this.source(n),span:n.span,kind,clause,status,mechanism,...fields};this.checks.push(entry);
  if(status==='unresolved'||status==='invalid'||status==='contradictory'||status==='refuted'){
   const code=status==='unresolved'?'E_MATH_UNRESOLVED':status==='contradictory'?'E_MATH_CONTRADICTION':status==='refuted'||entry.proofCategory==='refutation'?'E_MATH_REFUTED':'E_MATH_INVALID';
   const judgement=status==='unresolved'?'unresolved':status==='contradictory'?'established-contradiction':'established-invalidity';
   const d=diagnostic(entry.source,n.span,code,kind==='proof'?'evidence':kind==='contract'?'contract':'evidence',judgement,entry.reason??`${kind} ${status}`);
   if(status==='unresolved'){
    this.graph.linkSyntaxCauses(d,n);
    if(d.dependencies.length)d.code='E_SYNTAX_DEPENDENCY';
    if(entry.reason&&/budget (?:exceeded|exhausted|reached)|(?:step|atom|instance|resource) limit/i.test(entry.reason))d.capability={kind:'resource-limit',detail:entry.reason};
    else if(entry.proofCategory==='unsupported')d.capability={kind:'unsupported-analysis',detail:d.message};
   }
   if(failedPremise){
    const cause=this.failedProofs.get(failedPremise);
    if(cause)linkCause(d,cause);
   }
   if(kind==='proof'&&entry.origin)this.failedProofs.set(entry.origin,d);
   // Keep source occurrences even when a displayed condition is simplified.
   // A contract diagnostic must retain both the caller promise and the distinct
   // protected-use requirement; neither is an asserted truth or countermodel.
   d.obligations=entry.occurrences?.length?[...entry.occurrences]:[
    ...(entry.published??[]).map(proposition=>({proposition,role:'caller-condition',classification:'static-required',source:entry.source,span:n.span,scope:this.graph.nodeScopes.get(n)?.id,protectedUse:{source:entry.source,span:n.span},rule:clause})),
    ...(entry.requirements??[]).map(proposition=>({proposition,role:'requirement',classification:'static-required',source:entry.source,span:n.span,scope:this.graph.nodeScopes.get(n)?.id,protectedUse:{source:entry.source,span:n.span},rule:clause})),
    ...(entry.formula?[{proposition:entry.formula,role:kind,classification:'static-required',source:entry.source,span:n.span,scope:this.graph.nodeScopes.get(n)?.id,protectedUse:{source:entry.source,span:n.span},rule:clause}]:[]),
   ];
   d.evidence=[{mechanism,origin:entry.origin,formula:entry.formula,...(entry.proofCategory?{proofCategory:entry.proofCategory}:{}),...(entry.countermodel!==undefined?{countermodel:entry.countermodel}:{})}];this.diagnostics.push(d);
  }
  return entry;
 }
 private gap(n:SyntaxNode,kind:string){this.gaps.add(kind);return {gap:kind};}
 private resolve(n:SyntaxNode){const r=this.graph.references.get(n)??this.graph.resolve(n);return r.status==='resolved'?r.access[0].symbol:undefined;}
 /** A data term is an opaque, origin-preserving argument to a proposition, not a proved Boolean. */
 private descriptor(node:SyntaxNode,values=new Map<string,Form>()):TypeTerm|undefined {
  const synthetic=this.operatorTypes.get(node);if(synthetic)return synthetic;
  const expression=this.staticResult.expressions.find(x=>x.source===this.source(node)&&x.span.start===node.span.start&&x.span.end===node.span.end);
  const symbol=node.kind==='reference'?this.resolve(node):this.graph.declarations.get(node);
  const type=(symbol&&values.get(symbol.origin)?.type)??expression?.type??this.staticResult.declarations.find(x=>x.origin===symbol?.origin)?.type??symbol?.external?.type;
  return type?substitute(type,new Map([...values].flatMap(([key,value])=>value.type?[[key,value.type] as const]:[]))):undefined;
 }
 private accompanied(result:NativeEvaluation|undefined,inputs:NativeEvaluation[]):NativeEvaluation|undefined {
  return result&&inputs.length?{...result,obligations:[...inputs.flatMap(x=>x.obligations),...result.obligations],usedInterfaces:[...inputs.flatMap(x=>x.usedInterfaces),...result.usedInterfaces]}:result;
 }
 private nativeResult(value:NativeValue):NativeEvaluation {return {status:'established',value,obligations:[],usedInterfaces:[]};}
 private nativeFailure(status:'refuted'|'unresolved'|'engine-failure',reason:string):NativeEvaluation {return {status,reason,category:status==='refuted'?'refutation':status==='engine-failure'?'engine-failure':'unsupported',obligations:[],usedInterfaces:[]};}
 private recursiveGroup(origin:string):SourceRecursionGroup|undefined {return this.recursion.groups.find(group=>group.memberOrigins.includes(origin));}
 private recursiveUseKey(origin:string,observation:string,args:readonly string[],source:string,start:number,end:number):string {return JSON.stringify([origin,observation,args,source,start,end]);}
 private recordRecursiveObservation(node:SyntaxNode,origin:string,args:readonly SourceRecursionArgument[],observation:string,result:SourceRecursionObservation):void {
  const argument=(value:SourceRecursionArgument):unknown=>value.tag==='value-observation'?{tag:value.tag,type:value.type,observation:this.recursiveListReads.get(value)?.get(0)??'not-demanded'}:value.tag==='list-observation'?{tag:value.tag,length:value.length,elementType:value.elementType,...(value.type?{type:value.type}:{}),observations:[...(this.recursiveListReads.get(value)??new Map()).entries()].sort(([a],[b])=>a-b).map(([index,result])=>({index,result}))}:recursionJson(value);
  const record:RecursiveObservationRecord={source:this.source(node),span:{...node.span},origin,observation,arguments:args.map(argument),status:result.status,...(result.completion?{completion:result.completion}:{}),...(result.targetDigest?{targetDigest:result.targetDigest}:{}),...(result.value?{value:recursionJson(result.value)}:{}),...(result.reason?{reason:result.reason}:{}),...(result.conditionMechanisms?.length?{conditionMechanisms:result.conditionMechanisms.map(mechanism=>recursionJson(mechanism))}:{})};
  const key=JSON.stringify(record);if(!this.recordedRecursionObservations.has(key)){this.recordedRecursionObservations.add(key);this.recursiveObservations.push(record);}
 }
 private recursiveListArgument(sequence:NativeSequence,evidence:Set<NativeEvaluation>,type?:string):SourceRecursionArgument {
  const reads=new Map<number,unknown>(),argument:Extract<SourceRecursionArgument,{tag:'list-observation'}>={tag:'list-observation',length:sequence.items.length,elementType:sequence.elementType,...(type?{type}:{}),read:index=>{
   const observed=sequence.items[index]?.();if(observed)evidence.add(observed);
   const result=observed?.status==='established'&&observed.value?{status:'established' as const,value:observed.value}:observed?.status==='engine-failure'?{status:'engine-failure' as const,category:'engine-failure' as const,reason:observed.reason}:observed?.status==='refuted'?{status:'refuted' as const,category:'refutation' as const,reason:observed.reason}:{status:'unresolved' as const,category:observed?.completion==='partial-bottom'?'noncompletion' as const:'unsupported' as const,reason:observed?.reason??'The demanded list element has no admitted observation'};
   reads.set(index,recursionJson(result));return result;
  }};this.recursiveListReads.set(argument,reads);return argument;
 }
 private recursiveValueArgument(type:string,read:()=>NativeEvaluation|undefined):SourceRecursionArgument {
  const reads=new Map<number,unknown>(),argument:Extract<SourceRecursionArgument,{tag:'value-observation'}>={tag:'value-observation',type,read:()=>{
   const observed=read(),result=observed?.status==='established'&&observed.value?{status:'established' as const,value:observed.value}:observed?.status==='engine-failure'?{status:'engine-failure' as const,category:'engine-failure' as const,reason:observed.reason}:observed?.status==='refuted'?{status:'refuted' as const,category:'refutation' as const,reason:observed.reason}:{status:'unresolved' as const,category:observed?.completion==='partial-bottom'?'noncompletion' as const:'unsupported' as const,reason:observed?.reason??'The demanded argument has no admitted observation'};
   reads.set(0,recursionJson(result));return result;
  }};this.recursiveListReads.set(argument,reads);return argument;
 }
 /** Only the matched theorem observation is consumed. The original recursive body
  * is never entered as a host-language recursion after its certificate succeeds. */
 private nativeRecursive(definition:SyntaxNode,values:Map<string,Form>,active:Set<string>,node:SyntaxNode=definition):NativeEvaluation|undefined {
  const origin=this.graph.declarations.get(definition)?.origin;if(!origin)return;
  const group=this.recursiveGroup(origin);if(!group)return;
  if(group.status!=='established')return this.nativeFailure(group.status==='engine-failure'?'engine-failure':['invalid','refuted','ambiguous'].includes(group.status)?'refuted':'unresolved',group.reason??'Recursive source interpretation is not admitted');
  const requestedOrigin=this.executionObservation&&sourceRecursionEntryOrigin(this.graph,this.recursion,this.executionObservation.origin);
  const observation=requestedOrigin===origin?this.executionObservation!.observation:'complete',observationName=typeof observation==='string'?observation:`prefix:${observation.length}`;
  const contract=sourceRecursionDemand(this.recursion,origin,observationName);
  if(!contract)return this.nativeFailure('unresolved','The matched recursive interpretation has no complete observation interface');
  const args:SourceRecursionArgument[]=[],evidence=new Set<NativeEvaluation>();
  for(const [index,parameter] of (definition.parameters??[]).entries()){
   const symbol=this.graph.declarations.get(parameter),bound=symbol&&values.get(symbol.origin),type=this.descriptor(parameter,values),requested=contract.arguments.find(request=>request.argument===index)?.observation;
   if(!symbol||!type)return this.nativeFailure('unresolved','Recursive argument lacks its exact checked descriptor');
   const read=()=>{
    const result=bound?.native?this.nativeResult(bound.native):bound?.nativeThunk?bound.nativeThunk():bound?.nativeArgument?this.nativeValue(bound.nativeArgument.node,bound.nativeArgument.values,bound.nativeArgument.active??active):undefined,value=result?.value;
    if(value?.tag==='callable'&&this.describeCheckedCallable(value)){
     const retained=this.nativeCallableDescriptions.get(value.reference.origin),canonical=retained?.declaration&&sourceRecursionImportedCallable(this.recursion,origin,retained.declaration,termKey(retained.type));
     if(canonical){evidence.add(result!);return {...result!,value:canonical};}
    }
    // A forced higher-kinded instance can still be a private source handle.
    // Complete standard carriers at the strict datum boundary, never at binding.
    const observed=group.profile==='partial-continuous'||group.profile==='well-founded-ranked'?this.completeNativeResult(result,node):result;
    if(observed)evidence.add(observed);
    return observed;
   };
   if(!requested){args.push(this.recursiveValueArgument(termKey(type),read));continue;}
   if(requested==='native-list-spine'&&bound?.nativeArgument){
    const sequence=this.nativeSequence(bound.nativeArgument.node,bound.nativeArgument.values,bound.nativeArgument.active??active);
    if(sequence&&!('status' in sequence)){args.push(this.recursiveListArgument(sequence,evidence));continue;}
   }
   let value:NativeEvaluation|undefined;
   if(bound?.native)value=this.nativeResult(bound.native);
   else if(bound?.nativeThunk)value=bound.nativeThunk();
   else if(bound?.nativeArgument)value=this.nativeValue(bound.nativeArgument.node,bound.nativeArgument.values,bound.nativeArgument.active??active);
   if(value)evidence.add(value);
   if(value?.status==='engine-failure')return value;
   if(value?.status==='established'&&value.value&&contract.carrier.kind==='inductive-list'&&termKey(type)===contract.carrier.listType&&contract.carrier.constructors){
    const sequence=this.nativeNominalSequence(value.value,contract.carrier.listType,contract.carrier.elementType,contract.carrier.constructors);
    if(sequence&&'status' in sequence)return sequence;
    if(sequence){
     if(requested==='native-list-spine'){args.push(this.recursiveListArgument(sequence,evidence,contract.carrier.listType));continue;}
     const items:NativeValue[]=[];for(const read of sequence.items){const element=read();if(!element||element.status!=='established'||!element.value)return element??this.nativeFailure('unresolved','Nominal inductive element observation is unavailable');evidence.add(element);items.push(element.value);}
     args.push({tag:'inductive-list',type:contract.carrier.listType,elementType:sequence.elementType,items});continue;
    }
   }
   if(value?.status==='established'&&value.value)args.push(value.value);
   else args.push({tag:'unavailable',type:termKey(type)});
  }
  const typeArguments=new Map((definition.genericParameters??[]).flatMap(parameter=>{const generic=this.graph.declarations.get(parameter),actual=generic&&values.get(generic.origin)?.type;return generic&&actual?[[generic.origin,actual] as const]:[];}));
  let result=observeSourceRecursion(this.recursion,{origin,arguments:args,observation,scope:this.graph.symbols.get(origin)!.scope.id,typeArguments,callbackConsumer:this.nativeConsumer(node,values,true)});
  if(result.nominalList){
   const representation=result.nominalList,signature=this.staticResult.declarations.find(d=>d.origin===origin)?.type,resultType=signature?.tag==='callable'?substitute(signature.result,typeArguments):undefined;
   if(!resultType||termKey(resultType)!==representation.type)return this.nativeFailure('engine-failure','Nominal recursive result lost its exact checked descriptor');
   let realised=this.constructCheckedValue(resultType,{kind:'variant',constructor:representation.constructors.empty,payload:[]});
   const constructor=this.graph.symbols.get(representation.constructors.item),constructorType=this.staticResult.declarations.find(d=>d.origin===constructor?.origin)?.type;
   if(constructorType?.tag!=='callable'||constructorType.parameters.length!==2||termKey(constructorType.parameters[0])!==representation.elementType||termKey(constructorType.parameters[1])!==representation.type)return this.nativeFailure('engine-failure','Recursive nominal reconstruction changed its admitted constructor signature');
   for(let index=representation.length-1;index>=0&&realised.status==='established'&&realised.value;index--){
    const selected=index,tail=realised.value,valueOrigin=`source-recursion:${++this.importedValueCounter}:${constructor!.owner}`,scope=constructor!.scope.id;
    this.sourceVariants.set(valueOrigin,{type:representation.type,scope,constructor:constructor!.origin,payload:[()=>{const value=representation.read(selected);return value.status==='established'&&value.value?this.nativeResult(value.value):this.nativeFailure(value.status==='engine-failure'?'engine-failure':['invalid','refuted','ambiguous'].includes(value.status)?'refuted':'unresolved',value.reason??'Nominal recursive element has no admitted observation');},()=>this.nativeResult(tail)]});
    realised=this.nativeResult({tag:'opaque',type:representation.type,origin:valueOrigin,scope});
   }
   result={...realised,...(realised.status==='established'?{completion:'returned' as const}:{}),targetDigest:result.targetDigest,usedInterfaces:[...result.usedInterfaces,...realised.usedInterfaces]};
  }
  const observed={...result,...this.accompanied(result,[...evidence])};
  this.recordRecursiveObservation(node,origin,args,observationName,observed);return observed;
 }
 private nativeConsumer(node:SyntaxNode,values=new Map<string,Form>(),includeEvidence=false):SourceRecursionNativeConsumer {
  return {...this.options.native,environment:this.environment,scope:this.graph.nodeScopes.get(node)?.id??this.source(node),invocationEvidence:this.executionActive&&includeEvidence?this.localProofWitnesses(node,values).map(witness=>witness.evidence):[],callbacks:{...this.options.native?.callbacks,...Object.fromEntries(this.nativeCallbacks)},observeValue:(value,observation)=>this.sourceValueObservation(value,node,observation),recordInvocationCondition:(reference,args,mechanism)=>{
   if(mechanism.path.endsWith('.checked-proof'))for(const witness of this.localProofWitnesses(node,values))if(formulaEqual(witness.evidence.formula,mechanism.formula))this.retainLocalProof(witness);
   if(mechanism.result.status==='engine-failure')this.executionRuntime?.recordMechanismFailure?.({origin:reference.origin,source:this.source(node),sourceDigest:this.parsed.find(source=>source.source===this.source(node))?.sourceSha256??'',span:{...node.span},scope:this.graph.nodeScopes.get(node)?.id??this.source(node),arguments:args.map(value=>JSON.stringify(nativeValueTerm(value))),observation:'retained-invocation-condition',route:0,invocationCondition:mechanism.formula,conditionPath:mechanism.path,failure:mechanism.result});
  }};
 }
 private sourceValueObservation(value:NativeValue,node:SyntaxNode,observation:string,active=new Set<string|NativeValue>()):NativeEvaluation {
  if(value.tag==='opaque'){
   const record=this.sourceRecords.get(value.origin);
   if(record){
    if(record.type!==value.type||record.scope!==value.scope)return this.nativeFailure('refuted','Record observation differs from its exact source value');
    if(active.has(value.origin))return this.nativeFailure('unresolved','Recursive record observation requires its admitted interpretation');
    if(['descriptor','shape'].includes(observation))return this.nativeResult(value);
    const path=observation.startsWith('field:')?observation.split(':'):undefined,fields=path?[record.fields.get(path[1])]:['complete','value'].includes(observation)?[...record.fields.values()]:undefined;
    if(!fields)return this.nativeFailure('unresolved',`No source record observation contract for ${observation}`);
    const results:NativeEvaluation[]=[];
    for(const field of fields){
     const read=field?.();if(!read)return this.nativeFailure('unresolved','The requested source record field has no established observation');
     if(read.status!=='established'||!read.value)return read;
     const transferred=this.transferNative(read,node)!;if(transferred.status!=='established'||!transferred.value)return transferred;
     const checked=this.sourceValueObservation(transferred.value,node,path?path.slice(2).join(':')||'complete':'complete',new Set(active).add(value.origin));
     if(checked.status!=='established')return checked;results.push(transferred,checked);
    }
    return {status:'established',value,obligations:results.flatMap(r=>r.obligations),usedInterfaces:results.flatMap(r=>r.usedInterfaces)};
   }
   const variant=this.sourceVariants.get(value.origin);
   if(variant){
    if(variant.type!==value.type||variant.scope!==value.scope)return this.nativeFailure('refuted','Variant observation differs from its exact source value');
    if(active.has(value.origin))return this.nativeFailure('unresolved','Recursive variant observation requires its admitted interpretation');
    if(['constructor-tag','descriptor','shape'].includes(observation))return this.nativeResult(value);
    let payload:NativeElement[]|undefined,requested='complete';
    if(observation.startsWith('payload:')){
     let projection:{constructor?:string;index?:number;observation?:string};try{projection=JSON.parse(observation.slice(8));}catch{return this.nativeFailure('refuted','Malformed variant payload observation');}
     if(projection.constructor!==variant.constructor||!Number.isSafeInteger(projection.index)||projection.index!<0||!variant.payload[projection.index!])return this.nativeFailure('refuted','Variant payload observation has a different constructor or index');
     payload=[variant.payload[projection.index!]];requested=projection.observation??'complete';
    }else if(['complete','value'].includes(observation))payload=variant.payload;
    if(!payload)return this.nativeFailure('unresolved',`No source variant observation contract for ${observation}`);
    const results:NativeEvaluation[]=[];for(const read of payload){const observed=read();if(!observed||observed.status!=='established'||!observed.value)return observed??this.nativeFailure('unresolved','The requested source variant payload is unavailable');
     const transferred=this.transferNative(observed,node)!;if(transferred.status!=='established'||!transferred.value)return transferred;
     const checked=this.sourceValueObservation(transferred.value,node,requested,new Set(active).add(value.origin));if(checked.status!=='established')return checked;results.push(transferred,checked);
    }
    return {status:'established',value,obligations:results.flatMap(r=>r.obligations),usedInterfaces:results.flatMap(r=>r.usedInterfaces)};
   }
   if(this.dimensionalValues[value.origin])return this.dimensionalObservation(value,node,observation);
  }
  const condition=this.executionRuntime?.observe?.(value,observation)??this.options.native?.observeValue?.(value,observation);
  if(condition&&condition.status!=='established')return this.nativeFailure(condition.status,condition.reason??'Independent value observation is not established');
  // A finite container retains its payload's observation obligations. Its
  // descriptor or constructor tag does not request those complete payloads.
  const children=['complete','value'].includes(observation)?containedNativeValues(value):[];
  if(children.length){
   if(active.has(value))return this.nativeFailure('unresolved','Cyclic native container observation requires its admitted interpretation');
   const results:NativeEvaluation[]=[],next=new Set(active).add(value);
   for(const child of children){const observed=this.sourceValueObservation(child,node,'complete',next);if(observed.status!=='established')return observed;results.push(observed);}
   return {status:'established',value,obligations:results.flatMap(result=>result.obligations),usedInterfaces:results.flatMap(result=>result.usedInterfaces)};
  }
  return this.nativeResult(value);
 }
 private sourceRecord(node:SyntaxNode,type:string,values:Map<string,Form>,active:Set<string>):NativeEvaluation {
  if(type===`@${standardOrigin('Core','Unit')}`)return this.nativeResult({tag:'unit'});
  const source=this.source(node),revision=this.parsed.find(p=>p.source===source)!.sourceSha256;
  const captures=[...values].filter(([,v])=>v.native||v.term||v.argument||v.type).sort(([a],[b])=>a.localeCompare(b)).map(([origin,v])=>[origin,v.native??v.term??(v.argument?demandTerm(v.argument.node,v.argument.bindings,this.graph):v.type&&termKey(v.type))]);
  const identity=createHash('sha256').update(JSON.stringify([revision,node.span,type,captures,this.executionRuntime?.identity,this.capturedObservationIdentity()],(_,v)=>typeof v==='bigint'?{integer:String(v)}:v)).digest('hex'),origin=`source-record:${identity}`,scope=`source:${revision}`;
  const fields=new Map<string,()=>NativeEvaluation|undefined>();
  for(const field of node.children?.find(c=>c.kind==='field-initialisers')?.children??[])if(field.body&&field.name){const body=field.body,bindings=new Map(values),ancestors=new Set(active);fields.set(field.name,this.executionThunk(()=>this.nativeValue(body,bindings,ancestors)));}
  this.sourceRecords.set(origin,{type,scope,fields});return this.nativeResult({tag:'opaque',type,origin,scope});
 }
 /** Source field observations stay lazy. A complete native boundary converts
  * a public standard record to the same carrier used by its native library. */
 private completeNativeResult(result:NativeEvaluation|undefined,node:SyntaxNode,active=new Set<NativeValue|string>(),completeNominal=false):NativeEvaluation|undefined {
  if(!result||result.status!=='established'||!result.value)return result;
  const value=result.value,key=value.tag==='opaque'?value.origin:value;
  if(active.has(key))return this.nativeFailure('unresolved','Cyclic native value requires its admitted observation interpretation');
  const next=new Set(active).add(key);
  const collected:NativeEvaluation[]=[result],read=(input:NativeEvaluation|undefined):NativeValue|undefined=>{const completed=this.completeNativeResult(input,node,next,completeNominal);if(completed)collected.push(completed);return completed?.status==='established'?completed.value:undefined;};let output:NativeValue=value;
  const variant=value.tag==='opaque'?this.sourceVariants.get(value.origin):undefined,constructor=variant&&this.graph.symbols.get(variant.constructor);
  if(value.tag==='opaque'&&variant?.descriptor&&variant.type===value.type&&variant.scope===value.scope&&constructor?.owner&&['Option','Result','Ordering'].some(name=>constructor.owner===standardOrigin('Core',name))){
   const payload:NativeValue[]=[];for(const element of variant.payload){const child=read(this.transferNative(element(),node));if(!child)return collected.find(result=>result.status!=='established')??this.nativeFailure('unresolved','Complete standard variant observation lacks its payload');payload.push(child);}
   const completed=this.nativeConstructorValue(constructor.origin,constructor.name,constructor.owner,variant.descriptor,payload);
   if(!completed||completed.status!=='established'||!completed.value)return completed??this.nativeFailure('unresolved','Standard variant has no admitted native completion');
   collected.push(completed);output=completed.value;
  }else if(value.tag==='opaque'&&variant?.descriptor&&variant.type===value.type&&variant.scope===value.scope&&constructor?.owner===standardOrigin('Collections','List')){
   const parts=this.nativeListParts(value,variant.descriptor);if('status' in parts)return parts;
   if(parts.tag==='empty')output={tag:'list',elementType:parts.elementType,items:[]};
   else{const head=read(this.transferNative(parts.head(),node)),tail=read(this.transferNative(parts.tail(),node));if(!head||!tail)return collected.find(result=>result.status!=='established')??this.nativeFailure('unresolved','Complete List observation lacks its payload');if(tail.tag!=='list'||tail.elementType!==parts.elementType)return this.nativeFailure('refuted','Complete List tail changes its exact carrier');output={...tail,items:[head,...tail.items]};}
  }else if(value.tag==='opaque'&&value.type===`@${standardOrigin('Integer','Division')}`){
   const record=this.sourceRecords.get(value.origin);if(!record||record.type!==value.type||record.scope!==value.scope)return result;
   const quotient=read(this.transferNative(record.fields.get('quotient')?.(),node));if(!quotient)return collected.find(result=>result.status!=='established')??this.nativeFailure('unresolved','Complete Division observation lacks its quotient');
   const remainder=read(this.transferNative(record.fields.get('remainder')?.(),node));
   const failed=collected.find(result=>result.status!=='established');if(failed)return failed;
   if(quotient?.tag!=='integer'||remainder?.tag!=='natural')return this.nativeFailure('unresolved','Complete Division observation lacks its exact quotient and remainder');output={tag:'division',quotient:quotient.value,remainder:remainder.value};
  }else if(completeNominal&&value.tag==='opaque'){
   // Ordinary native conversion (including a dimensional producer) must
   // preserve lazy, selective reads. At the public boundary retain the
   // private nominal identity and replace only fully established children.
   const record=this.sourceRecords.get(value.origin);
   if(record||variant){
    const owner=record??variant!;
    if(owner.type!==value.type||owner.scope!==value.scope)return this.nativeFailure('refuted','Nominal result differs from its exact descriptor or scope');
    const materialise=(reader:NativeElement):NativeElement|undefined=>{
     const child=read(this.transferNative(reader(),node));if(!child)return;
     const completed=collected[collected.length-1];
     const retained:NativeElement=Object.assign(()=>completed,{value:child,argument:reader.argument});
     const form=this.nativeElementForms.get(reader);if(form)this.nativeElementForms.set(retained,form);
     return retained;
    };
    const missing=()=>collected.find(r=>r.status!=='established')??this.nativeFailure('unresolved','Nominal child lacks an admitted finite representation');
    if(record){
     const fields=new Map<string,NativeElement>();
     for(const [label,reader] of record.fields){const field=materialise(reader);if(!field)return missing();fields.set(label,field);}
     this.sourceRecords.set(value.origin,{...record,fields});
    }else if(variant){
     const payload:NativeElement[]=[];
     for(const reader of variant.payload){const element=materialise(reader);if(!element)return missing();payload.push(element);}
     this.sourceVariants.set(value.origin,{...variant,payload});
    }
   }
  }else if(value.tag==='option'&&value.value!==null){const child=read(this.nativeResult(value.value));if(child)output={...value,value:child};else return collected.find(result=>result.status!=='established')??this.nativeFailure('unresolved','Option payload lacks its complete native observation');}
  else if(value.tag==='result'){const child=read(this.nativeResult(value.value));if(child)output={...value,value:child};else return collected.find(result=>result.status!=='established')??this.nativeFailure('unresolved','Result payload lacks its complete native observation');}
  else if(value.tag==='list'||value.tag==='finite-set'){const items:NativeValue[]=[];for(const item of value.items){const child=read(this.nativeResult(item));if(!child)return collected.find(result=>result.status!=='established')??this.nativeFailure('unresolved','Collection item lacks its complete native observation');items.push(child);}output={...value,items};}
  else if(value.tag==='finite-map'){const entries:{key:NativeValue;value:NativeValue}[]=[];for(const entry of value.entries){const key=read(this.nativeResult(entry.key)),item=read(this.nativeResult(entry.value));if(!key||!item)return collected.find(result=>result.status!=='established')??this.nativeFailure('unresolved','Map entry lacks its complete native observation');entries.push({key,value:item});}output={...value,entries};}
  return {...result,value:output,obligations:collected.flatMap(result=>result.obligations),usedInterfaces:collected.flatMap(result=>result.usedInterfaces)};
 }
 private sourceVariant(node:SyntaxNode,descriptor:TypeTerm,constructor:string,values:Map<string,Form>,active:Set<string>):NativeEvaluation {
  const payload=(node.children??[]).slice(1).map(argument=>{
   const bindings=new Map(values),ancestors=new Set(active),form=this.delayedNativeArgument(argument,bindings,ancestors),read:NativeElement=form.nativeThunk??this.executionThunk(()=>this.nativeValue(argument,bindings,ancestors));read.argument=form.argument;this.nativeElementForms.set(read,form);return read;
  });
  return this.retainVariant(node,descriptor,constructor,payload,values);
 }
 private retainVariant(node:SyntaxNode,descriptor:TypeTerm,constructor:string,payload:NativeElement[],values:Map<string,Form>,discriminator?:unknown):NativeEvaluation {
  const type=termKey(descriptor),source=this.source(node),revision=this.parsed.find(p=>p.source===source)!.sourceSha256;
  const captures=[...values].filter(([,v])=>v.native||v.term||v.argument||v.type).sort(([a],[b])=>a.localeCompare(b)).map(([origin,v])=>[origin,v.native??v.term??(v.argument?demandTerm(v.argument.node,v.argument.bindings,this.graph):v.type&&termKey(v.type))]);
  const identity=createHash('sha256').update(JSON.stringify([revision,node.span,type,constructor,captures,this.executionRuntime?.identity,this.capturedObservationIdentity(),...(discriminator===undefined?[]:[discriminator])],(_,v)=>typeof v==='bigint'?{integer:String(v)}:v)).digest('hex'),origin=`source-variant:${identity}`,scope=`source:${revision}`;
  this.sourceVariants.set(origin,{type,scope,constructor,payload,descriptor});return this.nativeResult({tag:'opaque',type,origin,scope});
 }
 private nativeListParts(value:NativeValue,type:TypeTerm):NativeListParts|NativeEvaluation {
  if(type.tag!=='apply'||type.head.tag!=='atom'||type.head.origin!==standardOrigin('Collections','List')||nativeValueType(value)!==termKey(type))return this.nativeFailure('refuted','List observation differs from its exact admitted carrier');
  const elementType=termKey(type.arguments[0]),complete=(value:NativeValue):NativeElement=>Object.assign(()=>this.nativeResult(value),{value});
  if(value.tag==='list')return value.items.length?{elementType,tag:'item',head:complete(value.items[0]),tail:complete({...value,items:value.items.slice(1)})}:{elementType,tag:'empty'};
  const variant=value.tag==='opaque'?this.sourceVariants.get(value.origin):undefined;
  if(!variant||value.tag!=='opaque'||variant.type!==value.type||variant.scope!==value.scope)return this.nativeFailure('unresolved','List lacks an admitted constructor observation');
  const origin=standardOrigin('Collections','List');
  if(variant.constructor===`${origin}::Empty`&&variant.payload.length===0)return {elementType,tag:'empty'};
  if(variant.constructor===`${origin}::Item`&&variant.payload.length===2)return {elementType,tag:'item',head:variant.payload[0],tail:variant.payload[1]};
  return this.nativeFailure('refuted','List observation has a different constructor or payload arity');
 }
 private nativeMappedList(node:SyntaxNode,transform:NativeElement,input:NativeValue,inputType:TypeTerm,resultType:TypeTerm,values:Map<string,Form>,active:Set<string>):NativeEvaluation {
  const parts=this.nativeListParts(input,inputType);if('status' in parts)return parts;
  if(resultType.tag!=='apply'||resultType.head.tag!=='atom'||resultType.head.origin!==standardOrigin('Collections','List'))return this.nativeFailure('unresolved','Mapped result has no exact List descriptor');
  if(parts.tag==='empty')return this.nativeResult({tag:'list',elementType:termKey(resultType.arguments[0]),items:[]});
  const head:NativeElement=this.executionThunk(()=>{
   const callback=transform();if(!callback||callback.status!=='established')return callback;
   if(callback.value?.tag!=='callable')return this.nativeFailure('unresolved','Mapped callable has no admitted invocation');
   const mapped=this.nativeObservedCallback(callback.value,[parts.head],node,values,active);return mapped?{...mapped,obligations:[...callback.obligations,...mapped.obligations],usedInterfaces:[...callback.usedInterfaces,...mapped.usedInterfaces]}:mapped;
  });
  if(parts.head.argument&&transform.argument)head.argument={node,bindings:this.sourceBindings(values),application:{callable:transform.argument,arguments:[parts.head.argument]}};
  const tail:NativeElement=this.executionThunk(()=>{const rest=parts.tail();if(!rest||rest.status!=='established'||!rest.value)return rest;const mapped=this.nativeMappedList(node,transform,rest.value,inputType,resultType,values,active);return {...mapped,obligations:[...rest.obligations,...mapped.obligations],usedInterfaces:[...rest.usedInterfaces,...mapped.usedInterfaces]};});
  return this.retainVariant(node,resultType,`${standardOrigin('Collections','List')}::Item`,[head,tail],values,input);
 }
 private nativeNominalSequence(value:NativeValue,type:string,elementType:string,constructors:{empty:string;item:string}):NativeSequence|NativeEvaluation|undefined {
  if(value.tag!=='opaque'||value.type!==type)return;
  const items:NativeElement[]=[],seen=new Set<string>();let cursor:NativeValue=value,remaining=this.options.native?.maxSteps??100000;
  for(;;){
   if(--remaining<0)return this.nativeFailure('unresolved','Nominal list observation exhausted its finite resource budget');
   if(cursor.tag!=='opaque'||cursor.type!==type)return this.nativeFailure('refuted','Nominal list tail changes the exact inductive carrier');
   const variant=this.sourceVariants.get(cursor.origin);if(!variant||variant.type!==cursor.type||variant.scope!==cursor.scope)return this.nativeFailure('unresolved','Nominal list lacks the admitted source constructor observation');
   if(seen.has(cursor.origin))return this.nativeFailure('unresolved','No complete finite spine is established for the cyclic nominal list');seen.add(cursor.origin);
   if(variant.constructor===constructors.empty)return variant.payload.length?this.nativeFailure('refuted','Empty inductive constructor has unexpected payload'):{elementType,items};
   if(variant.constructor!==constructors.item||variant.payload.length!==2)return this.nativeFailure('refuted','Nominal list constructor differs from its exact admitted list carrier');
   items.push(variant.payload[0]);const tail=variant.payload[1]();if(!tail||tail.status!=='established'||!tail.value)return tail??this.nativeFailure('unresolved','Nominal inductive tail observation is unavailable');cursor=tail.value;
  }
 }
 private dimensionalConsumer(node:SyntaxNode):DimensionalEnvironment {const runtime=this.executionRuntime?.dimensions;
  return {...this.options.dimensions,...runtime,values:this.dimensionalValues,native:this.nativeConsumer(node)};
 }
 private sourceNative(value:NativeValue,node:SyntaxNode,transfer=false,external=false,active=new Set<NativeValue>()):NativeEvaluation {
  // Admission traverses native container metadata without observing lazy source
  // fields or invoking callbacks. A later projection cannot grant a child whose
  // original external consumer authority was never established.
  const children=containedNativeValues(value);
  if(children.length){
   if(active.has(value))return this.nativeFailure('unresolved','Cyclic native container admission requires its admitted interpretation');
   const next=new Set(active).add(value),results:NativeEvaluation[]=[];
   for(const child of children){const admitted=this.sourceNative(child,node,transfer,external,next);if(admitted.status!=='established')return admitted;results.push(admitted);}
   return {status:'established',value,obligations:results.flatMap(result=>result.obligations),usedInterfaces:results.flatMap(result=>result.usedInterfaces)};
  }
  if(value.tag==='callable'&&external){
   const callback=this.options.native?.callbacks?.[value.reference.origin],scope=this.graph.nodeScopes.get(node)?.id??this.source(node);
   if(!callback||!same(callback.reference,value.reference)||!callback.consumerScopes.includes(scope)||!same(callback.parameterTypes,value.parameterTypes)||callback.resultType!==value.resultType)return {...this.nativeFailure('refuted','External callable lacks its exact independently admitted signature and source scope'),category:'invalidity'};
   this.nativeCallbacks.set(value.reference.origin,{...callback,reference:{...callback.reference},parameterTypes:[...callback.parameterTypes],consumerScopes:[...callback.consumerScopes]});
  }else if(value.tag==='callable'){
   const callback=this.nativeCallbacks.get(value.reference.origin),scope=this.graph.nodeScopes.get(node)?.id??this.source(node);
   if(callback&&same(callback.reference,value.reference))this.nativeCallbacks.set(value.reference.origin,{...callback,consumerScopes:[...new Set([...callback.consumerScopes,scope])]});
  }
  if(value.tag!=='opaque'||!this.dimensionalValues[value.origin])return this.nativeResult(value);
  // Each external read checks its original authority. A successful read elsewhere
  // cannot grant a sibling source permission to access the same handle.
  if(external){
   const checked=resolveDimensionalObject(value,{...this.dimensionalConsumer(node),values:this.options.dimensions?.values??{}});
   return checked.status==='established'?this.nativeResult(value):dimensionalResultToNative({...checked,value:undefined});
  }
  const binding=this.dimensionalValues[value.origin],scope=this.graph.nodeScopes.get(node)?.id??this.source(node);
  if(transfer||this.sourceDimensionalObjects.has(binding.value)||this.dimensionalScopes.some(s=>binding.consumerScopes.includes(s))){
   this.dimensionalValues[value.origin]={...binding,consumerScopes:[...new Set([...binding.consumerScopes,scope])]};
  }
  const checked=resolveDimensionalObject(value,this.dimensionalConsumer(node));
  if(checked.status!=='established')return dimensionalResultToNative({...checked,value:undefined});
  return this.nativeResult(value);
 }
 private transferNative(result:NativeEvaluation|undefined,node:SyntaxNode):NativeEvaluation|undefined {
  if(result?.status!=='established'||!result.value)return result;
  const transferred=this.sourceNative(result.value,node,true);
  return {...transferred,obligations:[...result.obligations,...transferred.obligations],usedInterfaces:[...result.usedInterfaces,...transferred.usedInterfaces]};
 }
 private dimensionalCall(node:SyntaxNode,origin:string,args:NativeValue[]):NativeEvaluation|undefined {
  const context=this.dimensionalConsumer(node),before=new Map(Object.entries(this.dimensionalValues).map(([key,binding])=>[key,binding.value]));
  this.dimensionalScopes.push(context.native.scope);
  try{
   const result=evaluateDimensionalInterface(origin,args,context);
   for(const [key,binding] of Object.entries(this.dimensionalValues))if(before.get(key)!==binding.value)this.sourceDimensionalObjects.add(binding.value);
   return result;
  }finally{this.dimensionalScopes.pop();}
 }
 private dimensionalObservation(value:NativeValue,node:SyntaxNode,observation:string):NativeEvaluation {
  const context=this.dimensionalConsumer(node);this.dimensionalScopes.push(context.native.scope);
  try{return observeDimensionalValue(value,observation,context);}finally{this.dimensionalScopes.pop();}
 }
 private dimensionalIndex(node:SyntaxNode,value:NativeValue,components:NativeValue[]):NativeEvaluation {
  const context=this.dimensionalConsumer(node);this.dimensionalScopes.push(context.native.scope);
  try{return evaluateDimensionalIndex(value,components,context);}finally{this.dimensionalScopes.pop();}
 }
 private nativeTarget(node:SyntaxNode,values:Map<string,Form>){
  const resolved=resolveDemandValue(node,this.sourceBindings(values),this.graph),target=clean(resolved?.node??node),reference=target.kind==='generic'?target.children?.[0]:target;
  return reference?.kind==='reference'?this.resolve(reference):undefined;
 }
 private nativeTerm(value:NativeValue):Term {
  const declarationTerm=(value:NativeValue,term:Term):Term=>{
   const retained=value.tag==='callable'?this.nativeCallableDescriptions.get(value.reference.origin):value.tag==='opaque'?this.nativeCallableDescriptions.get(value.origin):undefined;
   // Private execution handles do not create new mathematical declarations.
   if(retained?.declaration&&this.describeCheckedCallable(value))return {tag:'constant',origin:retained.declaration.origin,type:termKey(retained.type),scope:retained.declaration.scope};
   const variant=value.tag==='opaque'?this.sourceVariants.get(value.origin):undefined;
   if(variant&&value.tag==='opaque'&&variant.type===value.type&&variant.scope===value.scope){
    // Symbolic constructor identity comes from the retained source, never from
    // forcing a deferred payload merely to name the enclosing value.
    const args=variant.payload.map(read=>{const form=this.nativeElementForms.get(read);return form?.term??(form?.nativeArgument?this.term(form.nativeArgument.node,form.nativeArgument.values,form.nativeArgument.active??new Set(),false):read.value?this.nativeTerm(read.value):undefined);});
    const constructor=this.graph.symbols.get(variant.constructor),module=constructor&&this.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===constructor.owner));
    if(constructor&&args.every((arg):arg is Term=>!!arg))return {tag:'application',origin:constructor.origin,revision:module?.revision??this.parsed.find(source=>source.source===constructor.source)?.sourceSha256??this.staticResult.profile,args,type:variant.type,scope:module?.origin??constructor.scope.id};
   }
   if(term.tag!=='application')return term;
   const children:NativeValue[]|undefined=value.tag==='option'?(value.value===null?[]:[value.value]):value.tag==='result'?[value.value]:value.tag==='list'?[...value.items]:value.tag==='finite-set'?[{tag:'equality',reference:value.equality},...value.items]:value.tag==='finite-map'?[{tag:'equality',reference:value.equality},...value.entries.flatMap(entry=>[entry.key,entry.value])]:undefined;
   return children?{...term,args:term.args.map((argument,index)=>declarationTerm(children[index],argument))}:term;
  };
  return declarationTerm(value,nativeValueTerm(value));
 }
 private nativeForm(value:NativeValue,type?:TypeTerm):Form {return {native:value,term:this.nativeTerm(value),type,...(value.tag==='boolean'?{formula:value.value?truth:falsity}:{})};}
 private nativeConstructor(value:NativeValue):{origin:string;payload:NativeValue[]}|undefined {
  if(value.tag==='result')return {origin:`${standardOrigin('Core','Result')}::${value.variant}`,payload:[value.value]};
  if(value.tag==='option')return {origin:`${standardOrigin('Core','Option')}::${value.value===null?'None':'Some'}`,payload:value.value===null?[]:[value.value]};
  if(value.tag==='ordering')return {origin:`${standardOrigin('Core','Ordering')}::${value.value}`,payload:[]};
  if(value.tag==='list')return {origin:`${standardOrigin('Collections','List')}::${value.items.length?'Item':'Empty'}`,payload:value.items.length?[value.items[0],{...value,items:value.items.slice(1)}]:[]};
 }
 private nativeConstructorValue(origin:string,name:string,owner:string,type:TypeTerm,args:readonly NativeValue[]):NativeEvaluation|undefined {
  if(owner===standardOrigin('Core','Option')&&type.tag==='apply')return this.nativeResult({tag:'option',elementType:termKey(type.arguments[0]),value:name==='None'?null:args[0]});
  if(owner===standardOrigin('Core','Result')&&type.tag==='apply')return this.nativeResult({tag:'result',valueType:termKey(type.arguments[0]),errorType:termKey(type.arguments[1]),variant:name==='Ok'?'Ok':'Error',value:args[0]});
  if(owner===standardOrigin('Core','Ordering')&&['Less','Equal','Greater'].includes(name))return this.nativeResult({tag:'ordering',value:name as 'Less'|'Equal'|'Greater'});
  if(owner===standardOrigin('Collections','List')&&type.tag==='apply'){
   if(name==='Empty')return this.nativeResult({tag:'list',elementType:termKey(type.arguments[0]),items:[]});
   if(name==='Item'&&args[1]?.tag==='list')return this.nativeResult({...args[1],items:[args[0],...args[1].items]});
   return this.nativeFailure('refuted',`Constructor ${origin} lacks its exact native list payload`);
  }
 }
 /** Read only the named, checked projection. The host receives no lazy source
  * reader and consequently cannot widen a route after admission. */
 private providerArgumentObservation(argument:SyntaxNode,observation:string,values:Map<string,Form>,active:Set<string>):{result:NativeEvaluation;data?:ProviderObservationData} {
  const type=this.descriptor(argument,values);
  if(observation==='descriptor'&&type)return {result:{status:'established',obligations:[],usedInterfaces:[]},data:{kind:'descriptor',type:termKey(type)}};
  const symbol=argument.kind==='parameter'?this.graph.declarations.get(argument):undefined,bound=symbol&&values.get(symbol.origin);
  const read=bound?.native?this.nativeResult(bound.native):bound?.nativeThunk?bound.nativeThunk():this.nativeValue(argument,values,active);
  if(!read||read.status!=='established'||!read.value)return {result:read??this.nativeFailure('unresolved','The selected provider argument observation is unavailable')};
  const representationVisible=(value:NativeValue):boolean=>{
   const scope=this.graph.nodeScopes.get(argument),type=nativeValueType(value),owner=[...this.graph.symbols.values()].find(symbol=>(symbol.category==='record'||symbol.category==='variant'||symbol.external?.representation==='record'||symbol.external?.representation==='variant')&&(type===`@${symbol.origin}`||type.startsWith(`@${symbol.origin}<`)));
   return !!scope&&!!owner&&this.graph.representationVisible(scope,owner.origin);
  };
  const project=(value:NativeValue,requested:string):{result:NativeEvaluation;data?:ProviderObservationData}=>{
   if(requested.startsWith('field:')){
    if(!representationVisible(value))return {result:{...this.nativeFailure('refuted','Provider field observation requires an accessible source representation'),category:'invalidity'}};
    const [,name,...rest]=requested.split(':'),record=value.tag==='opaque'&&this.sourceRecords.get(value.origin),field=record&&record.type===value.type&&record.scope===value.scope?record.fields.get(name):undefined,observed=field?.();
    if(!observed||observed.status!=='established'||!observed.value)return {result:observed??this.nativeFailure('unresolved','The selected provider field has no accessible checked source observation')};
    const transferred=this.transferNative(observed,argument)!;if(transferred.status!=='established'||!transferred.value)return {result:transferred};
    const next=project(transferred.value,rest.join(':')||'complete');return {...next,result:{...next.result,obligations:[...transferred.obligations,...next.result.obligations],usedInterfaces:[...transferred.usedInterfaces,...next.result.usedInterfaces]}};
   }
   if(requested==='descriptor')return {result:{status:'established',obligations:[],usedInterfaces:[]},data:{kind:'descriptor',type:nativeValueType(value)}};
   const variant=value.tag==='opaque'&&this.sourceVariants.get(value.origin),constructor=variant&&variant.type===value.type&&variant.scope===value.scope?variant.constructor:this.nativeConstructor(value)?.origin;
   if((requested==='constructor-tag'||requested.startsWith('payload:'))&&variant&&!representationVisible(value))return {result:{...this.nativeFailure('refuted','Provider variant observation requires an accessible source representation'),category:'invalidity'}};
   if(requested==='constructor-tag')return constructor?{result:{status:'established',obligations:[],usedInterfaces:[]},data:{kind:'constructor',origin:constructor}}:{result:this.nativeFailure('unresolved','The argument has no admitted constructor-tag observation')};
   if(requested.startsWith('payload:')){
    let projection:{constructor?:string;index?:number;observation?:string};try{projection=JSON.parse(requested.slice(8));}catch{return {result:this.nativeFailure('refuted','Provider payload projection is malformed')};}
    const index=projection.index,read=variant&&variant.type===value.type&&variant.scope===value.scope?variant.payload[index??-1]?.():this.nativeConstructor(value)?.payload[index??-1];
    if(projection.constructor!==constructor||!Number.isSafeInteger(index)||index!<0||!read)return {result:this.nativeFailure('unresolved','Provider payload projection has no exact constructor and index')};
    const observed='tag' in read?this.nativeResult(read):read;if(observed.status!=='established'||!observed.value)return {result:observed};const transferred=this.transferNative(observed,argument)!;if(transferred.status!=='established'||!transferred.value)return {result:transferred};const next=project(transferred.value,projection.observation??'complete');return {...next,result:{...next.result,obligations:[...transferred.obligations,...next.result.obligations],usedInterfaces:[...transferred.usedInterfaces,...next.result.usedInterfaces]}};
   }
   if(!['complete','value','Boolean','proposition','callable','identity'].includes(requested)||['Boolean','proposition'].includes(requested)&&value.tag!=='boolean'||requested==='callable'&&value.tag!=='callable'||requested==='identity'&&!['opaque','callable','equality'].includes(value.tag))return {result:this.nativeFailure('unresolved',`No executable provider argument observation for ${requested}`)};
   const result=this.sourceValueObservation(value,argument,requested);return {result,...(result.status==='established'?{data:{kind:'value' as const,value}}:{})};
  };
  const projected=project(read.value,observation);return {...projected,result:{...projected.result,obligations:[...read.obligations,...projected.result.obligations],usedInterfaces:[...read.usedInterfaces,...projected.result.usedInterfaces]}};
 }
 private nativeProviderObservation(node:SyntaxNode,definition:SyntaxNode,origin:string,args:SyntaxNode[],values:Map<string,Form>,active:Set<string>,resultType?:TypeTerm):NativeEvaluation|undefined {
  if(!this.executionActive||definition.kind!=='external'||definition.category!=='fn'||!this.executionRuntime?.invoke)return;
  const providers=(this.options.providers??[]).filter(provider=>provider.origin===origin);if(!providers.length)return;
  if(this.providerRouteProbe)return this.nativeFailure('unresolved','A provider observation requires its independently admitted runtime continuation');
  if(providers.length!==1)return this.nativeFailure('refuted','More than one provider demand interface supplies this exact declaration');
  const demand=providers[0],formed=validateProviderObservationDemand(demand,args.length),symbol=this.graph.declarations.get(definition),declared=this.staticResult.declarations.find(declaration=>declaration.origin===origin)?.type;
  if(formed||!symbol||!declared||demand.providerEntry!==definition.value||demand.scope!==symbol.scope.id)return {...this.nativeFailure('refuted',formed??'Provider observation does not match its exact checked declaration'),category:'invalidity'};
  const argumentTypes=args.map(argument=>this.descriptor(argument,values));if(argumentTypes.some(type=>!type)||!resultType)return this.nativeFailure('unresolved','Provider observation has no exact instantiated source descriptors');
  const equationSearch=demand.equations&&Object.hasOwn(demand.equations,'complete')?searchProviderEquationWitnesses(demand,'complete',this.options.maxInstances??4096):undefined;
  const bound=new Map(values);for(const [i,parameter] of (definition.parameters??[]).entries()){const parameterSymbol=this.graph.declarations.get(parameter);if(parameterSymbol&&args[i]!==parameter)bound.set(parameterSymbol.origin,{type:argumentTypes[i],nativeArgument:{node:args[i],values,active:new Set(active)},nativeThunk:this.executionThunk(()=>this.nativeValue(args[i],values,active)),argument:{node:args[i],bindings:this.sourceBindings(values)}});}
  const required=this.nativeRequirements(definition,bound,active);if(required)return required;
  const candidates=equationSearch?equationSearch.plans.map(plan=>plan.route):demand.routes;
  const routes=candidates.map((route,index)=>({route,index})).filter(({route})=>route.resultObservation==='complete').sort((a,b)=>(a.route.requires.length+(a.route.guardRequests?.length??0))-(b.route.requires.length+(b.route.guardRequests?.length??0))),failures=new Map<number,NativeEvaluation>();
  type RouteResult={call?:ProviderObservationCall;results:NativeEvaluation[];failure?:NativeEvaluation};
  const runRoute=(index:number):RouteResult=>{
   const route=candidates[index],observations:ProviderObservationCall['observations'][number][]=[],results:NativeEvaluation[]=[],substitutions=new Map<string,Term>();
   const request=(item:{argument:number;observation:string}):NativeEvaluation|undefined=>{
    if(observations.some(observation=>observation.argument===item.argument&&observation.observation===item.observation))return;
    const read=this.providerArgumentObservation(args[item.argument],item.observation,values,active);if(read.result.status!=='established'||!read.data)return read.result;observations.push({...item,data:read.data});results.push(read.result);
    const parameter=demand.parameters?.[item.argument];if(parameter&&read.data.kind==='value'&&['complete','value','Boolean','proposition','callable','identity'].includes(item.observation))substitutions.set(parameter,this.nativeTerm(read.data.value));
   };
   const condition=(value:string|Formula):NativeEvaluation|undefined=>{
    let formula:Formula;if(typeof value==='string')formula={tag:'atom',origin:`${origin}@${route.scope??demand.scope}:${value}(${args.map(argument=>demandTerm(argument,this.sourceBindings(values),this.graph)).join(',')})`};
    else{if([...freeVariables(value)].some(variable=>demand.parameters?.includes(variable)&&!substitutions.has(variable)))return this.nativeFailure('unresolved','Provider condition requires an argument observation absent from this route');try{formula=substituteFormula(value,substitutions);}catch(error){return this.nativeFailure('refuted',String(error));}}
    const decision=this.decide(formula,this.executionFacts);return decision.status==='established'?undefined:this.nativeFailure(decision.status==='refuted'?'refuted':'unresolved',`Provider route condition is ${decision.status}: ${formulaKey(formula)}`);
   };
   for(const requested of route.guardRequests??[]){const failure=request(requested);if(failure)return {results,failure};}
   for(const guard of equationSearch?.plans[index].constructors??[]){const observed=observations.find(item=>item.argument===guard.argument&&item.observation==='constructor-tag');if(observed?.data.kind!=='constructor')return {results,failure:this.nativeFailure('unresolved','Symbolic constructor guard has no exact tag observation')};const present=guard.origins.includes(observed.data.origin),matches=guard.complement?!present:present;if(matches!==guard.when)return {results,failure:this.nativeFailure('refuted','The selected symbolic constructor guard is inactive')};}
   for(const needed of [...route.formation??[],...(route.guard===undefined?[]:[route.guard])]){const failure=condition(needed);if(failure)return {results,failure};}
   // Closed false premises cannot justify forcing another argument of the route.
   for(const needed of route.preconditions??[]){if(typeof needed!=='string'&&!freeVariables(needed).size){const failure=condition(needed);if(failure)return {results,failure};}}
   for(const requested of route.requires){const failure=request(requested);if(failure)return {results,failure};}
   for(const needed of route.preconditions??[]){const failure=condition(needed);if(failure)return {results,failure};}
   return {results,call:{demand,route:index,...(equationSearch?{equationWitness:equationSearch.plans[index].witness}:{}),resultObservation:'complete',argumentTypes:argumentTypes.map(type=>termKey(type!)),resultType:termKey(resultType),observations}};
  };
  const dispatch=(route:RouteResult):NativeEvaluation=>{
   const result=this.executionRuntime!.invoke!(origin,[],{node,scope:this.graph.nodeScopes.get(node)?.id??this.source(node),type:resultType,category:'fn',effects:[],consumer:this.nativeConsumer(node),providerObservation:route.call!,declaration:{origin,sourceDigest:this.parsed.find(source=>source.source===symbol.source)?.sourceSha256??'',providerEntry:definition.value??'',type:declared}})??this.nativeFailure('unresolved','No exact observation-aware provider implementation is admitted');
   return {...result,obligations:[...route.results.flatMap(result=>result.obligations),...result.obligations],usedInterfaces:[...route.results.flatMap(result=>result.usedInterfaces),...result.usedInterfaces]};
  };
  const remember=(index:number,failure:NativeEvaluation)=>{failures.set(index,failure);if(failure.status==='engine-failure')this.executionRuntime?.recordMechanismFailure?.({origin,source:this.source(node),sourceDigest:this.parsed.find(source=>source.source===this.source(node))?.sourceSha256??'',span:{...node.span},scope:this.graph.nodeScopes.get(node)?.id??this.source(node),arguments:args.map(argument=>demandTerm(argument,this.sourceBindings(values),this.graph)),observation:'complete',route:index,...(equationSearch?{equationWitness:equationSearch.plans[index].witness}:{}),failure});};
  const pending:number[]=[];
  for(const {index} of routes){let observed:RouteResult;this.providerRouteProbe++;try{observed=runRoute(index);}finally{this.providerRouteProbe--;}if(observed.call){const dispatched=dispatch(observed);if(dispatched.status!=='engine-failure'&&(dispatched.status!=='unresolved'||dispatched.completion==='partial-bottom'||this.executionRuntime?.continuationPending?.()))return dispatched;remember(index,dispatched);}if(observed.failure){remember(index,observed.failure);if(observed.failure.status==='unresolved'&&observed.failure.completion!=='partial-bottom')pending.push(index);}}
  // Probe pure source information first, so an alternative route never schedules
  // an unrelated provider or runtime decision merely to discover its failure.
  // A failed pure mechanism does not exclude independent sufficient routes.
  // The runtime retains the original provider result at the same occurrence;
  // continuing this search neither retries it nor grants its missing premises.
  for(const index of pending){const observed=runRoute(index);if(observed.call){const dispatched=dispatch(observed);if(dispatched.status!=='engine-failure'&&(dispatched.status!=='unresolved'||dispatched.completion==='partial-bottom'||this.executionRuntime?.continuationPending?.()))return dispatched;remember(index,dispatched);}if(observed.failure){remember(index,observed.failure);if(observed.failure.status==='unresolved'&&this.executionRuntime?.continuationPending?.())return observed.failure;}}
  const remaining=[...failures.values()];return remaining.find(failure=>failure.status==='unresolved'&&failure.completion!=='partial-bottom')??(equationSearch&&!equationSearch.complete?this.nativeFailure('unresolved',equationSearch.gaps.join('; ')):undefined)??remaining.find(failure=>failure.status==='engine-failure')??remaining.find(failure=>failure.completion==='partial-bottom')??remaining[0]??this.nativeFailure('unresolved','The admitted complete-observation route family is empty');
 }
 private nativeRequirements(definition:SyntaxNode,values:Map<string,Form>,active:Set<string>,site:SyntaxNode=definition):NativeEvaluation|undefined {
  const signatureFacts=this.instantiatedSignatureFacts(definition,values),signature=this.decide(all(signatureFacts));
  const origin=this.graph.declarations.get(definition)?.origin??`local:${this.source(definition)}:${definition.span.start}`;
  const admittedHere=this.activeClauseFormations.some(({evidence,clause,values:outer})=>evidence.proof.status==='established'&&clause.admissions.some(admission=>admission.source===this.source(site)&&admission.start===site.span.start&&admission.end===site.span.end&&admission.origin===origin&&same(this.instantiatedFormulas(admission.signatureFacts,outer).map(formulaKey).sort(),signatureFacts.map(formulaKey).sort())));
  if(signature.status==='refuted'||signature.status==='contradictory'||signature.status!=='established'&&!admittedHere)return this.nativeFailure(signature.status==='refuted'?'refuted':'unresolved',`Source signature admission premises are not established: ${signature.reason??signature.status}`);
  for(const clause of [...(definition.children?.find(c=>c.kind==='applicability-clause')?.children??[]),...(definition.contract?.children??[])]){
   if(this.executionActive&&this.executionFacts.length){
    const symbolic=this.symbolicRuntimeForm(clause,values,active);
    if(symbolic.nativeFailure?.status==='refuted'||symbolic.nativeFailure?.status==='engine-failure')return symbolic.nativeFailure;
    if(!symbolic.nativeFailure&&symbolic.formula&&this.decide(symbolic.formula,this.executionFacts).status==='established')continue;
   }
   const symbolic=this.executionActive?this.proofForm(clause,values).formula:undefined,local=symbolic&&this.localProofGround(symbolic,this.localProofWitnesses(site,values),this.executionFacts);
   // A decidable proposition alone does not discharge its source formation uses.
   if(local?.length){for(const witness of local)this.retainLocalProof(witness,symbolic);continue;}
   const evidence=this.clauseFormationAuthority.get(origin),certified=evidence?.proof.status==='established'?evidence.target.clauses.find(c=>c.source.id===this.source(clause)&&c.source.start===clause.span.start&&c.source.end===clause.span.end):undefined;
   let result:NativeEvaluation|undefined;
   if(certified&&evidence)this.activeClauseFormations.push({evidence,clause:certified,values});
   try{result=this.nativeValue(clause,values,active);}finally{if(certified&&evidence)this.activeClauseFormations.pop();}
   if(result&&result.status!=='established')return result;
   const formed=result?.value?.tag==='boolean'?{formula:result.value.value?truth:falsity}:this.form(clause,values,active);
   if(!formed.formula)return this.nativeFailure('unresolved','A native source call has an unformed caller condition');
   const decision=this.decide(formed.formula);
   if(decision.status!=='established'){
    const applicable=definition.children?.find(c=>c.kind==='applicability-clause')?.children?.includes(clause);
    const reason=(applicable?'Operator applicability: ':'Invocation requirement: ')+(decision.reason??'The exact native source condition is not established');
    const refuted=decision.status==='refuted',failure=this.nativeFailure(refuted?'refuted':'unresolved',reason);
    const source=this.source(clause),span=clause.span;
    const d=diagnostic(source,span,refuted?'E_MATH_REFUTED':'E_MATH_UNRESOLVED',applicable?'applicability':'contract',refuted?'established-invalidity':'unresolved',reason);
    d.obligations=[{classification:'runtime-checkable',role:applicable?'applicability':'invocation-condition',origin,source,span,proposition:formed.formula,protectedUse:{source:this.source(site),span:site.span}}];
    d.evidence=[{origin,decision,...(result?.value?.tag==='boolean'?{observed:result.value.value}:{})}];
    return Object.assign(failure,{[conditionFailure]:d});
   }
  }
 }
 private nativeInvokeDefinition(definition:SyntaxNode,lexical:Map<string,Form>,args:Form[],active:Set<string>,site:SyntaxNode=definition):NativeEvaluation|undefined {
  const origin=this.graph.declarations.get(definition)?.origin??`${this.source(definition)}:${definition.span.start}`;
  if(active.has(`${origin}:contract`)||active.has(origin)&&!this.recursiveGroup(origin))return this.nativeFailure('unresolved','Recursive source native evaluation requires its admitted interpretation');
  if(!definition.body||!['fn','predicate','lambda','operator-declaration',...(this.executionActive?['operation']:[])].includes(definition.kind)||(definition.parameters?.length??0)!==args.length)return;
  const bound=new Map(lexical);for(const [i,p] of (definition.parameters??[]).entries()){const s=this.graph.declarations.get(p);if(!s)return;bound.set(s.origin,args[i]);}
  const failed=this.nativeRequirements(definition,bound,new Set(active).add(`${origin}:contract`),site);if(failed)return failed;
  const recursive=this.nativeRecursive(definition,bound,active,site);if(recursive)return recursive;
  const priorEffects=this.executionEffects,descriptor=this.descriptor(definition,bound);
  if(this.executionActive)this.executionEffects=definition.kind==='operation'&&descriptor?.tag==='callable'?descriptor.effects:[];
  const previousCapture=this.executionCaptureObservations,materialize=this.executionActive&&definition.kind==='operation'&&this.materializingCaptureOperation>0;
  if(materialize){this.executionCaptureObservations=new Map();this.operationCaptureFrames.add(this.executionCaptureObservations);}
  try{
   const prepared=materialize?this.prepareCapturedOperations(definition.body,bound,new Set(active).add(origin)):undefined;if(prepared&&prepared.status!=='established')return prepared;
   const result=this.nativeValue(definition.body,bound,new Set(active).add(origin));
   if(result?.status==='established'&&materialize&&this.executionCaptureObservations)this.completedCaptureFrames.add(this.executionCaptureObservations);
   return result&&prepared?{...result,obligations:[...prepared.obligations,...result.obligations],usedInterfaces:[...prepared.usedInterfaces,...result.usedInterfaces]}:result;
  }finally{this.executionEffects=priorEffects;this.executionCaptureObservations=previousCapture;}
 }
 private nativeCallable(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):NativeEvaluation|undefined {
  const resolved=resolveDemandValue(node,this.sourceBindings(values),this.graph,new Set(),active),definition=resolved?.node;
  if(!definition?.body||!['fn','predicate','lambda','operator-declaration','operation'].includes(definition.kind))return this.nativeInterfaceCallable(node,values,active);
  const type=this.descriptor(node,values)??this.descriptor(definition,values);
  if(type?.tag!=='callable'||type.category!=='operation'&&type.effects.length||type.generics.length)return;
  const lexical=new Map([...values,...this.boundValues(resolved!.bindings,new Set(),this.executionActive?values:undefined,active)]),declared=this.graph.declarations.get(definition),origin=declared?.origin??`${this.source(definition)}:${definition.span.start}`;
  const captureResults:NativeEvaluation[]=[];
  if(this.executionActive&&type.category!=='operation'){
   const origins=this.staticResult.obligations.filter(obligation=>obligation.role==='capture-validity'&&obligation.source===this.source(definition)&&obligation.span.start===definition.span.start).flatMap(obligation=>(obligation.target as {origins?:string[]}).origins??[]);
   for(const capture of origins){const retained=lexical.get(capture);if(!retained?.captureOperations)continue;const result=retained.capturePreparation?.()??this.nativeFailure('unresolved','Pure capture lacks the original operation completion boundary');captureResults.push(result);if(result.status!=='established')return {...result,obligations:captureResults.flatMap(item=>item.obligations),usedInterfaces:captureResults.flatMap(item=>item.usedInterfaces)};}
  }
  const captured=[...lexical].filter(([,x])=>x.native||x.term||x.argument||x.type).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([key,x])=>[key,x.captureIdentity!==undefined?{operationCapture:x.captureIdentity}:x.native??x.term??(x.argument?demandTerm(x.argument.node,x.argument.bindings,this.graph):x.type&&termKey(x.type))]);
  const fingerprint=createHash('sha256').update(JSON.stringify([captured,termKey(type),this.executionRuntime?.identity],(_,v)=>typeof v==='bigint'?{integer:String(v)}:v)).digest('hex');
  const reference:NativeReference={origin:`${origin}/native-instance:${fingerprint}`,revision:this.parsed.find(p=>p.source===this.source(definition))?.sourceSha256??this.staticResult.profile,scope:declared?.scope.id??this.graph.nodeScopes.get(definition)?.id??this.source(definition)};
  const parameterTypes=type.parameters.map(termKey),resultType=termKey(type.result),lexicalScope=this.graph.nodeScopes.get(node),consumerScope=(node.kind==='lambda'?lexicalScope?.parent?.id:undefined)??lexicalScope?.id??this.source(node);
  this.nativeCallableDescriptions.set(reference.origin,{reference,type});this.nativeCallableSources.set(reference.origin,{definition,values:lexical,type});
  if(type.category==='operation')return this.nativeResult({tag:'opaque',type:termKey(type),origin:reference.origin,scope:reference.scope});
  const bindings=(args:readonly NativeValue[])=>{const out=new Map(lexical);for(const [i,p] of (definition.parameters??[]).entries()){const symbol=this.graph.declarations.get(p);if(symbol)out.set(symbol.origin,this.nativeForm(args[i],type.parameters[i]));}return out;};
  const callback:NativeCallback={reference,consumerScopes:[consumerScope],parameterTypes,resultType,
   requires:args=>this.nativeRequirements(definition,bindings(args),new Set(active).add(`${origin}:contract`))??{status:'established'},
   invoke:args=>this.completeNativeResult(this.nativeRecursive(definition,bindings(args),active,node)??(active.has(origin)?this.nativeFailure('unresolved','Recursive native source evaluation requires its separately admitted interpretation'):this.nativeValue(definition.body!,bindings(args),new Set(active).add(origin))),node)??this.nativeFailure('unresolved','Source callback result is not a complete finite native value')};
  this.nativeCallbacks.set(reference.origin,callback);this.nativeRetainedCallbacks.set(reference.origin,callback);
  return {status:'established',value:{tag:'callable',reference,parameterTypes,resultType},obligations:captureResults.flatMap(result=>result.obligations),usedInterfaces:captureResults.flatMap(result=>result.usedInterfaces)};
 }
 /** Constructors and published functions are ordinary values with the exact
  * checked signature; their wrappers retain origin and invocation authority. */
 private nativeInterfaceCallable(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):NativeEvaluation|undefined {
  const selected=this.nativeTarget(node,values),type=this.descriptor(node,values);
  if(!selected||type?.tag!=='callable'||type.generics.length||!['constructor','fn','predicate','operation','external'].includes(selected.category))return;
  if(selected.node&&selected.node.kind!=='external'&&selected.category!=='constructor')return;
  const module=this.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===selected.origin||selected.owner===binding.origin));
  const revision=selected.node?this.parsed.find(source=>source.source===selected.source)?.sourceSha256:module?.revision;if(!revision)return;
  const fingerprint=createHash('sha256').update(JSON.stringify([selected.origin,revision,termKey(type),this.graph.nodeScopes.get(node)?.id,this.executionRuntime?.identity])).digest('hex');
  const reference:NativeReference={origin:`${selected.origin}/native-interface:${fingerprint}`,revision,scope:selected.scope.id},scope=this.graph.nodeScopes.get(node)?.id??this.source(node),parameterTypes=type.parameters.map(termKey),resultType=termKey(type.result);
  const bindings=(args:readonly NativeValue[])=>{const result=new Map(values);for(const [i,parameter] of (selected.node?.parameters??[]).entries()){const bound=this.graph.declarations.get(parameter);if(bound)result.set(bound.origin,this.nativeForm(args[i],type.parameters[i]));}return result;};
  const invoke=(args:readonly NativeValue[]):NativeEvaluation=>{
   if(type.category==='operation'&&(!this.executionActive||type.effects.some(effect=>!this.executionEffects.includes(effect))))return {...this.nativeFailure('refuted','Operation callable is outside its checked source effect contract'),category:'invalidity'};
   if(selected.category==='constructor'&&selected.owner){
    const standard=this.nativeConstructorValue(selected.origin,selected.name,selected.owner,type.result,args);if(standard)return standard;
    if(selected.owner===standardOrigin('Dimensions','DomainPolicy'))return this.dimensionalCall(node,selected.origin,[...args])??this.nativeFailure('unresolved','Constructor has no admitted dimensional representation');
    return this.constructCheckedValue(type.result,{kind:'variant',constructor:selected.origin,payload:args});
   }
   if(selected.node?.kind==='external'){
    const observed=this.nativeProviderObservation(selected.node,selected.node,selected.origin,selected.node.parameters??[],bindings(args),active,type.result);if(observed)return observed;
   }
   if(this.executionRuntime?.cancelled?.())return this.nativeFailure('unresolved','Execution cancelled before retained callable use');
   const supplied=this.executionActive?this.executionRuntime?.invoke?.(selected.origin,args,{node,scope,type:type.result,category:type.category,effects:type.category==='operation'?this.executionEffects:[],consumer:this.nativeConsumer(node),...(selected.origin===standardOrigin('Dimensions','freshAxis')?{dimensions:this.dimensionalConsumer(node)}:{}),...(selected.node?.kind==='external'?{declaration:{origin:selected.origin,sourceDigest:revision,providerEntry:selected.node.value??'',type}}:{})}):undefined;
   if(supplied)return supplied;
   if(selected.origin===standardOrigin('Dimensions',selected.name))return this.dimensionalCall(node,selected.origin,[...args])??this.nativeFailure('unresolved','Callable has no admitted dimensional implementation');
   return evaluateNativeInterface(selected.origin,args,this.nativeConsumer(node));
  };
  this.nativeCallableDescriptions.set(reference.origin,{reference,type,declaration:{origin:selected.origin,scope:selected.scope.id}});this.nativeInterfaceValues.set(reference.origin,new Map(values));
  if(type.category==='operation'){this.nativeOperationInterfaces.set(reference.origin,invoke);return this.nativeResult({tag:'opaque',type:termKey(type),origin:reference.origin,scope:reference.scope});}
  const callback:NativeCallback={reference,consumerScopes:[scope],parameterTypes,resultType,requires:args=>selected.node?.kind==='external'?this.nativeRequirements(selected.node,bindings(args),active)??{status:'established'}:{status:'established'},invoke};
  this.nativeCallbacks.set(reference.origin,callback);this.nativeRetainedCallbacks.set(reference.origin,callback);
  return this.nativeResult({tag:'callable',reference,parameterTypes,resultType});
 }
 /** A declaration reference has no creator invocation to bypass. Aliases,
  * fields, selections and returned callables still need their creation observed. */
 private directCallableDeclaration(node:SyntaxNode,seen=new Set<string>()):boolean {
  const syntax=clean(node),target=syntax.kind==='generic'&&syntax.children?.[0]?clean(syntax.children[0]):syntax;
  if(target.kind!=='reference'&&target.kind!=='identifier')return false;
  const symbol=this.resolve(target);if(!symbol||seen.has(symbol.origin))return false;
  if(symbol.category==='let'&&symbol.node?.body)return this.directCallableDeclaration(symbol.node.body,new Set(seen).add(symbol.origin));
  return ['fn','predicate','operation','operator-declaration','constructor'].includes(symbol.category);
 }
 /** A finite spine observation follows exact lazy constructor tails only. */
 private nativeSequence(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):NativeSequence|NativeEvaluation|undefined {
  node=this.semantic(node);const type=this.descriptor(node,values);
  if(type?.tag!=='apply'||type.head.tag!=='atom'||type.head.origin!==standardOrigin('Collections','List'))return;
  const authority=nativeInterfaceAuthority(standardOrigin('List','length'),this.environment);if(typeof authority==='string')return this.nativeFailure('unresolved',authority);
  return this.nativeSequenceObservation(this.nativeValue(node,values,active),type);
 }
 private nativeSequenceObservation(observed:NativeEvaluation|undefined,type:TypeTerm):NativeSequence|NativeEvaluation|undefined {
  if(!observed||observed.status!=='established'||!observed.value)return observed;
  const items:NativeElement[]=[],seen=new Set<string|NativeValue>(),provenance:NativeEvaluation[]=[observed];let cursor=observed.value,remaining=this.options.native?.maxSteps??100000;
  if(!Number.isSafeInteger(remaining)||remaining<1)return this.nativeFailure('refuted','Invalid native calculation resource limit');
  for(;;){
   if(--remaining<0)return this.nativeFailure('unresolved','List spine observation exhausted its finite resource budget');
   const identity=cursor.tag==='opaque'?cursor.origin:cursor;if(seen.has(identity))return this.nativeFailure('unresolved','Cyclic List spine requires its admitted recursion interpretation');seen.add(identity);
   const parts=this.nativeListParts(cursor,type);if('status' in parts)return parts;
   if(parts.tag==='empty')return {elementType:parts.elementType,items,provenance:{obligations:provenance.flatMap(result=>result.obligations),usedInterfaces:provenance.flatMap(result=>result.usedInterfaces)}};
   items.push(parts.head);const rest=parts.tail();if(!rest||rest.status!=='established'||!rest.value)return rest?{...rest,obligations:[...provenance.flatMap(result=>result.obligations),...rest.obligations],usedInterfaces:[...provenance.flatMap(result=>result.usedInterfaces),...rest.usedInterfaces]}:rest;provenance.push(rest);cursor=rest.value;
  }
 }
 /** All six standard List observations are invariant under retaining their
  * callable. Only demanded heads invoke callbacks; finite spine requests do not. */
 private nativeListApplication(origin:string,node:SyntaxNode,arguments_:NativeElement[],parameters:TypeTerm[],resultType:TypeTerm,values:Map<string,Form>,active:Set<string>):NativeEvaluation|undefined {
  const authority=nativeInterfaceAuthority(origin,this.environment);if(typeof authority==='string')return this.nativeFailure('unresolved',authority);
  const budget=this.options.native?.maxSteps??100000;if(!Number.isSafeInteger(budget)||budget<1)return this.nativeFailure('refuted','Invalid native calculation resource limit');
  const name=authority.binding.name,index=name==='map'?1:name==='foldLeft'?2:0,expected=name==='map'?2:name==='foldLeft'?3:1;
  if(arguments_.length!==expected||parameters.length!==expected)return this.nativeFailure('refuted','List observation has the wrong exact argument count');
  const input=arguments_[index]();if(!input||input.status!=='established'||!input.value)return input;
  const usedInterface={origin,revision:authority.module.revision,scope:authority.module.origin},inputType=parameters[index];
  if(name==='length'||name==='foldLeft'){
   const list=this.nativeSequenceObservation(input,inputType);if(!list||'status' in list)return list;
   if(name==='length')return {status:'established',value:{tag:'natural',value:BigInt(list.items.length)},obligations:list.provenance?.obligations??[],usedInterfaces:[usedInterface,...list.provenance?.usedInterfaces??[]]};
   const prefixes=new Map<number,NativeElement>();prefixes.set(0,arguments_[1]);
   for(let i=1;i<=list.items.length;i++){
    const previous=prefixes.get(i-1)!,item=list.items[i-1],read:NativeElement=this.executionThunk(()=>{
     const callback=arguments_[0]();if(!callback||callback.status!=='established')return callback;
     if(callback.value?.tag!=='callable')return this.nativeFailure('unresolved','Fold callable has no admitted invocation');
     const folded=this.nativeObservedCallback(callback.value,[previous,item],node,values,active);return folded?{...folded,obligations:[...callback.obligations,...folded.obligations],usedInterfaces:[...callback.usedInterfaces,...folded.usedInterfaces]}:folded;
    });
    if(arguments_[0].argument&&previous.argument&&item.argument)read.argument={node,bindings:this.sourceBindings(values),application:{callable:arguments_[0].argument,arguments:[previous.argument,item.argument]}};
    prefixes.set(i,read);
   }
   const result=prefixes.get(list.items.length)!();return result?{...result,obligations:[...list.provenance?.obligations??[],...result.obligations],usedInterfaces:[usedInterface,...list.provenance?.usedInterfaces??[],...result.usedInterfaces]}:result;
  }
  if(name==='map'){
   const mapped=this.nativeMappedList(node,arguments_[0],input.value,inputType,resultType,values,active);return {...mapped,obligations:[...input.obligations,...mapped.obligations],usedInterfaces:[usedInterface,...input.usedInterfaces,...mapped.usedInterfaces]};
  }
  const parts=this.nativeListParts(input.value,inputType);if('status' in parts)return parts;
  if(name==='headOption'){
   if(parts.tag==='empty')return {...input,value:{tag:'option',elementType:parts.elementType,value:null},usedInterfaces:[usedInterface,...input.usedInterfaces]};
   const option=this.retainVariant(node,resultType,`${standardOrigin('Core','Option')}::Some`,[parts.head],values,input.value);return {...option,obligations:[...input.obligations,...option.obligations],usedInterfaces:[usedInterface,...input.usedInterfaces,...option.usedInterfaces]};
  }
  if(parts.tag==='empty')return this.nativeFailure('refuted','The exact list is empty, violating the nonempty precondition');
  const projected=this.transferNative(name==='first'?parts.head():parts.tail(),node);return projected?{...projected,obligations:[...input.obligations,...projected.obligations],usedInterfaces:[usedInterface,...input.usedInterfaces,...projected.usedInterfaces]}:projected;
 }
 /** Source carriers keep their exact observation relation when passed through an
  * internally retained callable. The finite native callback boundary is unchanged. */
 private nativeObservedCallback(value:Extract<NativeValue,{tag:'callable'}>,arguments_:NativeElement[],node:SyntaxNode,values:Map<string,Form>,active:Set<string>):NativeEvaluation|undefined {
  const described=this.describeCheckedCallable(value),retained=described&&this.nativeCallableDescriptions.get(value.reference.origin),origin=retained?.declaration?.origin,type=retained?.type,consumer=this.nativeConsumer(node),registered=consumer.callbacks?.[value.reference.origin];
  if(retained&&type?.tag==='callable'){
   const canonical=this.nativeRetainedCallbacks.get(value.reference.origin);
   if(!canonical||registered?.requires!==canonical.requires||registered?.invoke!==canonical.invoke)return this.nativeFailure('unresolved','Retained callback executable differs from its exact checked source registration');
   if(!registered||!same(registered.reference,value.reference)||!registered.consumerScopes.includes(consumer.scope)||!same(registered.parameterTypes,value.parameterTypes)||registered.resultType!==value.resultType)return this.nativeFailure('unresolved','Retained callback lacks its exact interface or consumer scope');
   if(arguments_.length!==type.parameters.length)return this.nativeFailure('refuted','Retained callback has the wrong argument count');
   const source=this.retainedSourceCallable(value);
   if(source){
    const forms=arguments_.map((argument,i)=>({...this.nativeElementForms.get(argument),...argument.value?this.nativeForm(argument.value,type.parameters[i]):{type:type.parameters[i],nativeThunk:argument},argument:argument.argument}));
    const result=this.nativeInvokeDefinition(source.definition,source.values,forms,active,node);return result?{...result,usedInterfaces:[value.reference,...result.usedInterfaces]}:result;
   }
   const declaration=origin?this.graph.symbols.get(origin):undefined,definition=declaration?.node;
   if(definition?.kind==='external'&&definition.category==='fn'){
    const bound=new Map(this.nativeInterfaceValues.get(value.reference.origin)??values);
    for(const [i,parameter] of (definition.parameters??[]).entries()){const symbol=this.graph.declarations.get(parameter);if(!symbol)return this.nativeFailure('unresolved','Retained provider parameter identity is unavailable');bound.set(symbol.origin,{...arguments_[i].value?this.nativeForm(arguments_[i].value!,type.parameters[i]):{type:type.parameters[i],nativeThunk:arguments_[i]},argument:arguments_[i].argument});}
    const failed=this.nativeRequirements(definition,bound,active,node);if(failed)return failed;
    const result=this.nativeProviderObservation(node,definition,origin!,definition.parameters??[],bound,active,type.result);if(result)return {...result,usedInterfaces:[value.reference,...result.usedInterfaces]};
   }
   const owner=declaration&&declaration.owner&&this.graph.symbols.get(declaration.owner);
   if(declaration&&declaration.category==='constructor'&&declaration.owner!==standardOrigin('Dimensions','DomainPolicy')&&(owner&&owner.category==='variant'||owner&&owner.external?.representation==='variant')){
    const identities=arguments_.map(argument=>{let identity=this.nativeElementIdentities.get(argument);if(identity===undefined){identity=this.nextNativeElementIdentity++;this.nativeElementIdentities.set(argument,identity);}return identity;});
    const result=this.retainVariant(node,type.result,declaration.origin,arguments_,this.nativeInterfaceValues.get(value.reference.origin)??values,identities);return {...result,usedInterfaces:[value.reference,...result.usedInterfaces]};
   }
   if(origin&&['length','first','tail','headOption','map','foldLeft'].some(name=>origin===standardOrigin('List',name))){
    if(this.executionRuntime?.cancelled?.())return this.nativeFailure('unresolved','Execution cancelled before retained callable use');
    // These exact standard declarations have no independent source requires;
    // their canonical nonempty and callback obligations are checked below.
    const result=this.nativeListApplication(origin,node,arguments_,type.parameters,type.result,values,active);
    if(result?.status==='established'&&result.value&&nativeValueType(result.value)!==termKey(type.result))return this.nativeFailure('engine-failure','Retained List observation changed its exact result descriptor');
    return result?{...result,usedInterfaces:[value.reference,...result.usedInterfaces]}:result;
   }
  }
  const results:NativeEvaluation[]=[],inputs:NativeValue[]=[];
  for(const argument of arguments_){const result=this.completeNativeResult(argument(),node);if(!result||result.status!=='established'||!result.value)return result;results.push(result);inputs.push(result.value);}
  const result=evaluateNativeCallback(value,inputs,consumer);return {...result,obligations:[...results.flatMap(result=>result.obligations),...result.obligations],usedInterfaces:[...results.flatMap(result=>result.usedInterfaces),...result.usedInterfaces]};
 }
 private nativeValue(node:SyntaxNode,values=new Map<string,Form>(),active=new Set<string>()):NativeEvaluation|undefined {
  node=this.semantic(node);
  if(this.symbolicBody)return;
  const captured=this.executionActive&&this.executionCaptureObservations?.get(node);if(captured)return captured;
  const position=`runtime-position:${this.source(node)}:${node.span.start}:${node.span.end}`;
  if(this.executionActive&&!active.has(position)&&this.executionObligations.some(obligation=>{const use=obligation.runtimeContract!.protectedUse;return use.source===this.source(node)&&use.span.start===node.span.start&&use.span.end===node.span.end;})){
   if(this.providerRouteProbe)return this.nativeFailure('unresolved','A provider route needs an independently checked runtime decision');
   const checking=this.runtimePosition(node,values,new Set(active).add(position));if(checking.failure)return checking.failure;const previous=this.executionFacts;this.executionFacts=[...previous,...checking.facts];
   try{const result=this.nativeValue(node,values,new Set(active).add(position));return result?{...result,obligations:[...checking.decisions.flatMap(decision=>decision.obligations),...result.obligations],usedInterfaces:[...checking.decisions.flatMap(decision=>decision.usedInterfaces),...result.usedInterfaces]}:result;}finally{this.executionFacts=previous;}
  }
  const descriptor=this.descriptor(node,values),type=descriptor&&termKey(descriptor);
  if(node.kind==='literal'){
   if(node.literalKind==='NUMBER')return type?parseNativeNumericLiteral(node.value??'',type,this.nativeConsumer(node)):undefined;
   const tag=node.literalKind==='BOOLEAN'?'boolean':node.literalKind==='TEXT'?'text':node.literalKind==='SCALAR'?'scalar':undefined;
   if(tag)return this.nativeResult(tag==='boolean'?{tag,value:node.value==='true'}:{tag,value:node.value??''});return;
  }
  if(node.kind==='reference'||node.kind==='identifier'){
   const symbol=this.resolve(node);if(!symbol)return;const bound=values.get(symbol.origin);
   if(bound?.native)return this.sourceNative(bound.native,node);
   if(bound?.nativeThunk)return this.transferNative(bound.nativeThunk(),node);
   if(bound?.nativeArgument){if(this.executionActive){const argument=bound.nativeArgument;bound.nativeThunk=this.executionThunk(()=>this.nativeValue(argument.node,argument.values,argument.active??active));return this.transferNative(bound.nativeThunk(),node);}return this.transferNative(this.nativeValue(bound.nativeArgument.node,bound.nativeArgument.values,bound.nativeArgument.active??active),node);}
   if(bound?.formula?.tag==='true'||bound?.formula?.tag==='false')return this.nativeResult({tag:'boolean',value:bound.formula.tag==='true'});
   if(symbol.category==='let'&&symbol.node?.body){const recursive=this.nativeRecursive(symbol.node,values,active,node);if(recursive)return this.transferNative(recursive,node);if(!active.has(symbol.origin))return this.transferNative(this.nativeValue(symbol.node.body,values,new Set(active).add(symbol.origin)),node);}
   if(symbol.category==='axis'&&symbol.node?.body){
    const description=this.nativeValue(symbol.node.body,values,new Set(active).add(symbol.origin));if(!description||description.status!=='established'||!description.value)return description;
    const formed=resolveDimensionalObject(description.value,this.dimensionalConsumer(symbol.node.body));if(formed.status!=='established'||formed.value?.tag!=='axis-description')return this.nativeFailure(formed.status==='refuted'?'refuted':'unresolved',formed.reason??'Axis declaration description is not established');
    const axis=admittedAxisReference({origin:symbol.origin,revision:this.parsed.find(p=>p.source===symbol.source)!.sourceSha256,scope:symbol.scope.id},'source-declaration');if(axis.status!=='established'||!axis.value)return dimensionalResultToNative({...axis,value:undefined});
    const existing=this.dimensionalValues[dimensionalHandleOrigin(axis.value.reference,axis.value)];
    if(existing&&(!isDimensionalObject(existing.value)||existing.value.tag!=='axis-reference'||existing.value.key!==axis.value.key||existing.type!==axis.value.type||!same(existing.reference,axis.value.reference)))return {...this.nativeFailure('refuted','Retained source axis differs from its exact admitted declaration handle'),category:'invalidity'};
    const retained=existing?.value??axis.value;this.sourceDimensionalObjects.add(retained);
    return this.nativeResult(bindDimensionalObject(retained,this.dimensionalConsumer(node),axis.value.reference,[...new Set([...(existing?.consumerScopes??[]),this.graph.nodeScopes.get(node)!.id])]));
   }
   if(['fn','predicate','operation','operator-declaration','constructor','external'].includes(symbol.category))return this.nativeCallable(node,values,active);
   const supplied=this.options.nativeValues?.[symbol.origin],module=this.environment.modules.find(m=>m.bindings.some(b=>b.origin===symbol.origin));
   if(supplied&&module&&supplied.reference.origin===symbol.origin&&supplied.reference.revision===module.revision&&supplied.reference.scope===module.origin&&nativeValueType(supplied.value)===type)return this.sourceNative(supplied.value,node,false,true);
   return;
  }
  if(node.kind==='lambda')return this.nativeCallable(node,values,active);
  if(node.kind==='record-expression'&&type)return this.sourceRecord(node,type,values,active);
  if(node.kind==='generic'){
   if(this.executionActive&&!this.directCallableDeclaration(node)&&node.children?.[0]){
    const created=this.nativeValue(node.children[0],values,active);if(!created||created.status!=='established')return created;
    // A non-declaration generic expression cannot substitute syntax for an
    // unavailable creation observation or discard the actual retained capture.
    if(created.value&&(created.value.tag==='callable'||this.describeCheckedCallable(created.value)))return created;
    return this.nativeFailure('unresolved','Generic callable creation has no admitted callable observation');
   }
   return this.nativeCallable(node,values,active)??(node.children?.[0]?this.nativeValue(node.children[0],new Map([...values,...this.boundValues(resolveDemandValue(node,this.sourceBindings(values),this.graph)?.bindings??new Map())]),active):undefined);
  }
  if(node.kind==='local'&&node.body){
   const checked=this.executionActive?this.nativeLocalChecks(node,values,active):undefined;if(checked&&checked.status!=='established')return checked;
   const result=this.nativeValue(node.body,values,active);return result&&checked?{...result,obligations:[...checked.obligations,...result.obligations],usedInterfaces:[...checked.usedInterfaces,...result.usedInterfaces]}:result;
  }
  if(node.kind==='field'){
   if(!this.executionActive){const callable=this.nativeCallable(node,values,active);if(callable)return callable;}
   const owner=node.children?.[0]&&this.nativeValue(node.children[0],values,active);
   if(owner&&owner.status!=='established')return owner;
   if(owner?.value?.tag==='division'&&['quotient','remainder'].includes(node.name??''))return {...owner,value:node.name==='quotient'?{tag:'integer',value:owner.value.quotient}:{tag:'natural',value:owner.value.remainder}};
   if(owner?.value?.tag==='opaque'){
    const record=this.sourceRecords.get(owner.value.origin),field=record?.type===owner.value.type&&record.scope===owner.value.scope?record.fields.get(node.name??''):undefined;
    if(field)return this.accompanied(this.transferNative(field(),node),[owner]);
   }
   if(this.executionActive)return this.nativeFailure('unresolved','Callable field creation has no admitted owner and field observation');
   const resolved=resolveDemandValue(node,this.sourceBindings(values),this.graph);if(resolved&&resolved.node!==node)return this.nativeValue(resolved.node,new Map([...values,...this.boundValues(resolved.bindings)]),active);return;
  }
  if(node.kind==='if'){
   const [guard,yes,no]=node.children??[];if(!guard||!yes||!no)return;const condition=this.nativeValue(guard,values,active);
   if(!condition||condition.status!=='established')return condition??this.nativeFailure('unresolved','The conditional requires its guard observation');
   return condition.value?.tag==='boolean'?this.accompanied(this.nativeValue(condition.value.value?yes:no,values,active),[condition]):undefined;
  }
  if(node.kind==='operator-chain'||node.kind==='quantifier'){
   const previous=this.propositionObservations,observations:NativeEvaluation[]=[];
   this.propositionObservations=observations;
   try{
   const formed=this.form(node,values,active);
   if(!formed.formula)return formed.nativeFailure;
   if(freeVariables(formed.formula).size)return this.nativeFailure('unresolved','A logical operand lacks its observation');
   const decision=this.decide(formed.formula);
   const result=decision.status==='established'||decision.status==='refuted'?this.nativeResult({tag:'boolean',value:decision.status==='established'}):this.nativeFailure('unresolved',decision.reason??'Proposition has no determined truth value');
   const combined=this.accompanied(result,[...observations,...formed.observed??[]]);
   if(combined)combined.usedInterfaces=[...new Map(combined.usedInterfaces.map(r=>[JSON.stringify([r.origin,r.revision,r.scope]),r])).values()];
   return combined;
   }finally{this.propositionObservations=previous;}

  }
  if(node.kind==='index'){
   const results=(node.children??[]).map(child=>this.nativeValue(child,values,active)),failed=results.find(r=>r&&r.status!=='established');if(failed)return failed;
   if(results.some(r=>!r?.value))return;
   const result=this.dimensionalIndex(node,results[0]!.value!,results.slice(1).map(r=>r!.value!));
   return {...result,obligations:[...results.flatMap(r=>r!.obligations),...result.obligations],usedInterfaces:[...results.flatMap(r=>r!.usedInterfaces),...result.usedInterfaces]};
  }
  if(node.kind==='match'){
   const [subject,...arms]=node.children??[];if(!subject)return;let constructor:string|undefined,payload:Form[]=[];
   const result=this.nativeValue(subject,values,active);if(!result||result.status!=='established')return result;
   const own=result.value?.tag==='opaque'?this.sourceVariants.get(result.value.origin):undefined;
   if(own&&result.value?.tag==='opaque'&&own.type===result.value.type&&own.scope===result.value.scope){constructor=own.constructor;payload=own.payload.map(read=>({...this.nativeElementForms.get(read),nativeThunk:read,argument:read.argument}));}
   else {const variant=result.value&&this.nativeConstructor(result.value);constructor=variant?.origin;payload=variant?.payload.map(value=>this.nativeForm(value))??[];}
   if(!constructor)return;
   const selected=arms.find(arm=>{const ref=arm.children?.find(x=>x.kind==='reference');return ref&&this.resolve(ref)?.origin===constructor;})??arms.find(arm=>arm.category==='else'),selectedBody=selected?.children?.at(-1);if(!selected||!selectedBody)return;
   const local=new Map(values),parameters=selected.children?.find(x=>x.kind==='pattern-bindings')?.children??[];
   if(selected.category!=='else'&&parameters.length!==payload.length)return this.nativeFailure('refuted','Native result case has the wrong payload binder count');
   for(const [i,p] of parameters.entries()){const s=this.graph.declarations.get(p);if(s)local.set(s.origin,{...payload[i],type:this.descriptor(p,values)});}
   const selectedResult=this.nativeValue(selectedBody,local,active);return selectedResult?{...selectedResult,obligations:[...(result?.obligations??[]),...selectedResult.obligations],usedInterfaces:[...(result?.usedInterfaces??[]),...selectedResult.usedInterfaces]}:undefined;
  }
  if(node.kind!=='call')return;
  const [callee,...args]=node.children??[];if(!callee)return;const selected=this.nativeTarget(callee,values);
  if(selected?.external&&this.options.predicateInterfaces?.[selected.origin])return;
  const actualValues=new Map(values),call=this.staticResult.calls.find(x=>x.source===this.source(node)&&x.span.start===node.span.start&&x.span.end===node.span.end);
  for(const [origin,type] of Object.entries(call?.substitution??{}))actualValues.set(origin,{type});
  const creation=this.executionActive&&!this.directCallableDeclaration(callee)?this.nativeValue(callee,actualValues,active):undefined;
  if(this.executionActive&&!this.directCallableDeclaration(callee)&&(!creation||creation.status!=='established'))return creation??this.nativeFailure('unresolved','The source callee creation observation is unavailable');
  const retained=this.retainedSourceCallable(creation?.value);
  if(creation&&!retained){
   if(creation.value?.tag==='callable'){
    const arguments_=args.map(argument=>{const read:NativeElement=this.executionThunk(()=>this.nativeValue(argument,actualValues,active));read.argument={node:argument,bindings:this.sourceBindings(actualValues)};return read;}),result=this.nativeObservedCallback(creation.value,arguments_,callee,actualValues,active);
    return result?this.transferNative({...result,obligations:[...creation.obligations,...result.obligations],usedInterfaces:[...creation.usedInterfaces,...result.usedInterfaces]},node):result;
   }
   const inputs:NativeValue[]=[],results:NativeEvaluation[]=[];for(const argument of args){const result=this.completeNativeResult(this.nativeValue(argument,actualValues,active),node);if(!result||result.status!=='established'||!result.value)return result??this.nativeFailure('unresolved','Callable argument has no admitted native observation');inputs.push(result.value);results.push(result);}
   let result:NativeEvaluation|undefined;
   if(creation.value?.tag==='opaque'&&this.describeCheckedCallable(creation.value))result=this.nativeOperationInterfaces.get(creation.value.origin)?.(inputs);
   if(!result)return this.nativeFailure('unresolved','The observed callable has no admitted invocation');
   return this.transferNative({...result,obligations:[...creation.obligations,...results.flatMap(input=>input.obligations),...result.obligations],usedInterfaces:[...creation.usedInterfaces,...results.flatMap(input=>input.usedInterfaces),...result.usedInterfaces]},node);
  }
  if(!creation&&selected?.category==='constructor'&&selected.owner===standardOrigin('Collections','List')&&descriptor)return this.sourceVariant(node,descriptor,selected.origin,actualValues,active);
  if(!creation&&['length','first','headOption','tail','map','foldLeft'].some(name=>selected?.origin===standardOrigin('List',name))){
   const parameters=args.map(argument=>this.descriptor(argument,actualValues));if(!descriptor||parameters.some(type=>!type))return this.nativeFailure('unresolved','List observation lacks its exact input or result descriptor');
   const arguments_=args.map(argument=>{const read:NativeElement=this.executionThunk(()=>this.nativeValue(argument,actualValues,active));read.argument={node:argument,bindings:this.sourceBindings(actualValues)};return read;});
   return this.nativeListApplication(selected!.origin,node,arguments_,parameters as TypeTerm[],descriptor,actualValues,active);
  }
  const source=retained?undefined:resolveDemandValue(callee,this.sourceBindings(actualValues),this.graph,new Set(),active),definition=retained?.definition??source?.node;
  if(definition?.body&&['fn','predicate','lambda','operator-declaration',...(this.executionActive?['operation']:[])].includes(definition.kind)){
   const signature=retained?.type??this.descriptor(callee,actualValues);if(signature?.tag==='callable'&&signature.category==='operation'&&signature.effects.some(effect=>!this.executionEffects.includes(effect)))return {...this.nativeFailure('refuted','Operation callable is outside the current source effect contract'),category:'invalidity'};
   const parameters=definition.parameters??[];if(parameters.length!==args.length)return this.nativeFailure('refuted','Source native callable argument count mismatch');
   const lexical=retained?new Map(retained.values):new Map([...actualValues,...this.boundValues(source!.bindings,new Set(),this.executionActive?actualValues:undefined,active)]);
   // A delayed argument belongs to the caller's dependency context. Observing
   // f(f(x)) inside the outer body must not turn the inner call into body recursion.
   const arguments_=args.map(argument=>this.delayedNativeArgument(argument,actualValues,active));
   const result=this.transferNative(this.nativeInvokeDefinition(definition,lexical,arguments_,active,node),node);
   return result&&creation?{...result,obligations:[...creation.obligations,...result.obligations],usedInterfaces:[...creation.usedInterfaces,...result.usedInterfaces]}:result;
  }
  if(selected?.category==='constructor'&&selected.owner&&descriptor){
   const owner=this.graph.symbols.get(selected.owner);
   if(owner?.category==='variant'||owner?.external?.representation==='variant'&&selected.owner!==standardOrigin('Dimensions','DomainPolicy'))return this.sourceVariant(node,descriptor,selected.origin,actualValues,active);
  }
  if(this.providerRouteProbe&&selected&&(selected.node?.kind==='external'||selected.external&&typeof nativeInterfaceAuthority(selected.origin,this.environment)==='string'))return this.nativeFailure('unresolved','A provider route needs its exact native continuation');
  if(selected?.node?.kind==='external'){const observed=this.nativeProviderObservation(node,selected.node,selected.origin,args,actualValues,active,descriptor);if(observed)return observed;}
  const inputs:NativeValue[]=[],results:NativeEvaluation[]=[];for(const argument of args){const result=this.completeNativeResult(this.nativeValue(argument,actualValues,active),node);if(!result)return;if(result.status!=='established'||!result.value){if(result.status==='engine-failure')return result;if(selected&&['Text','Bytes','Integer','Rational'].some(m=>selected.origin===standardOrigin(m,selected.name)))return this.nativeFailure('unresolved','J.3 fixes complete mathematical inputs; no partial observation route for this unavailable operand is admitted');return result;}inputs.push(result.value);results.push(result);}
  if(selected?.category==='constructor'&&selected.owner&&descriptor){
   const constructed=this.nativeConstructorValue(selected.origin,selected.name,selected.owner,descriptor,inputs)??(this.graph.symbols.get(selected.owner)?.external?.representation==='variant'&&selected.owner!==standardOrigin('Dimensions','DomainPolicy')?this.constructCheckedValue(descriptor,{kind:'variant',constructor:selected.origin,payload:inputs}):undefined);
   if(constructed)return {...constructed,obligations:[...results.flatMap(result=>result.obligations),...constructed.obligations],usedInterfaces:[...results.flatMap(result=>result.usedInterfaces),...constructed.usedInterfaces]};
  }
  if(this.executionActive&&selected?.origin===standardOrigin('Dimensions','freshAxis')&&this.executionRuntime?.invoke){
   const declared=selected.external?.type,effects=declared?.tag==='callable'?declared.effects:[];
   if(effects.some(effect=>!this.executionEffects.includes(effect)))return {...this.nativeFailure('refuted','Fresh axis operation is outside the source effect contract'),category:'invalidity'};
   if(this.executionRuntime.cancelled?.())return this.nativeFailure('unresolved','Cancellation preceded the fresh axis protected use');
   const supplied=this.executionRuntime.invoke(selected.origin,inputs,{node,scope:this.graph.nodeScopes.get(node)?.id??this.source(node),type:descriptor,category:'operation',effects:this.executionEffects,consumer:this.nativeConsumer(node),dimensions:this.dimensionalConsumer(node)});
   if(supplied)return {...supplied,obligations:[...results.flatMap(result=>result.obligations),...supplied.obligations],usedInterfaces:[...results.flatMap(result=>result.usedInterfaces),...supplied.usedInterfaces]};
  }
  if(selected?.owner===standardOrigin('Dimensions','DomainPolicy')||selected?.external&&selected.origin===standardOrigin('Dimensions',selected.name)){
   const result=this.dimensionalCall(node,selected.origin,inputs);
   return result?{...result,obligations:[...results.flatMap(r=>r.obligations),...result.obligations],usedInterfaces:[...results.flatMap(r=>r.usedInterfaces),...result.usedInterfaces]}:undefined;
  }
  if(this.executionActive&&selected&&(selected.external||selected.node?.kind==='external')&&this.executionRuntime?.invoke){
   if(this.executionRuntime.cancelled?.())return this.nativeFailure('unresolved','Execution request cancelled before protected native use');
   const declared=selected.external?.type??this.staticResult.declarations.find(declaration=>declaration.origin===selected.origin)?.type,category=selected.external?.category??selected.node?.category??selected.category,required=declared?.tag==='callable'?declared.effects:[];
   if(category==='operation'&&required.some(effect=>!this.executionEffects.includes(effect)))return {...this.nativeFailure('refuted','Operation effect is outside the current source effect contract'),category:'invalidity'};
   const supplied=this.executionRuntime.invoke(selected.origin,inputs,{node,scope:this.graph.nodeScopes.get(node)?.id??this.source(node),type:descriptor,category,effects:this.executionEffects,consumer:this.nativeConsumer(node),...(selected.node?.kind==='external'&&declared?{declaration:{origin:selected.origin,sourceDigest:this.parsed.find(source=>source.source===selected.source)?.sourceSha256??'',providerEntry:selected.node.value??'',type:declared}}:{})});
   if(supplied)return {...supplied,obligations:[...results.flatMap(result=>result.obligations),...supplied.obligations],usedInterfaces:[...results.flatMap(result=>result.usedInterfaces),...supplied.usedInterfaces]};
  }
  if(!selected?.external||selected.external.category!=='fn'||!['Text','Bytes','Integer','Rational','List','FiniteSet','FiniteMap'].some(m=>selected.origin===standardOrigin(m,selected.name)))return;
  const result=evaluateNativeInterface(selected.origin,inputs,this.nativeConsumer(node));
  return {...result,obligations:[...results.flatMap(r=>r.obligations),...result.obligations],usedInterfaces:[...results.flatMap(r=>r.usedInterfaces),...result.usedInterfaces]};
 }
 private term(node:SyntaxNode,values=new Map<string,Form>(),active=new Set<string>(),observeNative=true):Term|undefined {
  node=this.semantic(node);const descriptor=this.descriptor(node,values),type=descriptor?termKey(descriptor):'unresolved';
  const scope=this.graph.nodeScopes.get(node)?.id??this.source(node);
  const native=observeNative?this.nativeValue(node,values,active):undefined;if(native?.status==='established'&&native.value)return this.nativeTerm(native.value);
  if(node.kind==='parameter'){const symbol=this.graph.declarations.get(node);return symbol?{tag:'variable',origin:symbol.origin,type,scope:symbol.scope.id}:undefined;}
  if(node.kind==='literal'){
   if(!observeNative&&node.literalKind==='NUMBER'&&descriptor){const literal=parseNativeNumericLiteral(node.value??'',type,this.nativeConsumer(node));return literal.status==='established'&&literal.value?this.nativeTerm(literal.value):undefined;}
   const literalType=descriptor??(node.literalKind==='BOOLEAN'?{tag:'atom' as const,origin:this.environment.literals?.boolean??'unresolved',kind:{tag:'base' as const,name:'Type' as const}}:undefined);
   return {tag:'literal',value:node.literalKind==='BOOLEAN'?node.value==='true':node.value??'',type:literalType?termKey(literalType):type,scope:'literal'};
  }
  if(node.kind==='reference'||node.kind==='identifier'){
   const s=this.resolve(node);if(!s)return;
   const bound=values.get(s.origin);if(bound?.term)return bound.term;
   if(bound?.nativeArgument&&!active.has(s.origin))return this.term(bound.nativeArgument.node,bound.nativeArgument.values,new Set(active).add(s.origin),observeNative);
   if(!observeNative&&bound){
    if(bound.native)return this.nativeTerm(bound.native);
    if(bound.nativeArgument&&!active.has(s.origin))return this.term(bound.nativeArgument.node,bound.nativeArgument.values,new Set(active).add(s.origin),false);
    if(bound.nativeThunk||bound.argument)return;
   }
   if(bound?.formula?.tag==='true'||bound?.formula?.tag==='false')return {tag:'literal',value:bound.formula.tag==='true',type,scope:'literal'};
   if(s.category==='let'&&s.node?.body&&!active.has(s.origin))return this.term(s.node.body,values,new Set(active).add(s.origin),observeNative);
   // A local declaration name alone cannot identify varying retained captures.
   // Global declarations are fixed; otherwise retain a bound term or stay opaque.
   if(!observeNative&&s.scope.parent&&s.node?.body&&['fn','predicate','operation','operator-declaration'].includes(s.category)&&this.staticResult.obligations.some(obligation=>obligation.role==='capture-validity'&&obligation.source===s.source&&obligation.span.start===s.node!.span.start))return;
   return {tag:['parameter','quantified','pattern','generic'].includes(s.category)?'variable':'constant',origin:s.origin,type,scope:s.scope.id};
  }
  if(node.kind==='generic'){const target=node.children?.[0]?this.term(node.children[0],values,active,observeNative):undefined;return target&&!observeNative?{...target,type}:target;}
  if(node.kind==='field'&&node.children?.[0]&&node.name){
   const ownerNode=clean(node.children[0]),ownerType=this.descriptor(ownerNode,values),head=ownerType?.tag==='apply'?ownerType.head:ownerType;
   const owner=head?.tag==='atom'?this.graph.symbols.get(head.origin):undefined;
   const field=owner&&this.graph.members.get(owner.origin)?.get(node.name),externalField=owner?.external?.representation==='record'&&Object.hasOwn(owner.external.fields??{},node.name);
   const receiver=this.term(ownerNode,values,active,observeNative);
   if(owner&&receiver&&(field?.category==='field'||externalField)){
    const dependency=owner.external&&this.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===owner.origin));
    // A projection belongs to its nominal field, independent of the source use position.
    return {tag:'application',origin:field?.origin??`${owner.origin}::${node.name}`,revision:dependency?dependency.revision:this.parsed.find(source=>source.source===owner.source)?.sourceSha256??this.staticResult.profile,args:[receiver],type,scope:field?.scope.id??owner.scope.id};
   }
  }
  if(node.kind==='call'&&node.children?.[0]){
   if(!observeNative){const signature=this.descriptor(node.children[0],values);if(signature?.tag==='callable'&&signature.category==='operation')return;}
   const selected=this.nativeTarget(node.children[0],values),authority=selected&&nativeInterfaceAuthority(selected.origin,this.environment);
   if(!observeNative&&selected?.category==='constructor'){
    const args=node.children.slice(1).map(x=>this.term(x,values,active,false));if(args.some(x=>!x))return;
    const module=this.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===selected.owner));
    return {tag:'application',origin:selected.origin,revision:module?.revision??this.parsed.find(source=>source.source===selected.source)?.sourceSha256??this.staticResult.profile,args:args as Term[],type,scope:module?.origin??selected.scope.id};
   }
   if(authority&&typeof authority!=='string'&&!this.options.predicateInterfaces?.[selected!.origin]){
    const args=node.children.slice(1).map(x=>this.term(x,values,active,observeNative));if(args.some(x=>!x))return;
    return {tag:'application',origin:selected!.origin,revision:authority.module.revision,args:args as Term[],type,scope:selected!.scope.id};
   }
  }
  const children=node.kind==='record-expression'?(node.children??[]).flatMap(x=>x.kind==='field-initialisers'?(x.children??[]).slice().sort((a,b)=>(a.name??'').localeCompare(b.name??'')).flatMap(f=>f.body?[f.body]:[]):[]):node.children??[];
  const args=children.map(x=>this.term(x,values,active,observeNative));if(args.some(x=>!x))return;
  const first=node.kind==='call'&&node.children?.[0]?clean(node.children[0]):undefined;
  const selected=first?.kind==='reference'?this.resolve(first):undefined;
  return {tag:'application',origin:selected?.origin??`${node.kind}:${node.name??''}:${scope}:${node.span.start}`,revision:this.parsed.find(x=>x.source===(selected?.source??this.source(node)))?.sourceSha256??this.staticResult.profile,args:args as Term[],type,scope:selected?.scope.id??scope};
 }
 private termArgument(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):Form {
  const native=this.nativeValue(node,values,active),term=native?.status==='established'&&native.value?this.nativeTerm(native.value):this.term(node,values,active),type=this.descriptor(clean(node),values);
  const boolean=type?.tag==='proposition'||type?.tag==='atom'&&type.origin===this.environment.literals?.boolean||node.literalKind==='BOOLEAN';
  if(boolean){const formed=this.form(node,values,active);return {...formed,term,type:formed.type??type,...(native?.value?{native:native.value}:{})};}
  return term?{term,type,...(native?.value?{native:native.value}:{})}:{gap:`No formed typed term for ${node.kind}`};
 }
 private sourceBindings(values:Map<string,Form>):DemandBindings {
  return new Map([...values].flatMap(([origin,value])=>{
   if(value.argument)return [[origin,value.argument] as const];
   const symbol=this.graph.symbols.get(origin),node=symbol?.node;return value.type&&node&&symbol.category==='generic'?[[origin,{node,bindings:new Map<string,DemandArgument>(),type:value.type}] as const]:[];
  }));
 }
 private domain(node:SyntaxNode,values=new Map<string,Form>()):DomainReference|undefined {
  const term=this.term(node,values,new Set(),false),type=this.descriptor(clean(node),values),head=type?.tag==='apply'&&type.head.tag==='atom'?this.graph.symbols.get(type.head.origin):undefined;
  const element=head?.external?.domainElementArgument!==undefined&&type?.tag==='apply'?type.arguments[head.external.domainElementArgument]:undefined;
  if(!term||!element)return;
  const reference=this.domainIdentity(term,termKey(element));
  if(termVariables(term).size||this.symbolicBody)return reference;
  const observed=this.nativeValue(node,values);
  if(!observed)return reference;
  if(observed.status==='engine-failure')throw new Error(observed.reason??'Domain observation failed');
  if(observed.status!=='established'||!observed.value||!type||nativeValueType(observed.value)!==termKey(type))return;
  this.propositionObservations?.push(observed);
  const set=observed.value;
  if(set.tag==='finite-set'&&set.elementType===reference.elementType){
   // Construction has already checked equality and removed duplicates.
   // Keep each actual value for nominal field, constructor and callback uses.
   const members=set.items.map(value=>{const member=this.nativeTerm(value);this.formedMembers.set(member,value);return member;});
   this.formedDomains.set(reference,{origin:reference.origin,revision:reference.revision,scope:reference.scope,complete:true,values:members,equality:termEqual});
  }
  return reference;
 }
 private enumeration(reference:DomainReference):FiniteDomain<Term|boolean>|undefined {
  const data=this.formedDomains.get(reference)??this.options.domains?.[reference.origin];
  if(data&&data.origin===reference.origin&&data.scope===reference.scope&&data.revision===reference.revision)return data as FiniteDomain<Term|boolean>;
 }
 private exactEmpty(reference:DomainReference):boolean {
  const data=this.enumeration(reference);return !!data?.complete&&!data.values.length;
 }
 private member(reference:DomainReference,value:Term|boolean,node?:SyntaxNode):Form|undefined {
  const term:Term=typeof value==='boolean'?{tag:'literal',value,type:reference.elementType,scope:'literal'}:value;
  if(validateTerm(term)||term.type!==reference.elementType)return;
  const retained=this.formedMembers.get(term);
  const evaluated=retained?this.nativeResult(retained):evaluateNativeTerm(term,node?this.nativeConsumer(node):{...this.options.native,environment:this.environment,scope:reference.scope});
  if(evaluated?.status==='engine-failure')throw new Error(evaluated.reason??'Member observation failed');
  if(evaluated&&evaluated.status!=='established'||!evaluated&&(term.tag==='literal'||term.tag==='rational'))return;
  if(evaluated)this.propositionObservations?.push(evaluated);
  const native=evaluated?.value;
  if(native&&nativeValueType(native)!==reference.elementType)return;
  return {term,native,...(native?.tag==='boolean'?{formula:native.value?truth:falsity}:term.type==='@'+this.environment.literals?.boolean?{formula:{tag:'predicate' as const,origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}}:{})};
 }
 private instanceDemand(source:QuantifiedSource,values:Map<string,Form>):Demand {
  const supplied=this.options.providers??[],origins=new Set(supplied.map(p=>p.origin));
  const providers=[...(this.standardProviders??=standardDemandProviders(this.environment)).filter(p=>!origins.has(p.origin)),...supplied];
  return observationDemand(source.body,this.graph,'proposition',providers,this.demandOptions(this.sourceBindings(values),values)).equation;
 }
 // The same declared identity governs formation, substitution, demand and
 // theorem instantiation. A supplied enumeration is evidence for that identity.
 private domainIdentity(term:Term,elementType:string,fallback?:DomainReference):DomainReference {
  const origin=term.tag==='variable'||term.tag==='constant'?term.origin:`term:${JSON.stringify(term)}`;
  // Substituting a new term may bind a different domain. An existing
  // premise keeps its original revision and scope across environment changes.
  if(fallback?.origin===origin)return fallback;
  const data=this.options.domains?.[origin],supplied=data?.origin===origin?data:undefined;
  // A dependent application has a term-specific identity, but its
  // declaration still determines the revision and scope.
  const declaration=term.tag==='application'?term.origin:origin;
  const symbol=this.graph.symbols.get(declaration),dependency=this.environment.modules.find(m=>m.bindings.some(b=>b.origin===declaration));
  const revision=dependency?.revision??this.parsed.find(x=>x.source===symbol?.source)?.sourceSha256??supplied?.revision??fallback?.revision??this.staticResult.profile;
  const scope=dependency?.origin??symbol?.scope.id??supplied?.scope??fallback?.scope??term.scope;
  return {origin,revision,scope,elementType,term};
 }
 private decide(formula:Formula,premises:Formula[]=[]):Decision {
  let remaining=this.options.maxInstances??4096,unformed=false;
  const normalise=(f:Formula,conditional=true):Formula=>{
   if(--remaining<0)return f;
   const recursiveNode=f.tag==='predicate'&&f.origin==='pollyaxis.recursion::callbackDomain'&&f.args[0]?.tag==='constant'?this.graph.symbols.get(f.args[0].origin)?.node:undefined;
   const recursive=sourceRecursionCondition(this.recursion,f,{...(recursiveNode?this.nativeConsumer(recursiveNode):this.options.native),environment:this.environment,scope:f.tag==='predicate'?f.scope:'unknown',callbacks:{...this.options.native?.callbacks,...Object.fromEntries(this.nativeCallbacks)}});if(recursive)return recursive;
   if(f.tag==='predicate'&&f.origin==='pollyaxis:Boolean-value'&&f.revision===this.staticResult.profile&&f.scope==='pollyaxis:Core'&&f.args.length===1&&f.args[0].tag==='literal'&&f.args[0].type===`@${this.environment.literals?.boolean??standardOrigin('Core','Boolean')}`&&typeof f.args[0].value==='boolean')return f.args[0].value?truth:falsity;
   if(f.tag==='predicate'&&f.origin.startsWith('Constructor(')&&f.origin.endsWith(')')&&f.args.length===1){
    const origin=f.origin.slice(12,-1),constructor=this.graph.symbols.get(origin),revision=constructor&&(this.parsed.find(x=>x.source===constructor.source)?.sourceSha256??this.environment.modules.find(m=>[...m.bindings,...m.opaqueTypes??[]].some(b=>b.origin===constructor.owner))?.revision);
    if(constructor?.category==='constructor'&&f.revision===revision&&f.scope===constructor.scope.id){const observed=constructorObservationFormula(f.args[0],origin,this.graph);if(observed)return observed;}
   }
   if(f.tag==='not')return {...f,arg:normalise(f.arg,conditional)};
   if('left' in f)return {...f,left:normalise(f.left,conditional),right:normalise(f.right,conditional)};
   if(f.tag==='forall'||f.tag==='exists'){
    const quantified=f,source=this.sourceQuantifiers.get(f),family=this.sourceRequirementDomains.get(f.domain);
    const data=this.enumeration(quantified.domain);
    if(source){
     // Project the domain and the *universal* body family before either
     // truth rule. The projection has separate occurrence evidence. It is
     // evaluated without dispatching an external operation or provider.
     const previous=this.executionActive;
     try{
      this.executionActive=false;
      const needs=demandRequirements(this.instanceDemand({...source,body:source.node},source.values));
      for(const need of needs.formulas){
       const condition=normalise(need,conditional);
       if(entail(conditional?premises:[],condition,{maxAtoms:this.options.maxAtoms??16}).status!=='established'){
        unformed=true;return f;
       }
      }
      if(needs.gaps.length){unformed=true;return f;}
     }finally{this.executionActive=previous;}
    }
    if(!data)return f;
    const instances:Formula[]=[];let wellTyped=true;
    const context=source??family;
    const invalid=():Decision=>{wellTyped=false;return {status:'unresolved',method:'typed-domain-instance',atoms:[],reason:'Member or applicable body is not formed'};};
    const result=decideFiniteQuantifier(quantified.tag,data,quantified.domain,value=>{
     if(remaining<0)return invalid();
     const member=this.member(quantified.domain,value,context?.body);
     if(!member?.term)return invalid();
     let statement:Formula;
     if(context){
      const values=new Map(context.values);values.set(quantified.binder.origin,member);
      this.memberDepth++;
      try{
       if(source){
        const body=this.form(context.body,values,new Set(context.active));
        if(body.nativeFailure?.status==='engine-failure')throw new Error(body.nativeFailure.reason);
        if(!body.formula)return invalid();
        this.propositionObservations?.push(...body.observed??[]);
        statement=body.formula;
       }else{
        const needs=demandRequirements(this.instanceDemand(context,values));
        if(needs.gaps.length)return invalid();
        statement=all(needs.formulas);
       }
      }finally{this.memberDepth--;}
     }else statement=substituteFormula(quantified.body,new Map([[quantified.binder.origin,member.term]]));
     const instance=normalise(statement,conditional);
     instances.push(instance);
     // A premise is normalised independently. Letting its own quantified
     // instances normalise the complete premise context recurses into itself
     // and can also conceal which assumption justified the reduction.
     const independent=conditional?premises.map(premise=>normalise(premise,false)):[];
     return entail(independent,instance,{maxAtoms:this.options.maxAtoms??16,completeTheory:[instance,...independent].every(item=>atomsOf(item).size===0)});
    });
    if(result.failure==='implementation')throw new Error(`Finite quantifier implementation failure: ${result.reason??'provider failed'}`);
    if(!wellTyped||instances.length!==data.values.length){unformed=true;return f;}
    if(result.status==='established')return truth;if(result.status==='refuted')return falsity;
    // Complete finite coverage permits exact conjunction/disjunction even when
    // individual instances contain caller variables. Sampling cannot do this.
    // The finite checker invokes the callback only after identity/uniqueness
    // checks, so a rejected domain cannot supply the full instance list.
    if(data.complete&&wellTyped&&data.origin===quantified.domain.origin&&data.revision===quantified.domain.revision&&data.scope===quantified.domain.scope&&instances.length===data.values.length&&remaining>=0)
     return quantified.tag==='forall'?all(instances):instances.reduce<Formula>((left,right)=>left.tag==='false'?right:{tag:'or',left,right},falsity);
    return f;
   }
   return f;
  };
  const normal=normalise(formula),assumptions=premises.map(premise=>normalise(premise,false));
  if(unformed)return {status:'unresolved',method:'quantified-formation',atoms:[...atomsOf(formula)],reason:'Exact member and universal body formation are required before quantified truth'};
  if(remaining<0)return {status:'unresolved',method:'mathematical-instance-budget',atoms:[...atomsOf(formula)],reason:'Finite instantiation budget exhausted; original proposition retained'};
  return entail(assumptions,normal,{maxAtoms:this.options.maxAtoms??16,completeTheory:[normal,...assumptions].every(x=>atomsOf(x).size===0)});
 }

 /** Logical formula formation follows actual bound origins and never guesses a primitive from display text. */
 form(node:SyntaxNode,values=new Map<string,Form>(),active=new Set<string>()):Form {
  node=this.semantic(node);
  const selectedPredicate=node.kind==='call'&&node.children?.[0]?this.nativeTarget(node.children[0],values):undefined,hasPredicateInterface=selectedPredicate&&this.options.predicateInterfaces?.[selectedPredicate.origin];
  if(hasPredicateInterface&&selectedPredicate&&typeof nativeInterfaceAuthority(selectedPredicate.origin,this.environment)!=='string')return this.gap(node,'The locked native predicate meaning cannot be replaced by a supplied interpretation without checked equivalence');
  if(this.proofFormation&&node.kind==='call'){
   const [callee,...args]=node.children??[],selected=callee&&this.nativeTarget(callee,values),equality=selected&&!this.options.predicateInterfaces?.[selected.origin]&&nativeEqualityInterface(selected.origin,this.environment);
   if(equality&&args.length===2){const [first,second]=args.map(arg=>this.term(arg,values,active));if(first&&second&&first.type===equality.reference.type&&second.type===equality.reference.type)return {formula:{tag:'equal',equality:equality.reference,first,second}};}
  }
  const declaredBody=node.kind==='call'&&node.children?.[0]&&resolveDemandValue(clean(node.children[0]),this.sourceBindings(values),this.graph)?.node.body;
  const preserveQuantifier=declaredBody&&clean(declaredBody).kind==='quantifier'&&!this.executionActive;
  if(['call','match','field','reference','index'].includes(node.kind)&&!hasPredicateInterface&&!preserveQuantifier){
   const native=this.nativeValue(node,values,active);if(native?.status==='established'&&native.value?.tag==='boolean')return {...this.nativeForm(native.value,this.descriptor(node,values)),observed:[native]};
   const callee=node.kind==='call'?clean(node.children![0]):undefined,selected=callee&&this.nativeTarget(callee,values);
   // Runtime evidence can establish truth only after this actual source use
   // is formed; an unavailable or rejected admission cannot become its body.
   if(native&&native.status!=='established'&&(this.runtimeConditionFormation>0||this.memberDepth>0&&this.executionActive||native.completion==='partial-bottom'||['index','field'].includes(node.kind)||selected&&this.recursiveGroup(selected.origin)||node.kind==='reference'&&this.resolve(node)&&this.recursiveGroup(this.resolve(node)!.origin)||selected?.external&&['Text','Bytes','Integer','Rational','List','FiniteSet','FiniteMap','Dimensions'].some(m=>selected.origin===standardOrigin(m,selected.name))))return {nativeFailure:native,gap:native.reason};
  }
  if(node.kind==='literal')return node.literalKind==='BOOLEAN'?{formula:node.value==='true'?truth:falsity}:this.gap(node,`Non-Boolean literal in proposition at ${node.span.start}`);
  if(node.kind==='reference'||node.kind==='identifier'){
   const s=this.resolve(node);if(!s)return this.gap(node,`Unresolved proposition reference ${node.name??node.value}`);
   const current=values.get(s.origin);
   if(current?.nativeArgument&&!current.formula&&!active.has(s.origin))return this.form(current.nativeArgument.node,current.nativeArgument.values,new Set(active).add(s.origin));
   if(current)return current;
   if(s.category==='let'&&s.node?.body){if(active.has(s.origin))return this.gap(node,'Cyclic proposition requires an admitted interpretation');return this.form(s.node.body,values,new Set(active).add(s.origin));}
   if(['parameter','quantified','generic','pattern'].includes(s.category)){
    const term=this.term(node,values,active);return term?{formula:{tag:'predicate',origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]},term}:this.gap(node,'Unformed proposition parameter');
   }
   return this.gap(node,`Origin ${s.origin} has no admitted pure proposition interpretation`);
  }
  if(node.kind==='call'){
   const [callee,...args]=node.children??[];if(!callee)return this.gap(node,'Missing callable in proposition');
   const target=clean(callee),resolved=resolveDemandValue(target,this.sourceBindings(values),this.graph),definition=resolved?.node;
   const direct=target.kind==='generic'?clean(target.children![0]):target;
   const s=direct.kind==='reference'?this.resolve(direct):definition&&this.graph.declarations.get(definition);
   if(definition?.body&&['predicate','fn','lambda','operator-declaration'].includes(definition.kind)){
    const origin=this.graph.declarations.get(definition)?.origin??`${this.source(definition)}:${definition.span.start}`;
    if(active.has(origin))return this.gap(node,'Recursive predicate needs interpretation certificate');
    const ps=definition.parameters??[];if(ps.length!==args.length)return this.gap(node,'Predicate argument arity mismatch');
    const bindings=new Map([...values,...this.boundValues(resolved!.bindings)]),types=new Map([...values].flatMap(([origin,value])=>value.type?[[origin,value.type] as const]:[]));
    for(const [origin,type] of this.graph.callSubstitutions.get(node)??[])bindings.set(origin,{type:substitute(type,types)});
    for(let i=0;i<ps.length;i++){
     const arg=this.termArgument(args[i],values,active);if(!arg.formula&&!arg.term)return arg;
     const p=this.graph.declarations.get(ps[i]);if(!p)return this.gap(ps[i],'Parameter origin unavailable');bindings.set(p.origin,{...arg,argument:{node:args[i],bindings:this.sourceBindings(values)}});
    }
    const formed=this.form(definition.body,bindings,new Set(active).add(origin));
    if(definition.kind==='predicate'&&formed.formula&&[...this.graph.modules.values()].some(module=>[...module.public.values()].some(access=>access.some(a=>a.symbol.origin===origin)))){
     const genericArguments=(definition.genericParameters??[]).flatMap(parameter=>{const symbol=this.graph.declarations.get(parameter),type=symbol&&bindings.get(symbol.origin)?.type;return type?[type]:[];}),genericTerms=genericArguments.map(type=>this.descriptorTerm(type)),arguments_=ps.map(parameter=>{const symbol=this.graph.declarations.get(parameter);return symbol&&bindings.get(symbol.origin)?.term;});
     if(genericArguments.length===(definition.genericParameters?.length??0)&&genericTerms.every((term):term is Term=>!!term)&&arguments_.every((term):term is Term=>!!term)){
      const symbol=this.graph.declarations.get(definition)!,proposition:Formula={tag:'predicate',origin,revision:this.parsed.find(p=>p.source===symbol.source)!.sourceSha256,scope:symbol.scope.id,args:[...genericTerms,...arguments_]};
      this.predicateAbstractions.set(JSON.stringify([formulaKey(formed.formula),formulaKey(proposition)]),{origin,definition,bindings:new Map(bindings),genericArguments,proposition,expansion:formed.formula});
     }
    }
    return formed;
   }
   if(!s)return this.gap(node,'Unresolved callable proposition origin');
   if(s.category==='quantified'){
    const term=this.term(node,values,active,false);
    if(term&&term.type==='@'+this.environment.literals?.boolean)return {term,formula:{tag:'predicate',origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}};
   }
   if(s.category==='predicate'||s.category==='fn'){
    const argsForm=args.map(a=>this.termArgument(a,values,active));if(argsForm.some(x=>!x.term))return this.gap(node,'Unformed argument to opaque predicate');
    const declared=this.options.predicateInterfaces?.[s.origin],dependency=this.environment.modules.find(m=>m.bindings.some(b=>b.origin===s.origin)),revision=dependency?.revision??this.parsed.find(p=>p.source===s.source)?.sourceSha256??this.staticResult.profile;
    if(declared){
     if(declared.origin!==s.origin||declared.revision!==revision||declared.parameters.length!==argsForm.length)return this.gap(node,'Predicate interpretation does not match its resolved interface revision or arguments');
     try{return {formula:this.instantiatePredicate(declared,new Map(declared.parameters.map((p,i)=>[p.origin,argsForm[i].term!])))};}catch(error){return this.gap(node,error instanceof Error?error.message:String(error));}
    }
    // The printed spelling cannot grant any evidence, but scoped use remains an opaque proposition.
    return {formula:{tag:'predicate',origin:s.origin,revision,scope:s.scope.id,args:argsForm.map(x=>x.term!)}};
   }
   return this.gap(node,`Callable ${s.origin} does not denote a predicate`);
  }
  if(node.kind==='local'&&node.body)return this.form(node.body,values,active);
  if(node.kind==='field'){
   const value=resolveDemandValue(node,this.sourceBindings(values),this.graph);
   if(value&&value.node!==node)return this.form(value.node,new Map([...values,...this.boundValues(value.bindings)]),active);
   const term=this.term(node,values,active),type=this.descriptor(node,values);
   if(term&&type?.tag==='atom'&&type.origin===this.environment.literals?.boolean)return {term,formula:{tag:'predicate',origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}};
   return this.gap(node,'Record field has no formed Boolean descriptor');
  }
  if(node.kind==='match')return this.matchFormula(node,values,active);
  if(node.kind==='operator-chain')return this.operatorFormula(node.children??[],values,active,node);
  if(node.kind==='quantifier'){
   const [binder,domain,body]=node.children??[];if(!binder||!domain||!body)return this.gap(node,'Malformed quantifier');
   const binding=this.graph.declarations.get(binder),description=this.domain(domain,values);
   if(!binding||!description)return this.gap(node,'Quantified domain lacks an admitted element descriptor');
   const variable:Extract<Term,{tag:'variable'}>={tag:'variable',origin:binding.origin,type:description.elementType,scope:binding.scope.id};
   const instance=new Map(values);instance.set(binding.origin,{term:variable,formula:{tag:'predicate',origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[variable]}});
   // No native observation or provider invocation at a symbolic binder.
   let statement:Form;
   this.symbolicBody++;
   try{
    if(this.exactEmpty(description)&&clean(body).kind!=='quantifier'){
     const term=this.term(body,instance,active,false);
     statement=term?{formula:{tag:'predicate',origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}}:this.form(body,instance,active);
    }else statement=this.form(body,instance,active);
   }finally{this.symbolicBody--;}
   if(!statement.formula)return statement;
   const formula:Formula={tag:node.value==='forall'?'forall':'exists',binder:variable,domain:description,body:statement.formula};
   this.sourceQuantifiers.set(formula,{node,body,values:new Map(values),active:new Set(active)});
   return {formula};
  }
  if(node.kind==='if'){
   const [b,t,f]=node.children??[];if(!b||!t||!f)return this.gap(node,'Incomplete Boolean choice');
   const cond=this.form(b,values,active);if(!cond.formula)return cond;
   if(cond.formula.tag==='true'||cond.formula.tag==='false'){
    const selected=this.form(cond.formula.tag==='true'?t:f,values,active);
    return {...selected,observed:[...cond.observed??[],...selected.observed??[]]};
   }
   const yes=this.form(t,values,active),no=this.form(f,values,active);if(!yes.formula||!no.formula)return this.gap(node,'Conditional branch proposition remains unresolved');
   return {observed:[...cond.observed??[],...yes.observed??[],...no.observed??[]],formula:{tag:'or',left:{tag:'and',left:cond.formula,right:yes.formula},right:{tag:'and',left:{tag:'not',arg:cond.formula},right:no.formula}}};
  }
  return this.gap(node,`Proposition formation for ${node.kind} has no checked rule`);
 }
 private operatorFormula(xs:SyntaxNode[],values:Map<string,Form>,active:Set<string>,whole:SyntaxNode):Form {
  let index=0;const precedence:Record<string,number>={implies:0,or:1,and:2};
  const parse=(min:number):Form=>{
   const t=xs[index++];if(!t)return this.gap(whole,'Incomplete logical expression');let lhs:Form;
   if(t.kind==='operator'&&t.value==='not'){
    const rhs=parse(3);lhs=rhs.formula?{observed:rhs.observed,formula:{tag:'not',arg:rhs.formula}}:rhs;
   }else if(t.kind!=='operator')lhs=this.form(t,values,active);else return this.gap(t,`No admitted prefix interpretation for ${t.value}`);
   while(index<xs.length){const op=xs[index],p=precedence[op.value??''];if(op.kind!=='operator'||p===undefined||p<min)break;index++;
    const rhs=parse(p+1);if(!lhs.formula||!rhs.formula)return lhs.formula?rhs:lhs;
    lhs={observed:[...lhs.observed??[],...rhs.observed??[]],formula:{tag:op.value as 'and'|'or'|'implies',left:lhs.formula,right:rhs.formula}};
   }return lhs;
  };
  const result=parse(0);if(index!==xs.length)return this.gap(whole,'Custom or ambiguous operator cannot be interpreted as classical logic');return result;
 }
 private matchFormula(node:SyntaxNode,values:Map<string,Form>,active:Set<string>):Form {
  const [subject,...arms]=node.children??[];if(!subject||!arms.length)return this.gap(node,'Match has no formed result cases');
  const bindings=this.sourceBindings(values),actual=resolveDemandValue(subject,bindings,this.graph),actualNode=actual?.node;
  const constructorReference=actualNode?.kind==='call'?actualNode.children?.[0]:actualNode;
  const reference=constructorReference?.kind==='generic'?constructorReference.children?.[0]:constructorReference;
  const selected=reference?.kind==='reference'?this.resolve(reference):undefined,known=selected?.category==='constructor'?selected.origin:undefined;
  const suppliedArguments=actualNode?.kind==='call'?actualNode.children?.slice(1)??[]:[];
  const clauses:{constructor?:string;formula:Formula}[]=[],owners=new Set<string>();
  for(const arm of arms){
   const reference=arm.children?.find(c=>c.kind==='reference'),constructor=reference&&this.resolve(reference),isDefault=arm.category==='else';
   if(!isDefault&&(constructor?.category!=='constructor'||!constructor.owner))return this.gap(arm,'Match case has no resolved constructor identity');
   if(constructor?.owner)owners.add(constructor.owner);
   const parameters=arm.children?.find(c=>c.kind==='pattern-bindings')?.children??[],local=new Map(values);
   for(let i=0;i<parameters.length;i++){
    const symbol=this.graph.declarations.get(parameters[i]),descriptor=this.descriptor(parameters[i],values);if(!symbol||!descriptor)return this.gap(arm,'Match payload lacks an exact typed binder');
    if(known===constructor?.origin&&suppliedArguments[i]){
     const argument=suppliedArguments[i],lexical=new Map([...values,...this.boundValues(actual!.bindings)]);
     local.set(symbol.origin,{...this.termArgument(argument,lexical,active),argument:{node:argument,bindings:actual!.bindings}});
    }else {
     const scrutinee=this.term(subject,values,active);if(!scrutinee)return this.gap(subject,'Match scrutinee has no formed data term');
     const term:Term={tag:'application',origin:`constructor-payload:${constructor!.origin}:${i}`,revision:this.staticResult.profile,args:[scrutinee],type:termKey(descriptor),scope:symbol.scope.id};
     local.set(symbol.origin,{term,...(descriptor.tag==='atom'&&descriptor.origin===this.environment.literals?.boolean?{formula:{tag:'predicate' as const,origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}}:{})});
    }
   }
   const body=arm.children?.at(-1),formed=body&&this.form(body,local,active);if(!formed?.formula)return formed??this.gap(arm,'Match case has no result proposition');
   clauses.push({constructor:isDefault?undefined:constructor!.origin,formula:formed.formula});
  }
  if(owners.size>1)return this.gap(node,'Match cases belong to different variants');
  const tags=[...(this.graph.members.get([...owners][0])?.values()??[])].filter(s=>s.category==='constructor').map(s=>s.origin);
  if(!clauses.some(c=>!c.constructor)&&tags.some(tag=>!clauses.some(c=>c.constructor===tag)))return this.gap(node,'Match cases do not cover the declared variant');
  if(known){const found=clauses.find(c=>c.constructor===known)??clauses.find(c=>!c.constructor);return found?{formula:found.formula}:this.gap(node,'Known constructor has no matching case');}
  const ordered=[...clauses.filter(c=>c.constructor),...clauses.filter(c=>!c.constructor)],subjectTerm=this.term(subject,values,active);
  let result=ordered.at(-1)!.formula;
  for(let i=ordered.length-2;i>=0;i--){const clause=ordered[i],condition=subjectTerm&&constructorObservationFormula(subjectTerm,clause.constructor!,this.graph);if(!condition)return this.gap(node,'Constructor guard has no exact typed observation interpretation');result=formulaEqual(clause.formula,result)?result:{tag:'or',left:{tag:'and',left:condition,right:clause.formula},right:{tag:'and',left:{tag:'not',arg:condition},right:result}};}
  return {formula:result};
 }
 private formingLocalEvidence=false;
 private readonly localDischarges=new Map<string,LocalProofDischarge>();
 private retainLocalProof(witness:LocalProofWitness,discharged?:Formula,guard?:Formula):void {const record={...witness.record,...(discharged?{discharged}:{}),...(guard?{guard}:{})};this.localDischarges.set(JSON.stringify(record),record);}
 private localProofRecords(node:SyntaxNode):LocalProofDischarge[] {return [...this.localDischarges.values()].filter(record=>record.protectedUse.source===this.source(node)&&record.protectedUse.span.start>=node.span.start&&record.protectedUse.span.end<=node.span.end);}
 /** Only direct checks in an enclosing lexical local region are applicable.
  * Their proofs are replayed independently; neither their conclusions nor the
  * containing callable's unformed clauses are used to form those proofs. */
 private localProofWitnesses(node:SyntaxNode,values=new Map<string,Form>()):LocalProofWitness[] {
  if(this.formingLocalEvidence)return [];
  const candidates:SyntaxNode[]=[];for(let scope=this.graph.nodeScopes.get(node);scope;scope=scope.parent)if(scope.node?.kind==='local')candidates.push(...scope.items.filter(item=>item.kind==='check'&&!!proofApplication(item)));
  if(!candidates.length)return [];
  this.formingLocalEvidence=true;
  try{
   const witnesses:LocalProofWitness[]=[];
   for(const check of candidates){
    const application=proofApplication(check),target=application&&ref(application),selected=target&&this.resolve(target),definition=selected?.node;
    if(!application||!check.body||!selected||this.proofStaticFailure(check))continue;
    const checkScope=this.graph.nodeScopes.get(check)!.id,primitive=this.sourcePrimitive(selected);
    let instance:Pick<DerivedRule,'nodes'|'target'|'assumptions'|'signatureFacts'|'conclusion'>,reference:NativeReference,context:ProofContext;
    const formula=this.proofForm(check.body,values).formula;if(!formula)continue;
    if(primitive){
     context=this.proofContext(check,{});
     const direct=this.primitiveCheck(application,selected,primitive,formula,context,values);
     if(typeof direct==='string')continue;
     instance={nodes:[direct],target:direct.id,assumptions:{},conclusion:formula};
     reference={origin:selected.origin,revision:STANDARD_REVISION,scope:selected.scope.id};
    }else{
     const schema=definition?.kind==='proof'?this.analyseProof(definition):definition?.kind==='external-evidence'?this.analyseExternalEvidence(definition):undefined;
     if(schema?.status!=='established')continue;
     const external=this.externalProves.get(schema.origin);if(external&&!external.consumerScopes.includes(checkScope))continue;
     const bindings=this.proofBindings(schema,application,values);if(!bindings)continue;
     let named:DerivedRule;try{named=this.instantiateProof(schema,bindings);}catch(error){if(error instanceof SubstitutionError||error instanceof ProofInstantiationError)continue;throw error;}
     context=this.proofContext(node,named.assumptions,named.derivedRules);
     if(!this.proofStatementEqual(named.conclusion,formula,context))continue;
     instance=named;
     reference={origin:schema.origin,revision:schema.revision,scope:schema.scope};
    }
    const premises=Object.values(instance.assumptions),signatureFacts=instance.signatureFacts??[];
    if(signatureFacts.some(fact=>this.decide(fact).status!=='established')||this.decide(truth,premises).status==='contradictory'||this.decide(formula).status==='refuted')continue;
    const formation=demandRequirements(observationDemand(check.body,this.graph,'complete',[...standardDemandProviders(this.environment).filter(provider=>!this.options.providers?.some(supplied=>supplied.origin===provider.origin)),...this.options.providers??[]],this.demandOptions(this.sourceBindings(values))).equation);
    if(formation.gaps.length||formation.formulas.some(required=>this.decide(required,[...signatureFacts,...premises]).status!=='established')||this.sourceCallAdmissions(check.body,{premises,signatureFacts}).some(admission=>admission.status!=='established'))continue;
    const verified=verifyProof(instance.nodes,instance.target,formula,context);if(verified.category==='engine-failure')throw Error(verified.reason??'Local source proof replay failed');if(verified.status!=='established')continue;
    const scope=this.graph.nodeScopes.get(node)?.id??this.source(node);
    witnesses.push({evidence:{formula,consumerScope:scope,reference,nodes:instance.nodes,target:instance.target,context,premises},record:{proposition:formula,premises,proof:reference,trust:verified.usedTrust,check:{source:this.source(check),digest:this.parsed.find(source=>source.source===this.source(check))!.sourceSha256,span:check.span,scope:checkScope},protectedUse:{source:this.source(node),span:node.span,scope}}});
   }
   return this.decide(truth,witnesses.map(witness=>witness.evidence.formula)).status==='contradictory'?[]:witnesses;
  }finally{this.formingLocalEvidence=false;}
 }
 /** Finite local proof support is least grounded. A cyclic candidate does
  * not hide a later independent route; ungrounded premises stay residual. */
 private localProofGround(formula:Formula,witnesses:LocalProofWitness[],premises:Formula[]=[],active=new Set<string>()):LocalProofWitness[]|undefined {
  const decision=this.decide(formula,premises);if(decision.status==='established')return [];
  if(decision.status==='refuted'||decision.status==='contradictory')return;
  const key=formulaKey(formula);if(active.has(key))return;
  const next=new Set(active).add(key);
  for(const witness of witnesses.filter(witness=>formulaEqual(witness.evidence.formula,formula))){
   const support:LocalProofWitness[]=[witness];let grounded=true;
   for(const required of witness.evidence.premises){const found=this.localProofGround(required,witnesses,premises,next);if(!found){grounded=false;break;}support.push(...found);}
   if(grounded)return [...new Set(support)];
  }
 }
 /** A separately checked use still retains its enclosing source activation. */
 private localProofActivation(node:SyntaxNode,values:Map<string,Form>):Formula|undefined {
  const guards:Formula[]=[];
  for(const ancestor of this.graph.nodeScopes.keys()){
   if(this.source(ancestor)!==this.source(node)||ancestor.span.start>node.span.start||ancestor.span.end<node.span.end||ancestor===node)continue;
   const inside=(child:SyntaxNode|undefined)=>!!child&&child.span.start<=node.span.start&&child.span.end>=node.span.end;
   if(ancestor.kind==='if'){
    const [condition,yes,no]=ancestor.children??[],inYes=inside(yes),inNo=inside(no);if(!inYes&&!inNo)continue;
    const formed=condition&&this.proofForm(condition,values).formula;if(!formed)return;
    guards.push(inYes?formed:{tag:'not',arg:formed});
   }else if(ancestor.kind==='match'){
    const [subject,...arms]=ancestor.children??[],selected=arms.find(inside);if(!selected)continue;
    const term=subject&&this.term(subject,values);if(!term)return;
    const explicit=arms.filter(arm=>arm.category!=='else').map(arm=>{const reference=arm.children?.find(child=>child.kind==='reference'),constructor=reference&&this.resolve(reference);return constructor?.category==='constructor'?constructorObservationFormula(term,constructor.origin,this.graph):undefined;});
    if(explicit.some(guard=>!guard))return;
    if(selected.category==='else')guards.push(...explicit.map(guard=>({tag:'not' as const,arg:guard!})));
    else {const index=arms.filter(arm=>arm.category!=='else').indexOf(selected);guards.push(explicit[index]!);}
   }
  }
  return all(guards);
 }
 /** Residual conditions are projected after independently checked lexical
  * evidence. The original condition, exact use and support remain in localEvidence.
  * Unknown branch guards never license speculative callback evaluation. */
 private dischargeLocalDemand(demand:Demand,values:Map<string,Form>,allowEvaluation=true,guard?:Formula):Demand {
  if(this.formingLocalEvidence)return demand;
  if(demand.tag==='and'||demand.tag==='or')return {...demand,items:demand.items.map(item=>this.dischargeLocalDemand(item,values,allowEvaluation,guard))};
  if(demand.tag==='guard'){
   const condition=demand.formula,decision=condition?this.decide(condition):undefined;
   if(decision?.status===(demand.when?'refuted':'established'))return demand;
   const selected=condition?(demand.when?condition:{tag:'not' as const,arg:condition}):undefined,combined=selected?(guard?{tag:'and' as const,left:guard,right:selected}:selected):guard;
   return {...demand,body:this.dischargeLocalDemand(demand.body,values,allowEvaluation&&decision?.status===(demand.when?'established':'refuted'),combined)};
  }
  if(demand.tag==='forall'||demand.tag==='exists')return demand;
  const formula=demand.tag==='condition'?demand.formula:demand.tag==='use'?demand.requirement:undefined,site=demand.tag==='condition'||demand.tag==='use'?demand.protectedUse??demand.site:undefined;
  if(!formula||!site)return demand;
  const node=this.sourceNode(site.source,{start:site.start,end:site.end,line:1,column:0});if(!node)return demand;
  const witnesses=this.localProofWitnesses(node,values),ownCheck=demand.tag==='condition'&&demand.role==='check',candidates=witnesses.filter(witness=>formulaEqual(witness.evidence.formula,formula)&&(!ownCheck||witness.record.check.source===site.source&&witness.record.check.span.start===site.start&&witness.record.check.span.end===site.end));
  if(candidates.length){
   const grounded=ownCheck?undefined:this.localProofGround(formula,witnesses),support:LocalProofWitness[]=grounded??[],routes:Formula[]=[];
   if(!grounded)for(const witness of candidates){
    support.push(witness);const residual:Formula[]=[];
    for(const required of witness.evidence.premises){const found=this.localProofGround(required,witnesses);if(found)support.push(...found);else residual.push(required);}
    routes.push(all(residual));
   }
   for(const used of new Set(support))this.retainLocalProof(used,formula,guard);
   const condition=grounded?truth:routes.reduce<Formula>((left,right)=>left.tag==='false'?right:{tag:'or',left,right},falsity);
   return demand.tag==='condition'?{...demand,formula:condition,condition:formulaKey(condition)}:demand.tag==='use'?{...demand,requirement:condition}:demand;
  }
  if(allowEvaluation&&demand.tag==='use'&&formula.tag==='predicate'&&formula.origin==='pollyaxis.recursion::callbackDomain'&&witnesses.length){
   const activation=this.localProofActivation(node,values);if(!activation||this.decide(activation).status!=='established')return demand;
   const condition=sourceRecursionCondition(this.recursion,formula,{...this.nativeConsumer(node,values),invocationEvidence:witnesses.map(witness=>witness.evidence)});
   if(condition?.tag==='true'){for(const support of witnesses)this.retainLocalProof(support,formula,guard);return {...demand,requirement:condition};}
  }
  return demand;
 }
 /** Requirement and observation analyses share the complete source route equation. */
 private boundValues(bindings:DemandBindings,active=new Set<DemandBindings>(),ambient?:ReadonlyMap<string,Form>,callerActive?:Set<string>):Map<string,Form> {
  if(active.has(bindings))return new Map();
  const next=new Set(active).add(bindings),values=new Map<string,Form>();
  for(const [origin,argument] of bindings){
   const retained=ambient?.get(origin);if(retained?.argument===argument){values.set(origin,retained);continue;}
   if(argument.type){const lexical=new Map([...ambient??[],...this.boundValues(argument.bindings,next,ambient,callerActive)]),types=new Map([...lexical].flatMap(([key,value])=>value.type?[[key,value.type] as const]:[]));values.set(origin,{type:substitute(argument.type,types),argument});continue;}
   const actual=argument.application?resolveDemandApplication(argument,this.graph):argument;
   if(!actual){values.set(origin,{argument,gap:"Delayed callback application lacks a source interpretation"});continue;}
   const lexical=new Map([...ambient??[],...this.boundValues(actual.bindings,next,ambient,callerActive)]);
   if(ambient&&!argument.projection&&!argument.application){const origins=actual.active??callerActive;values.set(origin,{type:this.descriptor(actual.node,lexical),nativeArgument:{node:actual.node,values:lexical,...(origins?{active:new Set(origins)}:{})},argument});continue;}
   const value=this.termArgument(actual.node,lexical,new Set(callerActive??[]));
   if(argument.projection&&value.native){
    const constructor=this.nativeConstructor(value.native),payload=constructor?.origin===argument.projection.constructor?constructor.payload[argument.projection.index]:undefined;
    if(payload){values.set(origin,{...this.nativeForm(payload,this.staticResult.declarations.find(x=>x.origin===origin)?.type),argument});continue;}
   }
   if(argument.projection&&value.term){
    const descriptor=this.staticResult.declarations.find(x=>x.origin===origin)?.type;
    const term:Term={tag:'application',origin:`constructor-payload:${argument.projection.constructor}:${argument.projection.index}`,revision:this.staticResult.profile,args:[value.term],type:descriptor?termKey(descriptor):'unresolved',scope:this.graph.symbols.get(origin)?.scope.id??value.term.scope};
    values.set(origin,{term,formula:{tag:'predicate',origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}});
   }else values.set(origin,{...value,argument});
  }
  return values;
 }
 private demandOptions(initialBindings?:DemandBindings,ambient?:Map<string,Form>):DemandOptions {
  const actual=(bindings:DemandBindings)=>new Map([...ambient??[],...this.boundValues(bindings,new Set(),ambient)]);
  return {
   initialBindings,
   operationCapture:(node,bindings)=>{
    const callee=node.children?.[0],signature=callee&&this.descriptor(callee,actual(bindings));if(signature?.tag!=='callable'||signature.category!=='operation')return false;
    const enclosing=[...this.graph.callableScopes.keys()].filter(definition=>this.source(definition)===this.source(node)&&definition.span.start<=node.span.start&&definition.span.end>=node.span.end).sort((a,b)=>(a.span.end-a.span.start)-(b.span.end-b.span.start))[0];
    const context=enclosing&&this.descriptor(enclosing);return enclosing?.kind==='operation'&&context?.tag==='callable'&&context.category==='operation'&&signature.effects.every(effect=>context.effects.includes(effect));
   },
   condition:(node,bindings)=>this.form(node,actual(bindings)).formula,
   term:(node,bindings)=>this.term(node,actual(bindings)),
   descriptor:(node,bindings)=>this.descriptor(node,actual(bindings)),
   recursiveObservation:(node,bindings,origin,observation,arguments_)=>{
    const contract=sourceRecursionDemand(this.recursion,origin,observation,arguments_.map(argument=>this.term(argument.node,actual(argument.bindings)))),definition=this.graph.symbols.get(origin)?.node;if(!contract||!definition)return;
    const key=this.recursiveUseKey(origin,observation,arguments_.map(argument=>demandTerm(argument.node,argument.bindings,this.graph)),this.source(node),node.span.start,node.span.end);
    this.recursiveDemandObservers.set(key,()=>{
     const values=actual(bindings);for(const [index,parameter] of (definition.parameters??[]).entries()){
      const symbol=this.graph.declarations.get(parameter),argument=arguments_[index];if(!symbol||!argument)return;
      values.set(symbol.origin,{argument,type:this.descriptor(argument.node,actual(argument.bindings)),nativeArgument:{node:argument.node,values:actual(argument.bindings),active:new Set(argument.active)}});
     }
     return this.nativeRecursive(definition,values,new Set(),node);
    });return {...contract,requirement:sourceRecursionCondition(this.recursion,contract.requirement,this.nativeConsumer(node))??contract.requirement,replaceBody:contract.completion==='finite-observations'||['well-founded-ranked','partial-continuous'].includes(this.recursiveGroup(origin)?.profile??'')};
   },
   nativeRoleRequirement:(node,_bindings,_origin,_observation,_role,proposition)=>{
    const source=this.source(node),scope=this.graph.nodeScopes.get(node)?.id??source,digest=this.parsed.find(p=>p.source===source)?.sourceSha256;
    if(!digest)return;
    const result=checkDimensionalClaim(dimensionalRequirementClaim(proposition,source,node.span,digest,scope),this.dimensionalConsumer(node));
    if(result.status==='engine-failure')throw new Error(result.reason??'Dimensional role evidence checker failed');
    if(result.status==='contradictory')this.log(node,'formation','15.3.1','contradictory','scoped-dimensional-role-evidence',{formula:proposition,reason:result.reason});
    return result.status==='established'?truth:['refuted','invalid','contradictory'].includes(result.status)?falsity:undefined;
   },
   nativeRequirement:(node,bindings,_origin,observation='complete')=>{
    let result=this.nativeValue(node,actual(bindings));
    if(result?.status==='established'&&result.value)result=this.sourceValueObservation(result.value,node,observation);
    if(result?.status==='engine-failure')throw new Error(`Native requirement implementation failed: ${result.reason??'unknown failure'}`);
    return result?.status==='established'?truth:result?.status==='refuted'?falsity:undefined;
   },
   quantifiedCall:(node,bindings,origin)=>{
    const values=actual(bindings),value=values.get(origin)?.native;
    if(value?.tag!=='callable')return;
    const consumer=this.nativeConsumer(node),callback=consumer.callbacks?.[value.reference.origin];
    if(!callback||callback.reference.scope!==value.reference.scope||callback.reference.revision!==value.reference.revision||
       callback.reference.origin!==value.reference.origin||!callback.consumerScopes.includes(consumer.scope))return;
    const args=node.children!.slice(1).map(argument=>this.nativeValue(argument,values)?.value);
    if(!args.every((arg,i):arg is NativeValue=>!!arg&&nativeValueType(arg)===callback.parameterTypes[i])||args.length!==callback.parameterTypes.length)return;
    const condition=callback.requires(args,'complete');
    if(condition.status==='engine-failure')throw new Error(condition.reason);
    return condition.status==='established'?truth:condition.status==='refuted'?falsity:undefined;
   },
   quantifier:(node,bindings)=>{
    const [binder,domain,body]=node.children??[],symbol=binder&&this.graph.declarations.get(binder),values=actual(bindings),reference=domain&&this.domain(domain,values);
    if(reference&&body)this.sourceRequirementDomains.set(reference,{node,body,values,active:new Set()});
    return symbol&&reference?{variable:{tag:'variable',origin:symbol.origin,type:reference.elementType,scope:symbol.scope.id},reference,empty:this.exactEmpty(reference)}:undefined;
   }
  };
 }
 private demand(n:SyntaxNode,observation='complete',initialBindings?:DemandBindings):DemandResult {
  const recursive=this.recursion.groups.find(group=>group.status==='established'&&['productive-stream','productive-coalgebra','well-founded-ranked','partial-continuous'].includes(group.profile??'')&&group.memberOrigins.some(origin=>this.graph.symbols.get(origin)?.node?.body===n));
  if(recursive){
   const origin=recursive.memberOrigins.find(origin=>this.graph.symbols.get(origin)?.node?.body===n)!,definition=this.graph.symbols.get(origin)!.node!,contract=sourceRecursionDemand(this.recursion,origin,observation);
   if(contract){const bindings=initialBindings??new Map(),parameters=definition.parameters??[],terms=parameters.map(parameter=>this.term(parameter,this.boundValues(bindings))),scope=this.graph.nodeScopes.get(n)?.id??this.source(n),site={source:this.source(n),scope,start:n.span.start,end:n.span.end};
    return {status:'complete',equation:{tag:'use',origin,observation,arguments:parameters.map(parameter=>demandTerm(parameter,bindings,this.graph)),...(terms.every((term):term is Term=>!!term)?{terms}:{}),kind:'latent',requirement:contract.requirement,relation:contract.relation,site,protectedUse:site},capabilities:[]};
   }
  }
  const supplied=this.options.providers??[],origins=new Set(supplied.map(p=>p.origin));
  const providers=[...(this.standardProviders??=standardDemandProviders(this.environment)).filter(p=>!origins.has(p.origin)),...supplied];
  const result=n.kind==='external'?externalDeclarationDemand(n,this.graph,providers,this.demandOptions(initialBindings)):observationDemand(n,this.graph,observation,providers,this.demandOptions(initialBindings));
  return {...result,equation:this.dischargeLocalDemand(result.equation,this.boundValues(initialBindings??new Map()))};
 }
 requirements(n:SyntaxNode):{formulas:Formula[];gaps:string[]} {
  return demandRequirements(this.demand(n).equation);
 }
 private invokedSourceDeclarations(n:SyntaxNode):SyntaxNode[]{
  const found=new Map<string,SyntaxNode>();const walk=(x:SyntaxNode)=>{if(x.kind==='call'){
    const target=x.children?.[0],r=target&&clean(target).kind==='reference'?this.resolve(clean(target)):undefined;
    if(r?.node?.body&&['fn','predicate','operator-declaration'].includes(r.category))found.set(r.origin,r.node);
   }for(const c of x.children??[])walk(c);};walk(n);return [...found.values()];
 }
 private analyseApplicability(n:SyntaxNode):void {
  const origin=this.graph.declarations.get(n)?.origin,clause=n.children?.find(c=>c.kind==='applicability-clause');if(!origin||!clause)return;
  const formulas=(clause.children??[]).map(c=>this.form(c)),needs=(clause.children??[]).map(c=>this.requirements(c)),formed=new Set<number>(),signatureFacts=this.options.signatureFacts?.[origin]??[];
  for(let changed=true;changed;){changed=false;for(let i=0;i<formulas.length;i++)if(!formed.has(i)&&formulas[i].formula&&!needs[i].gaps.length){
   const premises=[...signatureFacts,...[...formed].map(j=>formulas[j].formula!)];
   if(needs[i].formulas.every(f=>this.decide(f,premises).status==='established')){formed.add(i);changed=true;}
  }}
  const status:MathematicalStatus=formed.size===formulas.length?'established':needs.some((need,i)=>!formed.has(i)&&need.formulas.some(f=>this.decide(f,signatureFacts).status==='refuted'))?'invalid':'unresolved',conditions=formulas.flatMap(f=>f.formula?[f.formula]:[]);
  this.applicabilityFormation.set(origin,{status,conditions});
  this.log(clause,'formation','E.1/F.2',status,'explicit-applicability-formation',{origin,formula:all(conditions),requirements:needs.flatMap(n=>n.formulas),reason:status==='established'?undefined:'Written applicability has unestablished formation requirements; no hidden applicability is inferred'});
 }
 private analyseContract(n:SyntaxNode){
  const origin=this.graph.declarations.get(n)?.origin??`local:${this.source(n)}:${n.span.start}`,mode:ContractMode=n.contract?.mode??'inferred';
  if(this.contracts.has(origin)||this.visitingContracts.has(origin))return;
  const invalid=this.formationDefect(n);if(invalid){this.contracts.set(origin,this.log(n,'contract','D.3/D.5','invalid','source-schema-formation',{origin,mode,reason:invalid.message}));return;}
  if(this.graph.syntaxCauses(n).length){
   this.contracts.set(origin,this.log(n,'contract','D.3/D.5','unresolved','source-schema-formation',{origin,mode,reason:'Contract formation depends on a damaged declaration'}));
   return;
  }
  this.visitingContracts.add(origin);
  for(const callee of this.invokedSourceDeclarations(n.body??n))if(callee!==n)this.analyseContract(callee);

  const written=(n.contract?.children??[]).map(x=>this.form(x)),unsupported=written.flatMap(x=>x.gap?[x.gap]:[]);
  const body=n.body?this.requirements(n.body):n.kind==='external'?demandRequirements(this.demand(n).equation):n.kind==='callable-descriptor'?{formulas:[],gaps:[]}:{formulas:[],gaps:['Definition has no body']};
  const applicability=this.applicabilityFormation.get(origin);
  const applicabilityPremises=applicability?.status==='established'&&this.decide(truth,applicability.conditions).status!=='contradictory'?applicability.conditions:[];
  const signatureFacts=structuredClone([...(this.options.signatureFacts?.[origin]??[]),...applicabilityPremises]),formed=new Set<number>();let changed=true;
  const forms=(n.contract?.children??[]).map(x=>this.requirements(x));
  while(changed){changed=false;for(let i=0;i<forms.length;i++)if(!formed.has(i)&&forms[i].gaps.length===0){
   const grounded=[...formed].flatMap(j=>written[j]?.formula?[written[j].formula!]:[]),premises=[...signatureFacts,...grounded],clause=n.contract!.children![i];
   if(forms[i].formulas.every(p=>entail(premises,p).status==='established')&&this.sourceCallAdmissions(clause,{premises:grounded,signatureFacts}).every(admission=>admission.status==='established')){formed.add(i);changed=true;}
  }}
  let formationEvidence:ClauseFormationEvidence|undefined;
  const certificate=this.options.clauseFormationCertificates?.[origin],formationType=this.staticResult.declarations.find(d=>d.origin===origin)?.type??this.descriptor(n,new Map());
  const formationAdmissionSites=certificate?(n.contract?.children??[]).map(clause=>{const sites:{node:SyntaxNode;admission:SourceAdmission}[]=[];const visit=(node:SyntaxNode)=>{const admission=this.sourceCallAdmission(node,{premises:[],signatureFacts});if(admission)sites.push({node,admission});for(const child of node.children??[])visit(child);};visit(clause);return sites;}):[];
  const formationAdmissions=formationAdmissionSites.map(sites=>sites.map(site=>site.admission));
  const unsupportedFormationAdmission=formationAdmissions.some(admissions=>admissions.some(admission=>admission.status==='invalid'||admission.status==='refuted'||admission.reason?.startsWith('Source signature admission lacks')));
  if(certificate&&!unsupportedFormationAdmission&&formationType?.tag==='callable'&&written.length&&written.every(x=>!!x.formula)&&forms.every(x=>x.gaps.length===0)){
   const target:ClauseFormationTarget={origin,scope:this.graph.declarations.get(n)?.scope.id??this.graph.nodeScopes.get(n)!.id,phase:'static-required',role:'clause-formation',signature:termKey(formationType),sources:this.parsed.map(source=>({id:source.source,sha256:source.sourceSha256})),dependencies:[...this.environment.modules.map(module=>({origin:module.origin,revision:module.revision,digest:interfaceDigest(module)})),...(this.options.providers??[]).map(provider=>({origin:provider.origin,revision:provider.revision??'source-bound',digest:createHash('sha256').update(JSON.stringify(provider)).digest('hex')}))],signatureFacts,clauses:written.map((entry,i)=>({proposition:entry.formula!,requirements:[...forms[i].formulas,...formationAdmissions[i].flatMap(admission=>admission.signatureFacts)],source:{id:this.source(n.contract!.children![i]),start:n.contract!.children![i].span.start,end:n.contract!.children![i].span.end},admissions:formationAdmissionSites[i].map(({node,admission})=>({source:this.source(node),start:node.span.start,end:node.span.end,origin:admission.origin,signatureFacts:admission.signatureFacts}))}))};
   const goal=clauseFormationGoal(target),proof=checkClauseFormation(target,certificate,this.proofContext(n,{}));
   formationEvidence={target,goal,certificate:structuredClone(certificate),proof};
   this.log(n,'formation','D.3',proof.status,'independent-simultaneous-clause-formation',{origin,formula:goal,formationEvidence,trust:proof.usedTrust,assumptions:proof.usedAssumptions,reason:proof.reason});
   if(proof.status==='established'){this.clauseFormationAuthority.set(origin,structuredClone(formationEvidence));for(let i=0;i<forms.length;i++)formed.add(i);}
  }
  const inferredFormation=mode==='partial'?forms.flatMap((x,i)=>!formed.has(i)&&x.gaps.length===0?x.formulas:[]):[];
  if(mode==='partial')for(let i=0;i<forms.length;i++)if(forms[i].gaps.length===0&&forms[i].formulas.every(p=>this.decide(p,[...signatureFacts,...inferredFormation]).status==='established')&&this.sourceCallAdmissions(n.contract!.children![i],{premises:inferredFormation,signatureFacts}).every(admission=>admission.status==='established'))formed.add(i);
  const formationGaps=forms.flatMap((x,i)=>formed.has(i)?[]:[`Clause ${i+1} formation: ${x.gaps.join('; ')||'No independently grounded prerequisite'}`]);
  const requirements=[...body.formulas,...inferredFormation];
  const result=checkContract(mode,written.flatMap(x=>x.formula?[x.formula]:[]),requirements,{maxAtoms:this.options.maxAtoms??16,signatureFacts});
  // D.5 asks for the exact mathematical implication. Propositional checking
  // alone treats quantified conditions as atoms, even when an admitted finite
  // domain supplies every required instance. Preserve the written interface
  // while applying the existing source decision procedure to that obligation.
  if(mode==='complete'&&result.sufficiency.status==='unresolved'){
   const sufficiency=this.decide({tag:'implies',left:all(result.published),right:all(requirements)},signatureFacts);
   result.sufficiency=sufficiency;result.admitted=sufficiency.status==='established';
  }
  const gaps=[...unsupported,...body.gaps,...formationGaps];
  const dependent=this.invokedSourceDeclarations(n.body??n).map(x=>this.graph.declarations.get(x)?.origin).filter((x):x is string=>!!x);
  const recursive=this.recursiveGroup(origin),joint=recursive?.status==='established'?new Set(recursive.memberOrigins):new Set<string>();
  const rejected=dependent.filter(x=>x!==origin&&!joint.has(x)&&this.contracts.get(x)?.status!=='established');
  const cycle=dependent.includes(origin)||dependent.some(x=>this.visitingContracts.has(x));
  if(rejected.length)gaps.push(`Required source contract is not admitted: ${rejected.join(', ')}`);
  if(cycle&&!joint.has(origin))gaps.push('Cyclic source contracts require a checked joint interpretation');
  const status:MathematicalStatus=result.sufficiency.status==='contradictory'?'contradictory':gaps.length?'unresolved':result.sufficiency.status==='refuted'?'refuted':result.admitted?'established':'unresolved';
  const occurrences=n.body||n.kind==='external'?this.occurrences(this.demand(n.body??n).equation,n):[];
  for(let i=0;i<written.length;i++)if(written[i].formula){const clause=n.contract!.children![i];occurrences.push({proposition:written[i].formula!,role:'caller-condition',classification:'static-required',source:this.source(clause),span:clause.span,scope:this.graph.nodeScopes.get(clause)!.id,domains:[],references:[...atomsOf(written[i].formula!)],protectedUse:{source:this.source(n),span:n.span},rule:'D.1/D.3/D.5'});}
  const localEvidence=this.localProofRecords(n),trust=[...new Set([...(formationEvidence?.proof.usedTrust??[]),...localEvidence.flatMap(record=>record.trust)])];
  const contract=this.log(n,'contract','D.3–D.6',status,n.kind==='callable-descriptor'?'source-callable-descriptor-formation':'source-contract-inference',{origin,mode,requirements,published:result.published,signatureFacts,occurrences,...(formationEvidence?{formationEvidence}:{}),...(localEvidence.length?{localEvidence}:{}),...(trust.length?{trust}:{}),reason:gaps.join('; ')||result.sufficiency.reason});
  this.contracts.set(origin,contract);this.visitingContracts.delete(origin);
  if(n.body||n.kind==='external'){const d=this.demand(n.body??n);this.log(n,'observation','D.4.4',d.status==='complete'?'established':'unresolved','source-observation-equations',{origin,observation:d,reason:d.capabilities.join('; ')});}
 }
 private proofForm(n:SyntaxNode,values=new Map<string,Form>()):Form {
  this.proofFormation++;try{return this.form(n,values);}finally{this.proofFormation--;}
 }
 private proofStatementEqual(first:Formula,second:Formula,context:Pick<ProofContext,'booleanValues'|'nativeConsumer'|'allowedScopes'>):boolean {
  if(context.allowedScopes&&[...formulaScopes(first),...formulaScopes(second)].some(scope=>!context.allowedScopes!.has(scope)))return false;
  return formulaEqual(normaliseProofFormula(first,context.booleanValues,context.nativeConsumer),normaliseProofFormula(second,context.booleanValues,context.nativeConsumer));
 }
 private proofAdmissionDecisions(facts:Formula[],premises:Formula[],context:ProofContext):Decision[] {
  const normalise=(f:Formula)=>normaliseProofFormula(f,context.booleanValues,context.nativeConsumer),available=premises.map(normalise);
  return facts.map(f=>{const fact=normalise(f),decision=this.decide(fact,available);if(decision.status!=='unresolved')return decision;const independent=this.decide(fact);return independent.status==='refuted'?independent:decision;});
 }
 private sourcePrimitive(selected:BindingSymbol):ProofRule|undefined {
  const logic=this.environment.modules.find(module=>module.name==='Logic');
  if(selected.external?.category!=='proof'||selected.origin!==standardOrigin('Logic',selected.name)||!logic||interfaceDigest(logic)!==interfaceDigest(this.kernelInterface))return;
  return fixedRules[selected.name];
 }
 /** Construct the same exact direct rule at a source check and at its use.
  * A check has no evidence labels. Only reflexivity takes a value witness. */
 private primitiveCheck(application:SyntaxNode,selected:BindingSymbol,rule:ProofRule,statement:Formula,context:ProofContext,values=new Map<string,Form>()):ProofNode|string {
  const args=proofArgs(application),data=this.options.ruleInstances?.[`${this.source(application)}:${application.span.start}`];
  if(application.children?.some(child=>child.kind==='generic-suffix'&&(child.children?.length??0)>0)||args.length!==(rule==='eq-refl'?1:0))return 'Primitive check requires its exact admitted value and evidence arguments';
  if(data){
   if(data.ruleOrigin!==selected.origin||data.sourceDigest!==this.parsed.find(source=>source.source===this.source(application))?.sourceSha256||validateFormula(data.conclusion))return 'Stale typed rule instance';
   let annotated:Formula;
   try{annotated=substituteProofFormula(data.conclusion,values);}catch(error){if(error instanceof SubstitutionError)return error.message;throw error;}
   if(!formulaEqual(annotated,statement)||!this.proofStatementEqual(annotated,statement,context))return 'Stale typed rule instance';
  }
  if(rule==='eq-refl'){
   const witness=this.term(args[0],values);
   if(statement.tag!=='equal'||!witness||!termEqual(statement.first,witness)||!termEqual(statement.second,witness))return 'Reflexivity target differs from its source term';
  }
  return {id:'result',rule,conclusion:statement,premises:[],root:null,ruleReference:context.ruleOrigins?.[rule],...(data?{data:data.data}:{})};
 }
 private proofContext(n:SyntaxNode,assumptions:Record<string,Formula>,derivedRules:Record<string,DerivedRule>={}):ProofContext {
  const symbol=this.graph.declarations.get(n),key=symbol?.origin??`${this.source(n)}:${n.span.start}`,provided=this.options.proofContexts?.[key]??{};
  const equality=nativeEqualityInterface(standardOrigin('Text','equal'),this.environment);
  const logic=this.environment.modules.find(x=>x.name==='Logic'),ruleOrigins=logic&&interfaceDigest(logic)===interfaceDigest(this.kernelInterface)?Object.fromEntries(Object.entries(fixedRules).map(([name,rule])=>[rule,{origin:standardOrigin('Logic',name),revision:STANDARD_REVISION,checker:'pollyaxis.scoped-proof/1'}])):{};
  return {...provided,scope:symbol?.scope.id??this.graph.nodeScopes.get(n)!.id,assumptions,trusted:this.options.trusted??{},allowedRoots:this.options.allowedTrust??new Set(),maxAtoms:provided.maxAtoms??this.options.maxAtoms,
   booleanValues:{origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',type:`@${this.environment.literals?.boolean??standardOrigin('Core','Boolean')}`},
   nativeConsumer:{...this.nativeConsumer(n),scope:symbol?.scope.id??this.graph.nodeScopes.get(n)!.id},
   equalities:{...(equality?{[equality.reference.origin]:equality}:{}),...provided.equalities},
   ruleOrigins:{...provided.ruleOrigins,...ruleOrigins},derivedRules:{...provided.derivedRules,...derivedRules}};
 }
 private proofStaticFailure(n:SyntaxNode):{status:'invalid'|'unresolved';reason:string}|undefined {
  const findings=this.staticResult.diagnostics.filter(d=>d.primary.source===this.source(n)&&d.primary.span.start<n.span.end&&d.primary.span.end>n.span.start);
  const invalid=findings.find(d=>['established-invalidity','established-ambiguity','established-contradiction'].includes(d.judgement));
  if(invalid)return {status:'invalid',reason:`Static proof formation failed: ${invalid.code}: ${invalid.message}`};
  if(this.graph.syntaxCauses(n).length)return {status:'unresolved',reason:'Proof formation depends on a damaged declaration'};
  const incomplete=findings.find(d=>d.judgement==='unresolved'||d.judgement==='engine-failure');
  if(incomplete)return {status:'unresolved',reason:`Static proof formation is unestablished: ${incomplete.code}: ${incomplete.message}`};
 }
 /** Only the source constructor may re-form a domain at actual arguments.
  * A nominal interpretation with a similar term keeps its own identity. */
 private sourceDomainSubstitutions(formulas:Formula[],bindings:ReadonlyMap<string,Term>,types:Record<string,string>,context:NonNullable<DerivedRule['context']>):NonNullable<DerivedRule['domainSubstitution']> {
  const domains=new Map<string,DomainReference>();
  const collect=(formula:Formula):void=>{
   if(formula.tag==='not')collect(formula.arg);
   else if('left' in formula){collect(formula.left);collect(formula.right);}
   else if(formula.tag==='member'||formula.tag==='forall'||formula.tag==='exists'){
    domains.set(domainKey(formula.domain),formula.domain);
    if(formula.tag!=='member')collect(formula.body);
   }
  };
  formulas.forEach(collect);
  for(const family of Object.values(context.wellFoundedRelations??{})){
   domains.set(domainKey(family.domain),family.domain);
   collect(family.relation);
  }
  for(const coverage of Object.values(context.domains??{}))domains.set(domainKey(coverage.domain),coverage.domain);
  for(const law of Object.values(context.coinduction??{}))collect(coinductionStatement(law));
  const type=(key:string)=>Object.hasOwn(types,key)?types[key]:key;
  const typed=(term:Term):Term=>term.tag==='application'?{...term,type:type(term.type),args:term.args.map(typed)}:{...term,type:type(term.type)};
  const entries:NonNullable<DerivedRule['domainSubstitution']>=[];
  for(const [key,source] of domains){
   if(!source.term||key!==domainKey(this.domainIdentity(source.term,source.elementType)))continue;
   const term=substituteTerm(typed(source.term),bindings),element=type(source.elementType);
   if(termEqual(term,source.term)&&element===source.elementType)continue;
   entries.push({source,target:this.domainIdentity(term,element)});
  }
  return entries;
 }
 /** A predicate interpretation supplies a proposition. Recover binding
  * contexts only for authorities occurring in full within that proposition. */
 private instantiatePredicate(declared:PredicateInterface,bindings:ReadonlyMap<string,Term>):Formula {
  const formula=declared.proposition;
  const statements=new Set<string>();
  const index=(f:Formula):void=>{
   if(f.tag==='predicate')statements.add(formulaKey(f));
   else if(f.tag==='not')index(f.arg);
   else if('left' in f){index(f.left);index(f.right);}
   else if(f.tag==='forall'||f.tag==='exists')index(f.body);
  };
  index(formula);
  const families=Object.values(this.options.proofContexts??{}).flatMap(c=>Object.values(c.wellFoundedRelations??{})).filter(r=>statements.has(formulaKey(wellFoundedStatement(r))));
  const coverage=Object.values(this.options.proofContexts??{}).flatMap(c=>Object.values(c.domains??{})).filter(c=>statements.has(formulaKey(domainCoverageStatement(c))));
  const context={wellFoundedRelations:Object.fromEntries(families.entries()),domains:Object.fromEntries(coverage.entries())};
  const domainSubstitution=this.sourceDomainSubstitutions([formula],bindings,{},context);
  return instantiateStatement({context,domainSubstitution},formula,bindings);
 }
 /** Replay the checked parameterised derivation. Eigenvariables stay in that
  * derivation; only its public schemas receive capture-avoiding substitution. */
 private instantiateProof(schema:ProofSchema,values:Map<string,Form>):DerivedRule {
  if(schema.status!=='established'||!schema.node||!schema.nodes||!schema.targetId)throw Error('Checked source proof has no retained derivation');
  const source=schema.node,typeValues=new Map([...values].flatMap(([origin,value])=>value.type?[[origin,value.type] as const]:[])),typeSubstitution:Record<string,string>={};
  const generics=new Set(schema.genericParameters.map(x=>x.origin));
  const collect=(type:TypeTerm)=>{
   if(termOrigins(type).some(origin=>generics.has(origin))){const before=termKey(type),after=termKey(substitute(type,typeValues));if(before!==after)typeSubstitution[before]=after;}
   if(type.tag==='apply'){collect(type.head);type.arguments.forEach(collect);}else if(type.tag==='callable'){type.parameters.forEach(collect);collect(type.result);}
  };
  this.staticResult.expressions.forEach(x=>collect(x.type));this.staticResult.declarations.forEach(x=>collect(x.type));
  const {scope:_scope,assumptions:_assumptions,trusted:_trusted,allowedRoots:_roots,derivedRules:_rules,...retained}=schema.context;
  retained.nativeConsumer={...this.nativeConsumer(source),scope:schema.scope};
  const base:DerivedRule={origin:`${schema.origin}#checked-schema`,revision:schema.revision,scope:schema.scope,parameters:schema.parameters,assumptions:schema.assumptions,signatureFacts:schema.signatureFacts,conclusion:schema.target,nodes:schema.nodes,target:schema.targetId,derivedRules:{...schema.context.derivedRules,...schema.derivedRules},context:retained,genericParameters:[...generics],typeSubstitution};
  const bindings=new Map(schema.parameters.map(parameter=>{const term=values.get(parameter.origin)?.term;if(!term)throw new ProofInstantiationError('Proof value argument has no typed interpretation');return [parameter.origin,term] as const;}));
  base.domainSubstitution=this.sourceDomainSubstitutions([
   schema.target,...Object.values(schema.assumptions),...schema.signatureFacts,...schema.nodes.map(node=>node.conclusion),...Object.values(schema.context.trusted)
  ],bindings,typeSubstitution,retained);
  const assumptions=Object.fromEntries(Object.entries(schema.assumptions).map(([label,f])=>[label,instantiateDerivedFormula(base,f,bindings)]));
  const conclusion=instantiateDerivedFormula(base,schema.target,bindings),signatureFacts=schema.signatureFacts.map(f=>instantiateDerivedFormula(base,f,bindings));
  const formedTarget=this.proofForm(source.body!,values);if(!formedTarget.formula||!this.proofStatementEqual(formedTarget.formula,conclusion,retained))throw new ProofInstantiationError('Instantiated proof target does not preserve the checked proposition interpretation');
  for(const a of source.children?.find(c=>c.kind==='proof-assumptions')?.children??[]){const formed=a.body&&this.proofForm(a.body,values);if(!a.name||!formed?.formula||!this.proofStatementEqual(formed.formula,assumptions[a.name],retained))throw new ProofInstantiationError('Instantiated proof premise does not preserve its checked proposition interpretation');}
  let target='@source-proof-application';while(Object.hasOwn(assumptions,target))target+='@';
  const key=`${schema.origin}#parameterised`,nodes:ProofNode[]=Object.entries(assumptions).map(([label,formula])=>({id:label,rule:'assumption',conclusion:formula,premises:[],root:label}));
  nodes.push({id:target,rule:'derived',conclusion,premises:Object.keys(assumptions),root:null,data:{rule:key,substitutions:Object.fromEntries(bindings)},provenance:schema.provenance});
  return {origin:schema.origin,revision:schema.revision,scope:schema.scope,parameters:[],assumptions,signatureFacts,conclusion,nodes,target,derivedRules:{[key]:base},context:retained};
 }
 private proofBindings(schema:ProofSchema,application:SyntaxNode,values=new Map<string,Form>()):Map<string,Form>|undefined {
  const actual=proofArgs(application);if(actual.length!==schema.parameterCount)return;
  const bindings=new Map<string,Form>();
  for(let i=0;i<actual.length;i++){const formed=this.termArgument(actual[i],values,new Set());if(!formed.formula&&!formed.term)return;bindings.set(schema.parameterOrigins[i],formed);}
  const call=this.staticResult.calls.find(x=>x.source===this.source(application)&&x.span.start===application.span.start&&x.span.end===application.span.end);
  if(!call||call.status!=='solved'||this.proofStaticFailure(application))return;
  for(const [origin,type] of Object.entries(call?.substitution??{}))bindings.set(origin,{type});
  return bindings;
 }
 private analyseProof(n:SyntaxNode):ProofSchema|undefined {
  const symbol=this.graph.declarations.get(n),origin=symbol?.origin;
  if(!origin||!n.body){this.log(n,'proof','F.2','invalid','source-proof',{reason:'Missing source proof origin or conclusion'});return;}
  if(this.proofs.has(origin))return this.proofs.get(origin);
  if(this.visitingProofs.has(origin))return;
  this.visitingProofs.add(origin);
  try {
   const target=this.proofForm(n.body);if(!target.formula){this.log(n,'proof','F.2','unresolved','source-proof',{origin,reason:target.gap});return;}
   const assumptions:Record<string,Formula>=Object.create(null),nodes:ProofNode[]=[],derivedRules:Record<string,DerivedRule>=Object.create(null);
   const parameterOrigins=(n.parameters??[]).map(p=>this.graph.declarations.get(p)?.origin).filter((x):x is string=>!!x),genericCount=n.genericParameters?.length??0;
   const parameters=(n.parameters??[]).map(p=>this.term(p)).filter((p):p is VariableTerm=>p?.tag==='variable'),signature=this.staticResult.declarations.find(x=>x.origin===origin)?.type,genericParameters=signature?.tag==='callable'?signature.generics:[];
   const revision=this.parsed.find(x=>x.source===this.source(n))!.sourceSha256,scope=symbol!.scope.id,provenance=[origin,revision],signatureFacts=structuredClone(this.options.signatureFacts?.[origin]??[]);
   let context=this.proofContext(n,assumptions,derivedRules);
   const targetId=[...(n.children??[])].reverse().find(c=>c.kind==='reference')?.name;
   const finish=(status:MathematicalStatus,reason?:string,result?:ProofResult,failedPremise?:string):ProofSchema=>{
    if(result?.category==='engine-failure')throw new LocatedProofFailure(this.source(n),n,result.reason??'Source proof checker implementation failed');
    const schema:ProofSchema={origin,revision,scope,target:target.formula!,assumptions,signatureFacts,status,result,reason,parameterCount:n.parameters?.length??0,parameterOrigins,parameters,genericCount,genericParameters,node:n,nodes,targetId,context,derivedRules,provenance};
    this.proofs.set(origin,schema);this.log(n,'proof','F.2–F.4',status,'source-proof-kernel',{origin,formula:target.formula,assumptions:result?.usedAssumptions,trust:result?.usedTrust,signatureFacts,reason,...proofDiagnostic(result)},failedPremise);return schema;
   };
   const staticFailure=this.proofStaticFailure(n);if(staticFailure)return finish(staticFailure.status,staticFailure.reason);
   if(signatureFacts.some(f=>validateFormula(f))||this.decide(truth,signatureFacts).status==='contradictory')return finish('invalid','Proof admission premises are malformed or contradictory');
   if(parameterOrigins.length!==(n.parameters?.length??0)||parameters.length!==parameterOrigins.length||genericParameters.length!==genericCount)return finish('invalid','A proof parameter has no resolved declaration identity or descriptor');
   const assumptionItems=n.children?.find(c=>c.kind==='proof-assumptions')?.children??[],steps=(n.children??[]).filter(c=>c.kind==='evidence-step');
   for(const a of assumptionItems){const f=a.body?this.proofForm(a.body):undefined;if(!f?.formula||!a.name)return finish('unresolved',f?.gap??'Assumption formation failed');assumptions[a.name]=f.formula;nodes.push({id:a.name,rule:'assumption',conclusion:f.formula,premises:[],root:a.name});}
   const formed=new Set<string>(),formation=assumptionItems.map(a=>({name:a.name!,source:a.body!,need:a.body?this.requirements(a.body):{formulas:[],gaps:['Missing assumption proposition']}}));
   let changed=true;
   while(changed){changed=false;for(const item of formation){
    if(formed.has(item.name))continue;const premises=[...formed].map(label=>assumptions[label]),admissions=this.sourceCallAdmissions(item.source,{premises,signatureFacts});
    if(!item.need.gaps.length&&admissions.every(a=>a.status==='established')&&item.need.formulas.every(f=>this.decide(f,[...signatureFacts,...premises]).status==='established')){formed.add(item.name);changed=true;}
   }}
   if(formed.size!==assumptionItems.length)return finish('unresolved','Proof assumptions lack independently grounded proposition formation');
   const formationContext=[...signatureFacts,...Object.values(assumptions)];
   for(const proposition of [n.body,...steps.flatMap(step=>step.body?[step.body]:[])]){
    const need=this.requirements(proposition),decisions=need.formulas.map(f=>this.decide(f,formationContext)),admissions=this.sourceCallAdmissions(proposition,{premises:Object.values(assumptions),signatureFacts});
    if(need.gaps.length||decisions.some(d=>d.status!=='established')||admissions.some(a=>a.status!=='established'))return finish(decisions.some(d=>d.status==='refuted')||admissions.some(a=>a.status==='refuted'||a.status==='invalid')?'invalid':'unresolved',`Proof proposition formation: ${need.gaps.join('; ')||decisions.find(d=>d.status!=='established')?.reason||admissions.find(a=>a.status!=='established')?.reason||'required predicate use condition is unestablished'}`);
   }
   const sourceStatements=new Map<string,Formula>(Object.entries(assumptions));
   for(const step of steps){const f=step.body&&this.proofForm(step.body);if(!step.name||!f?.formula)return finish('unresolved',f?.gap??'Unformed evidence statement');sourceStatements.set(step.name,f.formula);}
   for(const step of steps){
    const conclusion=sourceStatements.get(step.name!)!,app=proofApplication(step),reference=app&&ref(app),selected=reference&&this.resolve(reference);
    if(!app||!reference||!selected)return finish('unresolved','Evidence step has no resolved rule application');
    const argumentAdmissions=this.sourceCallAdmissions(app,{premises:Object.values(assumptions),signatureFacts});
    if(argumentAdmissions.some(a=>a.status!=='established'))return finish(argumentAdmissions.some(a=>a.status==='refuted'||a.status==='invalid')?'invalid':'unresolved','Proof rule arguments have unestablished source signature admission premises');
    const rule=this.sourcePrimitive(selected);
    const arguments_=proofArgs(app).map(clean);
    if(!rule){
     const sourceProof=selected.node?(selected.category==='proof'?this.analyseProof(selected.node):selected.category==='external-evidence'?this.analyseExternalEvidence(selected.node):undefined):undefined;
     if(!sourceProof||sourceProof.status!=='established')return finish('unresolved',`Rule ${selected.origin} has no independently checked derivation`,undefined,selected.origin);
     const external=this.externalProves.get(selected.origin);if(external&&!external.consumerScopes.includes(scope))return finish('invalid','External evidence is outside its admitted consumer scope');
     const bindings=this.proofBindings(sourceProof,app);if(!bindings)return finish('invalid','Derived proof arguments do not match its declared parameter interface');
     let instance:DerivedRule;try{instance=this.instantiateProof(sourceProof,bindings);}catch(error){if(error instanceof SubstitutionError)return finish('invalid',error.message);if(error instanceof ProofInstantiationError)return finish('unresolved',error.message);throw error;}const key=`${selected.origin}@${step.name}`;
     const admission=this.proofAdmissionDecisions(instance.signatureFacts??[],formationContext,context);
     if(admission.some(d=>d.status!=='established'))return finish(admission.some(d=>d.status==='refuted')?'refuted':admission.some(d=>d.status==='contradictory')?'invalid':'unresolved','Instantiated proof admission premises are not independently established in the consuming proof');
     if(!this.proofStatementEqual(instance.conclusion,conclusion,context))return finish('invalid','Derived proof conclusion differs from its evidence statement');
     const premises:string[]=[];
     for(const premise of Object.values(instance.assumptions)){
      const choices=[...sourceStatements].filter(([label,formula])=>label!==step.name&&this.proofStatementEqual(premise,formula,context)).map(([label])=>label).sort();
      const chosen=choices.find(label=>Object.hasOwn(assumptions,label))??choices[0];
      if(!chosen)return finish('unresolved','Derived proof has an undischarged declared premise');premises.push(chosen);
     }
     derivedRules[key]=instance;nodes.push({id:step.name!,rule:'derived',conclusion,premises,root:null,data:{rule:key,substitutions:{}}});continue;
    }
    if(app.children?.some(c=>c.kind==='generic-suffix'&&(c.children?.length??0)>0))return finish('invalid','This primitive rule has no generic source parameter schema');
    const node:ProofNode={id:step.name!,rule,conclusion,premises:[],root:null,ruleReference:context.ruleOrigins?.[rule],provenance};
    const label=(i:number):string|undefined=>arguments_[i]?.kind==='reference'?arguments_[i].name:undefined;
    const labels=(indices:number[]):string[]|undefined=>{const result=indices.map(label);return result.every((x):x is string=>x!==undefined)?result:undefined;};
    const witness=(i:number)=>arguments_[i]?this.term(arguments_[i]):undefined;
    if(rule==='implies-intro'||rule==='not-intro'){
     if(arguments_.length!==2||!label(0)||!label(1))return finish('invalid','Introduction requires an exact assumption and evidence reference');node.premises=[label(1)!];node.discharges=[label(0)!];
    }else if(rule==='or-elim'){
     if(arguments_.length!==5||!labels([0,1,2,3,4]))return finish('invalid','Disjunction elimination requires exact source and branch references');node.premises=labels([0,2,4])!;node.discharges=labels([1,3])!;
    }else if(rule==='forall-elim'||rule==='exists-intro'){
     const term=witness(2);if(arguments_.length!==3||!labels([0,1])||!term)return finish('invalid','Quantified rule requires its evidence, domain membership and typed witness');node.premises=labels([0,1])!;node.data={witness:term};
    }else if(rule==='forall-intro'){
     const variable=witness(1);if(!label(0)||variable?.tag!=='variable'||arguments_.length<2||arguments_.length>3||arguments_.length===3&&!label(2))return finish('invalid','Universal introduction requires a scoped arbitrary variable and exact premise references');node.premises=[label(0)!];node.data={variable,...(label(2)?{membershipAssumption:label(2)}:{})};
    }else if(rule==='exists-elim'){
     const variable=witness(2);if(!labels([0,1,3])||variable?.tag!=='variable'||arguments_.length<4||arguments_.length>5||arguments_.length===5&&!label(4))return finish('invalid','Existential elimination requires a fresh typed witness and branch assumptions');node.premises=labels([0,1])!;node.data={variable,bodyAssumption:label(3),...(label(4)?{membershipAssumption:label(4)}:{})};
    }else if(rule==='eq-refl'){
     const term=witness(0);if(arguments_.length!==1||!term)return finish('invalid','Equality reflexivity requires one formed typed term');
     if(conclusion.tag!=='equal'||!termEqual(term,conclusion.first)||!termEqual(term,conclusion.second))return finish('invalid','Equality reflexivity target differs from its source term');
    }else {
     const refs=labels(arguments_.map((_,i)=>i));if(!refs)return finish('invalid','Proof rule argument is an expression, not an admissible evidence reference');node.premises=refs;
    }
    const supplied=this.options.ruleInstances?.[`${this.source(app)}:${app.span.start}`];
    if(supplied){
     if(!supplied.data||typeof supplied.data!=='object'||supplied.sourceDigest!==this.parsed.find(x=>x.source===this.source(app))?.sourceSha256||supplied.ruleOrigin!==selected.origin||validateFormula(supplied.conclusion)||!formulaEqual(supplied.conclusion,conclusion)||!this.proofStatementEqual(supplied.conclusion,conclusion,context))return finish('invalid','Typed rule instance is stale or names a different rule or conclusion');
     // An annotation cannot silently override (or conflict with) the
     // explicit source witness, eigenvariable or discharge label.
     for(const [key,value] of Object.entries(node.data??{})){
      if(!Object.hasOwn(supplied.data,key))continue;
      const annotation=supplied.data[key as keyof ProofData];
      if(typeof value==='string'?value!==annotation:validateTerm(annotation)||!termEqual(value as Term,annotation as Term))return finish('invalid','Typed rule data conflicts with its source argument');
     }
     node.data={...supplied.data,...node.data};
    }
    nodes.push(node);
   }
   if(!targetId)return finish('invalid','Proof declaration has no conclusion reference');
   context=this.proofContext(n,assumptions,derivedRules);
   const result=verifyProof(nodes,targetId,target.formula,context);
   return finish(result.status==='established'?'established':result.status==='invalid'?'invalid':'unresolved',result.reason,result);
  }finally{this.visitingProofs.delete(origin);}
 }
 private analyseExternalEvidence(n:SyntaxNode):ProofSchema|undefined {
  const s=this.graph.declarations.get(n),origin=s?.origin;
  if(!origin||!n.body){this.log(n,'proof','F.4','invalid','external-evidence-interface',{reason:'Missing provider declaration origin or conclusion'});return;}
  if(this.proofs.has(origin))return this.proofs.get(origin);
  const target=this.proofForm(n.body),manifest=this.options.externalEvidence?.[origin];
  if(!target.formula){this.log(n,'proof','F.4','unresolved','external-evidence-interface',{origin,reason:target.gap});return;}
  const revision=this.parsed.find(x=>x.source===this.source(n))!.sourceSha256,parameters=(n.parameters??[]).map(p=>this.term(p)).filter((p):p is VariableTerm=>p?.tag==='variable');
  const signature=this.staticResult.declarations.find(x=>x.origin===origin)?.type,genericParameters=signature?.tag==='callable'?signature.generics:[],assumptions:Record<string,Formula>=Object.create(null),derivedRules:Record<string,DerivedRule>={};
  let context=this.proofContext(n,assumptions),nodes:ProofNode[]=[],targetId='@external-evidence';
  // Source Logic and certificate authorities are separate. Retain an explicit
  // empty mapping for K.5.1 so a later consumer cannot relabel its kernel.
  context.ruleOrigins=manifest?.certificateSchema===TYPED_CERTIFICATE_SCHEMA?this.options.proofContexts?.[origin]?.ruleOrigins??{}:{};
  const provenance=[origin,revision,...(manifest?[`${manifest.providerEntry}@${manifest.revision}`,...manifest.provenance??[]]:[])],signatureFacts=structuredClone(this.options.signatureFacts?.[origin]??[]);
  const finish=(status:MathematicalStatus,reason?:string,result?:ProofResult):ProofSchema=>{
   if(result?.category==='engine-failure')throw new LocatedProofFailure(this.source(n),n,result.reason??'External evidence checker implementation failed');
   const schema:ProofSchema={origin,revision,scope:s.scope.id,target:target.formula!,assumptions,signatureFacts,status,result,reason,parameterCount:n.parameters?.length??0,parameterOrigins:parameters.map(p=>p.origin),parameters,genericCount:n.genericParameters?.length??0,genericParameters,node:n,nodes,targetId,context,derivedRules,provenance};
   this.proofs.set(origin,schema);if(manifest)this.externalProves.set(origin,{status,schema,consumerScopes:manifest.consumerScopes,providerEntry:manifest.providerEntry,revision:manifest.revision});
   this.log(n,'proof',manifest?.certificate?'F.4/F.9':'F.4',status,manifest?.certificate?'external-evidence-certificate':'external-evidence-trust-manifest',{origin,formula:target.formula,assumptions:result?.usedAssumptions,trust:result?.usedTrust,signatureFacts,reason,...proofDiagnostic(result)});return schema;
  };
  const staticFailure=this.proofStaticFailure(n);if(staticFailure)return finish(staticFailure.status,staticFailure.reason);
  if(signatureFacts.some(f=>validateFormula(f))||this.decide(truth,signatureFacts).status==='contradictory')return finish('invalid','External evidence admission premises are malformed or contradictory');
  if(!manifest)return finish('unresolved','No independently admitted provider/trust manifest for source external evidence');
  const assumptionItems=n.children?.find(c=>c.kind==='proof-assumptions')?.children??[];
  for(const a of assumptionItems){const formed=a.body&&this.proofForm(a.body);if(!a.name||!formed?.formula)return finish('unresolved','External evidence premise formation is unestablished');assumptions[a.name]=formed.formula;}
  const formed=new Set<string>();for(let changed=true;changed;){changed=false;for(const a of assumptionItems){
   if(formed.has(a.name!))continue;const premises=[...formed].map(label=>assumptions[label]),need=this.requirements(a.body!),admissions=this.sourceCallAdmissions(a.body!,{premises,signatureFacts});
   if(!need.gaps.length&&admissions.every(a=>a.status==='established')&&need.formulas.every(f=>this.decide(f,[...signatureFacts,...premises]).status==='established')){formed.add(a.name!);changed=true;}
  }}
  if(formed.size!==assumptionItems.length)return finish('unresolved','External assumptions lack independently grounded formation');
  const requirements=this.requirements(n.body),admissions=this.sourceCallAdmissions(n.body,{premises:Object.values(assumptions),signatureFacts});if(requirements.gaps.length||admissions.some(a=>a.status!=='established')||requirements.formulas.some(f=>this.decide(f,[...signatureFacts,...Object.values(assumptions)]).status!=='established'))return finish('unresolved','External evidence conclusion has unestablished formation requirements');
  const assumed=manifest.assumptions??{},parameterised=parameters.length>0||genericParameters.length>0;
  if(!manifest.providerEntry||!manifest.revision||manifest.providerEntry!==n.value||manifest.sourceScope!==s.scope.id||!formulaEqual(manifest.conclusion,target.formula)||!Array.isArray(manifest.consumerScopes)||!manifest.consumerScopes.length||manifest.consumerScopes.some(x=>typeof x!=='string'||!x)||manifest.declarationOrigin!==undefined&&manifest.declarationOrigin!==origin||manifest.sourceDigest!==undefined&&manifest.sourceDigest!==revision)return finish('invalid','Provider identity, exact revision, declaration, target or scope does not match the independent manifest');
  if(Object.keys(assumed).length!==Object.keys(assumptions).length||Object.entries(assumptions).some(([label,f])=>!Object.hasOwn(assumed,label)||!formulaEqual(assumed[label],f)))return finish('invalid','External evidence declared premise interface differs from its admitted schema');
  if(parameterised&&manifest.sourceDigest!==revision)return finish('invalid','Parameterized external evidence requires the exact declaring source digest');
  if((manifest.parameters??[]).length!==parameters.length||parameters.some((p,i)=>!termEqual(p,manifest.parameters![i]))||(manifest.genericParameters??[]).length!==genericParameters.length||genericParameters.some((p,i)=>{const actual=manifest.genericParameters![i];return actual.origin!==p.origin||kindKey(actual.kind)!==kindKey(p.kind);}))return finish('invalid','External evidence value or generic parameter schema differs from the independently admitted interface');
  if(manifest.certificate){
   const certificateTarget=manifest.certificateTarget??manifest.trustedRoot;if(!certificateTarget)return finish('invalid','A provider certificate requires an independent conclusion target identifier');
   const expected={profile:this.staticResult.profile,scope:s.scope.id,target:certificateTarget,conclusion:target.formula,assumptions,allowedRoots:context.allowedRoots,trusted:context.trusted};
   let verdict:CertificateOutcome;
   if(manifest.certificateSchema===TYPED_CERTIFICATE_SCHEMA){
    if(manifest.sourceDigest!==revision||!manifest.provenance?.length)return finish('invalid','Typed provider certificate requires independent source identity and provenance');
    const {scope:_scope,assumptions:_a,trusted:_t,allowedRoots:_r,...interfaces}=context;
    verdict=verifyTypedCertificate(manifest.certificate,{...expected,context:interfaces,provenance:new Set(manifest.provenance)});
   }else if(manifest.certificateSchema===undefined||manifest.certificateSchema===CERTIFICATE_SCHEMA)verdict=verifyCertificate(manifest.certificate,expected);
   else return finish('unresolved','Provider certificate schema is not supported by an admitted checker');
   if(verdict.status!=='established'||!verdict.derivation)return finish(verdict.status==='invalid'?'invalid':'unresolved',verdict.reason??'Provider certificate not admitted',verdict);
   nodes=verdict.derivation.nodes;targetId=verdict.derivation.target;return finish('established',undefined,verdict);
  }
  const root=manifest.trustedRoot;if(!root||!context.allowedRoots.has(root)||!Object.hasOwn(context.trusted,root)||!formulaEqual(context.trusted[root],target.formula))return finish('invalid','External trusted premise is not independently allowed at its exact statement');
  const genericOrigins=new Set(genericParameters.map(x=>x.origin)),typeParameters=new Set<string>();
  const collect=(type:TypeTerm)=>{if(termOrigins(type).some(o=>genericOrigins.has(o)))typeParameters.add(termKey(type));if(type.tag==='apply'){collect(type.head);type.arguments.forEach(collect);}else if(type.tag==='callable'){type.parameters.forEach(collect);collect(type.result);}};
  this.staticResult.expressions.forEach(x=>collect(x.type));this.staticResult.declarations.forEach(x=>collect(x.type));
  const admitted:TrustedSchema={origin:`${manifest.providerEntry}@${manifest.revision}`,revision:manifest.revision,scope:s.scope.id,consumerScopes:new Set([s.scope.id,...manifest.consumerScopes]),parameters,typeParameters:[...typeParameters],assumptions,conclusion:target.formula};
  context={...context,trustedSchemas:{...context.trustedSchemas,[root]:admitted}};
  nodes=[{id:targetId,rule:'trusted',conclusion:target.formula,premises:[],root,provenance}];
  const result=verifyProof(nodes,targetId,target.formula,context);return finish(result.status==='established'?'established':result.status==='invalid'?'invalid':'unresolved',result.reason,result);
 }
 private enclosingContract(n:SyntaxNode):MathematicalCheck|undefined {
  let scope=this.graph.nodeScopes.get(n);
  while(scope){
   const owner=scope.node;if(owner&&['fn','lambda','predicate','operation','operator-declaration','callable-descriptor'].includes(owner.kind)){
    const origin=this.graph.declarations.get(owner)?.origin??`local:${this.source(owner)}:${owner.span.start}`;return this.contracts.get(origin);
   }
   scope=scope.parent;
  }
 }
 private instantiatedSignatureFacts(definition:SyntaxNode,initial:Map<string,Form>):Formula[] {
  const origin=this.graph.declarations.get(definition)?.origin??`local:${this.source(definition)}:${definition.span.start}`,declared=this.contracts.get(origin)?.signatureFacts??this.options.signatureFacts?.[origin]??[];
  return this.instantiatedFormulas(declared,initial);
 }
 private instantiatedFormulas(declared:Formula[],initial:Map<string,Form>):Formula[] {
  if(!declared.length)return [];
  const values=new Map(initial);
  for(const origin of new Set(declared.flatMap(fact=>[...freeVariables(fact)]))){const value=values.get(origin);if(!value||value.term||value.formula)continue;
   const argument=value.argument?.application?resolveDemandApplication(value.argument,this.graph):value.argument;
   if(argument)values.set(origin,{...value,...this.termArgument(argument.node,this.boundValues(argument.bindings),new Set())});
   else if(value.nativeArgument)values.set(origin,{...value,...this.termArgument(value.nativeArgument.node,value.nativeArgument.values,new Set())});
   else if(value.nativeThunk){const result=value.nativeThunk();if(result?.status==='engine-failure')throw new Error(result.reason??'Signature argument observation failed');if(result?.status==='established'&&result.value)values.set(origin,{...value,...this.nativeForm(result.value,value.type)});}
  }
  const typeBindings=new Map([...values].flatMap(([key,value])=>value.type?[[key,value.type] as const]:[])),types=new Map<string,string>();
  const register=(type:TypeTerm)=>{types.set(termKey(type),termKey(substitute(type,typeBindings)));if(type.tag==='apply'){register(type.head);type.arguments.forEach(register);}else if(type.tag==='callable'){type.parameters.forEach(register);register(type.result);}};
  this.staticResult.declarations.forEach(declaration=>register(declaration.type));this.staticResult.expressions.forEach(expression=>register(expression.type));
  return declared.map(fact=>substituteProofFormula(fact,values,types));
 }
 /** Independent declaration premises remain static admission dependencies at a use. */
 private sourceCallAdmission(node:SyntaxNode,context?:SourceAdmissionContext):SourceAdmission|undefined {
  if(node.kind!=='call'||!node.children?.[0]||!Object.values(this.options.signatureFacts??{}).some(facts=>facts.length))return;
  const [callee,...args]=node.children;let callable=resolveDemandValue(callee,new Map(),this.graph),retainedValues=new Map<string,Form>();
  if(!callable||!['fn','predicate','lambda','operation','external','operator-declaration'].includes(callable.node.kind)){
   const value=this.nativeValue(callee);if(value?.status==='engine-failure')throw new Error(value.reason??'Callable source projection failed');
   const retained=value?.status==='established'?this.retainedSourceCallable(value.value):undefined;
   if(!retained)return;retainedValues=retained.values;callable={node:retained.definition,bindings:this.sourceBindings(retained.values)};
  }
  const origin=this.graph.declarations.get(callable.node)?.origin??`local:${this.source(callable.node)}:${callable.node.span.start}`,declared=this.contracts.get(origin)?.signatureFacts??this.options.signatureFacts?.[origin]??[];
  if(!declared.length)return;
  const bindings=bindDemandCall(callable,args,new Map(),this.graph,undefined,node);
  if(!bindings)return {origin,signatureFacts:declared,status:'unresolved',reason:'Source signature admission lacks exact checked argument bindings'};
  const values=new Map([...retainedValues,...this.boundValues(bindings)]);
  let signatureFacts:Formula[];try{signatureFacts=this.instantiatedSignatureFacts(callable.node,values);}catch(error){if(error instanceof SubstitutionError)return {origin,signatureFacts:declared,status:'invalid',reason:error.message};throw error;}
  const enclosing=this.enclosingContract(node),proof=[...this.proofs.values()].filter(schema=>schema.node&&this.source(schema.node)===this.source(node)&&schema.node.span.start<=node.span.start&&schema.node.span.end>=node.span.end).sort((a,b)=>a.node!.span.end-a.node!.span.start-(b.node!.span.end-b.node!.span.start))[0];
  const premises=context?.premises??(proof?.status==='established'?Object.values(proof.assumptions):enclosing?.status==='established'?enclosing.published??[]:[]),independent=context?.signatureFacts??proof?.signatureFacts??enclosing?.signatureFacts??[];
  const decision=this.decide({tag:'implies',left:all(premises),right:all(signatureFacts)},independent);
  return {origin,signatureFacts,status:decision.status==='established'?'established':decision.status==='refuted'?'refuted':decision.status==='contradictory'?'invalid':'unresolved',reason:decision.status==='established'?undefined:`Instantiated source signature admission premises are not established: ${decision.reason??decision.status}`};
 }
 private sourceCallAdmissions(node:SyntaxNode,context?:SourceAdmissionContext):SourceAdmission[] {
  const own=this.sourceCallAdmission(node,context);return [...(own?[own]:[]),...(node.children??[]).flatMap(child=>this.sourceCallAdmissions(child,context))];
 }
 private observationAvailability(equation:Demand,available=new Set<string>(),premises:Formula[]=[],values=new Map<string,Form>()):ReturnType<typeof assessObservation> {
  const evidence=[...premises];
  const canonicalCore=standardInterfaces().modules.find(module=>module.name==='Core')!,cores=this.environment.modules.filter(module=>module.name==='Core'),core=cores[0],lock=this.environment.lock?.Core;
  const coreAdmitted=cores.length===1&&core.origin===canonicalCore.origin&&core.revision===canonicalCore.revision&&interfaceDigest(core)===interfaceDigest(canonicalCore)&&lock?.origin===core.origin&&lock.revision===core.revision&&lock.sha256===interfaceDigest(core);
  const completeLiteral=(term:Term):boolean=>{
   if(!coreAdmitted)return false;
   if(term.tag==='rational')return term.type===`@${standardOrigin('Core','Rational')}`&&/^-?(?:0|[1-9]\d*)$/.test(term.numerator)&&/^[1-9]\d*$/.test(term.denominator);
   if(term.tag!=='literal')return false;
   if(term.type===`@${standardOrigin('Core','Boolean')}`)return typeof term.value==='boolean';
   if(typeof term.value!=='string')return false;
   if(term.type===`@${standardOrigin('Core','Text')}`||term.type===`@${standardOrigin('Core','Scalar')}`){const scalars=[...term.value];return !scalars.some(c=>c.codePointAt(0)!>=0xd800&&c.codePointAt(0)!<=0xdfff)&&(term.type!==`@${standardOrigin('Core','Scalar')}`||scalars.length===1);}
   if(!/^-?(?:0|[1-9]\d*)$/.test(term.value))return false;
   if(term.type===`@${standardOrigin('Core','Integer')}`)return true;
   if(term.type===`@${standardOrigin('Core','Natural')}`)return BigInt(term.value)>=0n;
   return term.type===`@${standardOrigin('Core','Byte')}`&&BigInt(term.value)>=0n&&BigInt(term.value)<=255n;
  };
  const collectFacts=(d:Demand)=>{
   if((d.tag==='forall'||d.tag==='exists')&&d.reference){const domain=this.enumeration(d.reference);if(domain?.complete&&domain.origin===d.reference.origin&&domain.revision===d.reference.revision&&domain.scope===d.reference.scope)available.add(`${d.reference.origin}@domain`);}
   if(d.tag==='observe'&&this.options.nativeValues?.[d.origin]&&d.site){
    const node=this.sourceNode(d.site.source,{start:d.site.start,end:d.site.end,line:1,column:0}),symbol=node&&this.resolve(node);
    if(node&&symbol?.origin===d.origin){const value=this.nativeValue(node);if(value?.status==='engine-failure')throw new Error(`Native observation implementation failed: ${value.reason}`);if(value?.status==='established')available.add(`${d.origin}@${d.observation}`);}
   }
   if(d.tag==='observe'&&d.term&&completeLiteral(d.term))available.add(`${d.origin}@${d.observation}`);
   if(d.tag==='observe'&&values.get(d.origin)?.native)available.add(d.origin+'@'+d.observation);
   if((d.tag==='condition'||d.tag==='guard')&&d.formula){const result=this.decide(d.formula,premises);if(result.status==='established')evidence.push(d.formula);else if(result.status==='refuted')evidence.push({tag:'not',arg:d.formula});}
   if(d.tag==='and'||d.tag==='or')d.items.forEach(collectFacts);else if(d.tag==='guard')collectFacts(d.body);
  };collectFacts(equation);
  return assessObservation(equation,available,{evidence,use:d=>{
   const site=d.protectedUse??d.site,node=site&&this.sourceNode(site.source,{start:site.start,end:site.end,line:1,column:0});
   const recursive=sourceRecursionDemand(this.recursion,d.origin,d.observation);
   if(recursive&&site){
    if(!d.relation||d.relation.revision!==recursive.relation.revision||d.relation.scope!==recursive.relation.scope)return {status:'unresolved',needs:['Recursive observation differs from the exact admitted source interpretation']};
    const read=this.recursiveDemandObservers.get(this.recursiveUseKey(d.origin,d.observation,d.arguments,site.source,site.start,site.end)),value=read?.();
    if(value?.status==='engine-failure')throw new Error(value.reason??'Recursive observation implementation failed');
    return value?.status==='established'?{status:'established',needs:[]}:value?.status==='refuted'?{status:'refuted',needs:[value.reason??'Recursive observation precondition is false']}:{status:'unresolved',needs:[value?.reason??'The certified recursive observation needs its exact actual argument observations']};
   }
   if(!node||typeof nativeInterfaceAuthority(d.origin,this.environment)==='string')return {status:'unresolved',needs:[demandUseKey(d)]};
   const value=this.nativeValue(node,values);if(value?.status==='engine-failure')throw new Error(`Native observation implementation failed: ${value.reason}`);
   return value?.status==='established'?{status:'established',needs:[]}:value?.status==='refuted'?{status:'refuted',needs:[value.reason??'Native observation precondition is false']}:{status:'unresolved',needs:[value?.reason??demandUseKey(d)]};
  },quantified:d=>{
   const reference=d.reference,variable=d.variable,domain=reference&&this.enumeration(reference);
   if(!reference||!variable||!domain?.complete)return {status:'unresolved',needs:['Quantified observation requires exact complete domain coverage']};
   const context=this.sourceRequirementDomains.get(reference);
   const outcomes=domain.values.map(value=>{
    const member=this.member(reference,value,context?.body);
    if(!member?.term)return {status:'unresolved' as const,needs:['A domain member does not have the quantified element descriptor']};
    const lexical=new Map([...context?.values??[],...values]);lexical.set(variable.origin,member);
    let instantiated:Demand;
    try{
     instantiated=context?this.instanceDemand(context,lexical):substituteDemand(d.body,new Map([[variable.origin,member.term]]));
    }catch(error){if(error instanceof SubstitutionError)return {status:'unresolved' as const,needs:[error.message]};throw error;}
    return this.observationAvailability(instantiated,new Set(available),premises,lexical);
   });
   if(outcomes.some(x=>x.status==='contradictory'))return {status:'contradictory',needs:outcomes.flatMap(x=>x.needs)};
   if(d.tag==='exists')return outcomes.some(x=>x.status==='established')?{status:'established',needs:[]}:outcomes.every(x=>x.status==='refuted')?{status:'refuted',needs:outcomes.length?outcomes.flatMap(x=>x.needs):['The admitted observation route domain is empty']}:{status:'unresolved',needs:outcomes.flatMap(x=>x.needs)};
   if(outcomes.some(x=>x.status==='refuted'))return {status:'refuted',needs:outcomes.flatMap(x=>x.needs)};
   return outcomes.every(x=>x.status==='established')?{status:'established',needs:[]}:{status:'unresolved',needs:outcomes.flatMap(x=>x.needs)};
  }});
 }
 private analyseCheck(n:SyntaxNode){
  const proposition=n.body??n.children?.[0];if(!proposition)return;
  if(this.graph.syntaxCauses(n).length&&!this.formationDefect(n)){
   this.log(n,'check','K.6/F.2','unresolved','source-proposition-formation',{reason:'Check formation depends on a damaged declaration'});
   return;
  }
  const f=this.form(proposition);
  if(f.nativeFailure?.status==='engine-failure')throw new Error(`Native interface implementation failed at ${this.source(proposition)}:${proposition.span.start}: ${f.nativeFailure.reason??'unknown failure'}`);
  if(!f.formula){this.log(n,'check','9.1–9.4',f.nativeFailure?.status==='refuted'?'refuted':'unresolved',f.nativeFailure?'native-interface-check':'source-proposition-check',{reason:f.gap});return;}
  const enclosing=this.enclosingContract(n),context=enclosing?.status==='established'?enclosing.published??[]:[];
  const decideConditional=(proposition:Formula)=>enclosing?.status==='established'?this.decide({tag:'implies',left:all(context),right:proposition},this.options.signatureFacts?.[enclosing.origin!]??[]):this.decide(proposition);
  const denied=this.invokedSourceDeclarations(proposition).map(x=>this.graph.declarations.get(x)?.origin).filter((x):x is string=>!!x&&this.contracts.get(x)?.status!=='established');
  if(denied.length){this.log(n,'check','D.5/F.6','unresolved','source-contract-admission',{formula:f.formula,reason:`Unchecked called definition contracts: ${denied.join(', ')}`});return;}
  const admissions=this.sourceCallAdmissions(proposition);
  if(admissions.some(admission=>admission.status!=='established')){this.log(n,'check','D.3/D.5/F.6',admissions.some(admission=>admission.status==='invalid')?'invalid':admissions.some(admission=>admission.status==='refuted')?'refuted':'unresolved','source-signature-admission',{formula:f.formula,signatureFacts:admissions.flatMap(admission=>admission.signatureFacts),reason:admissions.filter(admission=>admission.status!=='established').map(admission=>admission.reason).join('; ')});return;}
  const conditions=this.requirements(proposition),required=conditions.formulas.map(decideConditional);
  if(conditions.gaps.length||required.some(p=>p.status!=='established')){
   const status=required.some(p=>p.status==='contradictory')?'contradictory':required.some(p=>p.status==='refuted')?'refuted':'unresolved';
   this.log(n,'check','D.4/F.6',status,'source-obligation-discharge',{formula:f.formula,requirements:conditions.formulas,reason:[...conditions.gaps,...required.filter(x=>x.status!=='established').map(x=>x.reason??x.status)].join('; ')});return;
  }
  const application=proofApplication(n);
  if(application){
   const staticFailure=this.proofStaticFailure(application);if(staticFailure){this.log(n,'check','F.2/F.5',staticFailure.status,'source-proof-application',{formula:f.formula,reason:staticFailure.reason});return;}
   const target=ref(application),s=target?this.resolve(target):undefined,proof=s&&this.proofs.get(s.origin),external=s&&this.externalProves.get(s.origin);
   // A native result can be true even if the original equality or its
   // operands have a scope outside the consumer's admitted interpretation.
   const primitive=s&&this.sourcePrimitive(s),statement=this.proofForm(proposition).formula??f.formula;
   if(primitive&&s){
    const proofContext=this.proofContext(n,{});
    const node=this.primitiveCheck(application,s,primitive,statement,proofContext);
    if(typeof node==='string'){this.log(n,'check','F.3','invalid','source-primitive-proof',{formula:statement,reason:node,proofCategory:'invalidity'});return;}
    const result=verifyProof([node],node.id,statement,proofContext);
    if(result.category==='engine-failure')throw new LocatedProofFailure(this.source(n),n,result.reason??'Primitive proof checker implementation failed');
    this.log(n,'check','F.3',result.status,'source-primitive-proof',{formula:statement,reason:result.reason,trust:result.usedTrust,...proofDiagnostic(result)});return;
   }
   if(external){
    if(!external.consumerScopes.includes(this.graph.nodeScopes.get(n)?.id??'')){
     this.log(n,'check','F.4–F.5','invalid','external-evidence-use',{formula:statement,reason:'External evidence is outside its independently admitted consumer scope'});return;
    }
   }
   if(!proof||proof.status!=='established'){this.log(n,'check','F.2–F.5','unresolved','source-proof-application',{formula:statement,reason:'Referenced proof has no admitted derivation'},s?.origin);return;}
   const bindings=this.proofBindings(proof,application);
   if(!bindings){this.log(n,'check','F.5','invalid','source-proof-application',{formula:statement,reason:'Proof argument types, arity or generic instantiation do not meet its declared interface'});return;}
   let instance:DerivedRule;
   try{instance=this.instantiateProof(proof,bindings);}catch(error){if(error instanceof SubstitutionError||error instanceof ProofInstantiationError){this.log(n,'check','F.5',error instanceof SubstitutionError?'invalid':'unresolved','source-proof-application',{formula:statement,reason:error.message});return;}throw error;}
   const proofContext=this.proofContext(n,instance.assumptions,instance.derivedRules);
   const consumerPremises=[...context,...(enclosing?.status==='established'?enclosing.signatureFacts??[]:[])],admission=this.proofAdmissionDecisions(instance.signatureFacts??[],consumerPremises,proofContext);
   if(admission.some(d=>d.status!=='established')){this.log(n,'check','F.5',admission.some(d=>d.status==='refuted')?'refuted':admission.some(d=>d.status==='contradictory')?'contradictory':'unresolved','source-proof-applicability',{formula:statement,signatureFacts:instance.signatureFacts,reason:'Instantiated proof admission premises are not independently established in the consuming context'});return;}
   if(!this.proofStatementEqual(instance.conclusion,statement,proofContext)){this.log(n,'check','F.2','invalid','source-proof-application',{formula:statement,reason:'Instantiated source proof does not establish the exact requested proposition'});return;}
   const conditional=context.map(f=>normaliseProofFormula(f,proofContext.booleanValues,proofContext.nativeConsumer));
   const localWitnesses=this.localProofWitnesses(n),dependencies=Object.keys(instance.assumptions).sort(),unproved=dependencies.filter(label=>{const support=this.localProofGround(instance.assumptions[label],localWitnesses,conditional);if(!support)return true;for(const witness of support)this.retainLocalProof(witness,instance.assumptions[label]);return false;});
   if(unproved.length){this.log(n,'check','F.5','unresolved','source-proof-application',{formula:statement,reason:`Conditional premises not established: ${unproved.join(', ')}`});return;}
   const replay=verifyProof(instance.nodes,instance.target,statement,proofContext);
   if(replay.category==='engine-failure')throw new LocatedProofFailure(this.source(n),n,replay.reason??'Source proof replay implementation failed');
   if(replay.status!=='established'){this.log(n,'check','F.3/F.5',replay.status==='invalid'?'invalid':'unresolved','source-proof-application',{formula:statement,reason:replay.reason,trust:replay.usedTrust,...proofDiagnostic(replay)});return;}
   for(const witness of this.localProofWitnesses(n))if(formulaEqual(witness.evidence.formula,statement))this.retainLocalProof(witness);
   this.log(n,'check','9.1/F.5','established',external?'external-evidence-use':'verified-source-proof',{origin:s!.origin,formula:statement,assumptions:replay.usedAssumptions,trust:replay.usedTrust,signatureFacts:instance.signatureFacts,requirements:Object.values(instance.assumptions)});return;
  }
  const observation=this.demand(proposition),available=new Set<string>();
  const finiteDomains=(x:SyntaxNode)=>{
   if(x.kind==='quantifier'){
    const domain=x.children?.[1],reference=domain&&this.domain(domain),data=reference&&this.enumeration(reference);
    if(reference&&data?.complete&&data.origin===reference.origin&&data.scope===reference.scope&&data.revision===reference.revision)available.add(`${reference.origin}@domain`);
   }
   for(const child of x.children??[])finiteDomains(child);
  };finiteDomains(proposition);
  if(enclosing?.status==='established'){
   const collect=(d:Demand)=>{if(d.tag==='observe')available.add(`${d.origin}@${d.observation}`);if(d.tag==='and'||d.tag==='or')d.items.forEach(collect);else if(d.tag==='guard'||d.tag==='forall'||d.tag==='exists')collect(d.body);};collect(observation.equation);
  }
  const availability=enclosing?.status==='established'&&observation.status==='complete'?{status:'established' as const,needs:[]}:this.observationAvailability(observation.equation,available,context);
  if(availability.status!=='established'){this.log(n,'check','D.4.4',availability.status,'observation-demand-discharge',{formula:f.formula,observation,reason:availability.needs.join('; ')});return;}
  const result=decideConditional(f.formula);
  this.log(n,'check','9.1/F.3',result.status==='contradictory'?'contradictory':resultStatus(result),enclosing?'conditional-source-check':'admitted-classical-evidence',{formula:f.formula,requirements:context,reason:result.reason});
 }
 private sourceNode(source:string,span:SourceSpan):SyntaxNode|undefined {
  for(const node of this.graph.nodeScopes.keys())if(this.source(node)===source&&node.span.start===span.start&&node.span.end===span.end)return node;
 }
 private occurrences(equation:Demand,fallback:SyntaxNode):RequirementOccurrence[] {
  const result:RequirementOccurrence[]=[];
  type Family=NonNullable<RequirementOccurrence['quantifiers']>;
  const visit=(d:Demand,guard?:Formula,families:Family=[],quantified=false)=>{
   if(d.tag==='condition'||d.tag==='use'){
    const raw=d.tag==='condition'?d.formula:d.requirement??({tag:'atom',origin:demandUseKey(d)} as Formula);
    const proposition=raw&&families.reduceRight<Formula>((body,family)=>({tag:family.kind,binder:family.binder,domain:family.domain,body}),raw);
    if(proposition){const site=d.site,source=site?.source??this.source(fallback),node=site?this.sourceNode(source,{...fallback.span,start:site.start,end:site.end}):fallback,span=node?.span??fallback.span;
     const domains:DomainReference[]=[];const inspect=(f:Formula)=>{if(f.tag==='forall'||f.tag==='exists'){domains.push(f.domain);inspect(f.body);}else if(f.tag==='member')domains.push(f.domain);else if(f.tag==='not')inspect(f.arg);else if('left' in f){inspect(f.left);inspect(f.right);}};inspect(proposition);
     const protectedSite=d.protectedUse,protectedNode=protectedSite&&this.sourceNode(protectedSite.source,{...fallback.span,start:protectedSite.start,end:protectedSite.end});
     const governing=d.tag==='condition'?d.governing:undefined;
     result.push({proposition,role:governing?.role??(d.tag==='condition'?d.role:'invocation'),classification:'static-required',source,span,scope:site?.scope??this.graph.nodeScopes.get(fallback)!.id,guard,domains,references:[...atomsOf(proposition)].sort(),protectedUse:protectedSite?{source:protectedSite.source,span:protectedNode?.span??{...fallback.span,start:protectedSite.start,end:protectedSite.end}}:{source,span},rule:governing?.clause??(d.tag==='use'?'D.4/D.6.1':'D.3/D.4/F.6'),...(governing?{governing}:{}),...(quantified?{quantified:true,quantifiers:families}:{})});
    }
   }
   if(d.tag==='and'||d.tag==='or')d.items.forEach(x=>visit(x,guard,families,quantified));
   else if(d.tag==='guard'){const condition=d.formula??{tag:'atom',origin:d.condition};const active=d.when?condition:{tag:'not' as const,arg:condition};visit(d.body,guard?{tag:'and',left:guard,right:active}:active,families,quantified);}
   else if(d.tag==='forall'||d.tag==='exists')visit(d.body,guard,d.variable&&d.reference?[...families,{kind:d.tag,binder:d.variable,domain:d.reference}]:families,true);
  };visit(equation);return result;
 }
 private callableView(o:StaticObligation):ObligationResolution {
  const target=o.target as {actualType?:TypeTerm;viewType?:TypeTerm},actual=target.actualType,view=target.viewType,node=this.sourceNode(o.source,o.span);
  if(!node||actual?.tag!=='callable'||view?.tag!=='callable')return {...o,status:'unresolved',reason:'Callable view lacks resolved source and descriptor identities'};
  const viewReference=view.contracts.find(c=>c.mode==='complete'),viewNode=viewReference?[...this.graph.nodeScopes.keys()].find(n=>n.kind==='callable-descriptor'&&n.contract?.span.start===viewReference.start&&this.source(n)===viewReference.source):undefined;
  if(!viewNode)return {...o,status:'unresolved',reason:'Callable view needs its independently formed source descriptor'};
  const viewContract=this.contracts.get(`local:${this.source(viewNode)}:${viewNode.span.start}`);
  if(viewContract?.status!=='established')return {...o,status:'unresolved',reason:'Callable descriptor clauses lack independently grounded formation'};
  const enclosing=this.enclosingContract(node),callerConditions=enclosing?.status==='established'?enclosing.published??[]:[],signatureFacts=enclosing?.status==='established'?enclosing.signatureFacts??[]:[];
  const nativeLeaf=(resolved:DemandArgument,guard?:Formula):ObligationResolution=>{
   const selected=resolved.node.kind==='reference'?this.resolve(resolved.node):undefined,authority=selected&&nativeInterfaceAuthority(selected.origin,this.environment),constructor=selected?.category==='constructor'&&selected.owner;
   const native=authority&&typeof authority==='object'?authority:undefined;
   if(!selected||!constructor&&(!native||native.binding.type?.tag!=='callable'))return {...o,status:'unresolved',reason:'Callable view needs the retained actual source or an admitted public observation interface'};
   const revision=constructor?(this.parsed.find(source=>source.source===selected.source)?.sourceSha256??this.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===constructor)||module.opaqueTypes?.some(binding=>binding.origin===constructor))?.revision):native!.module.revision;
   if(!revision)return {...o,status:'unresolved',reason:'Callable constructor view has no exact owner revision'};
   const sourceScope=this.graph.nodeScopes.get(node)!,parameterScope=this.graph.nodeScopes.get(viewNode)!,values=this.boundValues(resolved.bindings);
   // These are derivation binders for the view's universal argument positions.
   // The isolated graph gives the existing native demand analyser typed formal
   // arguments without adding declarations to the programme or invoking it.
   const graph=Object.assign(Object.create(Object.getPrototypeOf(this.graph)),this.graph,{nodeScopes:new Map(this.graph.nodeScopes),declarations:new Map(this.graph.declarations),symbols:new Map(this.graph.symbols),references:new Map(this.graph.references),callSubstitutions:new WeakMap()}) as BindingGraph;
   const terms=new Map<SyntaxNode,VariableTerm>(),descriptors=new Map<SyntaxNode,TypeTerm>();
   const parameters=actual.parameters.map((type,index)=>{
    const declared=viewNode.parameters?.[index],retained=declared&&this.graph.declarations.get(declared),origin=retained?.origin??`${viewReference!.origin}/argument:${index}`;
    const parameter:SyntaxNode={kind:'parameter',name:retained?.name??`argument${index}`,span:viewNode.span};
    const symbol={origin,name:parameter.name!,category:'parameter',source:this.source(viewNode),scope:parameterScope,node:parameter};
    graph.nodeScopes.set(parameter,parameterScope);graph.declarations.set(parameter,symbol);graph.symbols.set(origin,symbol);
    const term:VariableTerm={tag:'variable',origin,type:termKey(type),scope:parameterScope.id};terms.set(parameter,term);descriptors.set(parameter,type);
    if(retained)values.set(retained.origin,{term,...(term.type===`@${this.environment.literals?.boolean}`?{formula:{tag:'predicate' as const,origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}}:{})});
    return parameter;
   });
   const call:SyntaxNode={kind:'call',children:[resolved.node,...parameters],span:node.span};graph.nodeScopes.set(call,sourceScope);
   const typeBindings=new Map([...resolved.bindings].flatMap(([origin,value])=>value.type?[[origin,value.type] as const]:[]));graph.callSubstitutions.set(call,typeBindings);
   const base=this.demandOptions(resolved.bindings),demand=observationDemand(call,graph,'complete',standardDemandProviders(this.environment),{...base,
    term:(input,bindings)=>terms.get(input)??base.term?.(input,bindings),descriptor:(input,bindings)=>descriptors.get(input)??base.descriptor?.(input,bindings),
    nativeRequirement:()=>undefined,nativeRoleRequirement:()=>undefined,
   });
   const requirements=demandRequirements(demand.equation),conditions=(viewNode.contract?.children??[]).map(clause=>this.form(clause,values));
   if(demand.status!=='complete'||requirements.gaps.length||conditions.some(condition=>!condition.formula))return {...o,status:'unresolved',reason:'The native callable view retains unresolved observation or condition interpretation'};
   const scope=constructor?selected.scope.id:`interface:${native!.module.origin}@${native!.module.revision}`,origin=selected.origin,mechanism=constructor?'constructor-callable-view':'native-callable-view';
   const observation:CallableObservationContract={scope,category:actual.category,captures:[],identities:[origin],resources:[],observations:[{name:'complete',relation:{origin:`${origin}:result`,revision,scope},completion:{origin:`${origin}:completion`,revision,scope},demand:demand.equation}]};
   const antecedent=[...callerConditions,...(guard?[guard]:[]),...conditions.map(condition=>condition.formula!)];
   let decision=checkCallableView(antecedent,requirements.formulas,{view:observation,actual:observation},signatureFacts,{maxAtoms:this.options.maxAtoms??16});
   if(decision.preconditions.status==='unresolved'&&decision.observation==='preserved'){
    const preconditions=this.decide({tag:'implies',left:all(antecedent),right:all(requirements.formulas)},signatureFacts);decision={...decision,preconditions,status:preconditions.status,reason:preconditions.reason};
   }
   this.log(node,'view','D.4.4/D.6.2',decision.status,mechanism,{origin,published:conditions.map(condition=>condition.formula!),requirements:requirements.formulas,assumptions:[...callerConditions,...(guard?[guard]:[])].map(formulaKey),signatureFacts,observation:demand,reason:decision.reason});
   return {...o,status:decision.status==='established'?'established':decision.status==='unresolved'?'unresolved':'invalid',mechanism,reason:decision.reason};
  };
  const leaf=(resolved:DemandArgument,guard?:Formula):ObligationResolution=>{
  const reference=resolved.node.kind==='reference'?this.resolve(resolved.node):undefined,actualNode=reference?.node?.kind==='external'?reference.node:resolved.node,actualOrigin=this.graph.declarations.get(actualNode)?.origin??`local:${this.source(actualNode)}:${actualNode.span.start}`;
  const actualContract=this.contracts.get(actualOrigin);
  if(!actualNode.body&&actualNode.kind!=='external'||!actualContract)return nativeLeaf(resolved,guard);
  // The actual callable is its resolved declaration together with its retained
  // lexical and generic bindings, including bindings carried through returns.
  const lexical=this.boundValues(resolved!.bindings),typeBindings=new Map([...lexical].flatMap(([origin,value])=>value.type?[[origin,value.type] as const]:[])),types=new Map<string,string>();
  const registerType=(type:TypeTerm)=>{types.set(termKey(type),termKey(substitute(type,typeBindings)));if(type.tag==='apply'){registerType(type.head);type.arguments.forEach(registerType);}else if(type.tag==='callable'){type.parameters.forEach(registerType);registerType(type.result);}};
  for(const declaration of this.staticResult.declarations)registerType(declaration.type);for(const expression of this.staticResult.expressions)registerType(expression.type);
  const actualParameters=actualNode.parameters??[],viewParameters=viewNode.parameters??[],bindings=new Map(lexical);
  for(let i=0;i<viewParameters.length;i++){
   const expected=this.graph.declarations.get(viewParameters[i]),offered=actualParameters[i]&&this.graph.declarations.get(actualParameters[i]);
   if(expected&&offered){const term:Term={tag:'variable',origin:offered.origin,type:termKey(actual.parameters[i]),scope:offered.scope.id};bindings.set(expected.origin,{term,formula:{tag:'predicate',origin:'pollyaxis:Boolean-value',revision:this.staticResult.profile,scope:'pollyaxis:Core',args:[term]}});}
  }
  const conditions=(viewNode.contract?.children??[]).map(c=>this.form(c,bindings));
  if(conditions.some(c=>!c.formula)||actualContract.status!=='established')return {...o,status:'unresolved',reason:'Callable view or actual caller conditions are not formed'};
  const applicability=actualOrigin?this.applicabilityFormation.get(actualOrigin):undefined;
  if(applicability&&applicability.status!=='established')return {...o,status:applicability.status==='invalid'?'invalid':'unresolved',reason:'Operator applicability has no independently formed callable interface'};
  const context=this.proofContext(node,{}),actualConditions=[...(applicability?.conditions??[]),...(actualContract.published??[])].map(condition=>normaliseProofFormula(substituteProofFormula(condition,lexical,types),context.booleanValues,context.nativeConsumer));
  const demand=this.demand(actualNode.body??actualNode,'complete',resolved!.bindings),origin=actualOrigin!,scope=this.graph.nodeScopes.get(actualNode)!.id,revision=this.parsed.find(p=>p.source===this.source(actualNode))!.sourceSha256;
  const captures=this.staticResult.obligations.filter(x=>x.role==='capture-validity'&&x.source===this.source(actualNode)&&x.span.start===actualNode.span.start).flatMap(x=>(x.target as {origins?:string[]}).origins??[]);
  const observation:CallableObservationContract={scope,category:actual.category,captures,identities:[origin],resources:[],observations:[{name:'complete',relation:{origin:`${origin}:result`,revision,scope},completion:{origin:`${origin}:completion`,revision,scope},demand:demand.equation}]};
  // Only the enclosing callable's admitted invocation boundary supplies premises.
  // Its retained caller condition still protects creation and later exported use.
  const normalise=(proposition:Formula)=>normaliseProofFormula(proposition,context.booleanValues,context.nativeConsumer);
  // Written caller conditions restrict the invocation domain, which may be
  // empty. They do not assert contradictory applicable evidence as background.
  const antecedent=[...callerConditions,...(guard?[guard]:[]),...conditions.map(c=>c.formula!)].map(normalise),premises=signatureFacts.map(normalise);
  let decision=checkCallableView(antecedent,actualConditions,{view:observation,actual:observation},premises,{maxAtoms:this.options.maxAtoms??16});
  if(decision.preconditions.status==='unresolved'&&decision.observation==='preserved'){
   const preconditions=this.decide({tag:'implies',left:all(antecedent),right:all(actualConditions)},premises);
   decision={...decision,preconditions,status:preconditions.status,reason:preconditions.reason};
  }
  this.log(node,'view','D.6.2',decision.status,'source-callable-view',{origin,published:conditions.map(c=>c.formula!),requirements:actualConditions,assumptions:[...callerConditions,...(guard?[guard]:[])].map(formulaKey),signatureFacts,observation:demand,reason:decision.reason});
  return {...o,status:decision.status==='established'?'established':decision.status==='unresolved'?'unresolved':'invalid',mechanism:'source-callable-view',reason:decision.reason};
  };
  const combine=(results:ObligationResolution[]):ObligationResolution=>{
   const failed=results.filter(result=>result.status!=='established');
   return failed.length?{...o,status:failed.some(result=>result.status==='invalid')?'invalid':'unresolved',mechanism:'source-callable-view',reason:[...new Set(failed.map(result=>result.reason??'A guarded callable view is unresolved'))].join('; ')}:{...o,status:'established',mechanism:'source-callable-view'};
  };
  const visit=(input:SyntaxNode,bindings:DemandBindings,guard?:Formula,active=new Set<SyntaxNode>()):ObligationResolution=>{
   const resolved=resolveDemandValue(input,bindings,this.graph);
   if(!resolved||active.has(resolved.node))return {...o,status:'unresolved',reason:'Callable family requires its retained recursive interpretation'};
   const selected=resolved.node,lexical=resolved.bindings,next=new Set(active).add(selected),values=this.boundValues(lexical);
   const guarded=(condition:Formula):Formula=>guard?{tag:'and',left:guard,right:condition}:condition;
   if(selected.kind==='if'){
    const [condition,yes,no]=selected.children??[],formed=condition&&this.form(condition,values);
    if(!condition||!yes||!no||!formed?.formula)return {...o,status:'unresolved',reason:'Callable conditional has no formed Boolean observation'};
    // Checking both guarded possibilities preserves the original selection. It
    // neither executes the guard nor removes its creation observation demand.
    const creation=this.demand(selected,'callable',lexical);
    if(creation.status!=='complete')return {...o,status:'unresolved',reason:'Callable conditional retains unresolved formation or observation requirements'};
    const outcomes:ObligationResolution[]=[];
    if(formed.formula.tag!=='false')outcomes.push(visit(yes,lexical,guarded(formed.formula),next));
    if(formed.formula.tag!=='true')outcomes.push(visit(no,lexical,guarded({tag:'not',arg:formed.formula}),next));
    return combine(outcomes);
   }
   if(selected.kind==='match'){
    const [subject,...arms]=selected.children??[],term=subject&&this.term(subject,values);
    if(!subject||!term||!arms.length)return {...o,status:'unresolved',reason:'Callable match lacks its exact typed constructor observation'};
    const creation=this.demand(selected,'callable',lexical);
    if(creation.status!=='complete')return {...o,status:'unresolved',reason:'Callable match retains unresolved formation or observation requirements'};
    const tags=arms.flatMap(arm=>{const reference=arm.category==='else'?undefined:arm.children?.find(child=>child.kind==='reference'),symbol=reference&&this.resolve(reference);return symbol?.category==='constructor'?[symbol.origin]:[];});
    return combine(arms.map(arm=>{
     const reference=arm.category==='else'?undefined:arm.children?.find(child=>child.kind==='reference'),constructor=reference&&this.resolve(reference),body=arm.children?.at(-1);
     if(!body)return {...o,status:'unresolved',reason:'Callable match arm has no result'};
     const propositions=(constructor?[constructor.origin]:tags).map(origin=>constructorObservationFormula(term,origin,this.graph));
     if(propositions.some(proposition=>!proposition))return {...o,status:'unresolved',reason:'Callable match guard has no admitted constructor interpretation'};
     const explicit=(propositions as Formula[]).reduce<Formula>((left,right)=>left.tag==='false'?right:{tag:'or',left,right},falsity),condition=constructor?explicit:{tag:'not' as const,arg:explicit};
     const local=new Map(lexical);
     for(const [index,parameter] of (arm.children?.find(child=>child.kind==='pattern-bindings')?.children??[]).entries()){
      const symbol=this.graph.declarations.get(parameter);if(symbol&&constructor)local.set(symbol.origin,{node:subject,bindings:lexical,projection:{constructor:constructor.origin,index}});
     }
     return visit(body,local,guarded(condition),next);
    }));
   }
   return leaf(resolved,guard);
  };
  // The static checker can emit a view obligation for an individual arm as
  // well as its containing value. Recover that arm's actual activation guard.
  // Source containment supplies provenance, not an execution order.
  const contains=(parent:SyntaxNode,child:SyntaxNode)=>this.source(parent)===this.source(child)&&parent.span.start<=child.span.start&&parent.span.end>=child.span.end;
  const enclosingChoices=[...this.graph.nodeScopes.keys()].filter(candidate=>candidate!==node&&['if','match'].includes(candidate.kind)&&contains(candidate,node)).sort((left,right)=>(right.span.end-right.span.start)-(left.span.end-left.span.start));
  let activation:Formula|undefined;let lexical:DemandBindings=new Map();
  const addGuard=(condition:Formula)=>{activation=activation?{tag:'and',left:activation,right:condition}:condition;};
  for(const choice of enclosingChoices){
   const values=this.boundValues(lexical);
   if(choice.kind==='if'){
    const [condition,yes,no]=choice.children??[],branch=yes&&contains(yes,node)?true:no&&contains(no,node)?false:undefined;
    if(branch===undefined)continue;
    const formed=condition&&this.form(condition,values);if(!formed?.formula)return {...o,status:'unresolved',reason:'The callable view activation has no formed Boolean guard'};
    addGuard(branch?formed.formula:{tag:'not',arg:formed.formula});
   }else {
    const [subject,...arms]=choice.children??[],selected=arms.find(arm=>{const result=arm.children?.at(-1);return !!result&&contains(result,node);});
    if(!subject||!selected)continue;
    const term=this.term(subject,values),reference=selected.category==='else'?undefined:selected.children?.find(child=>child.kind==='reference'),constructor=reference&&this.resolve(reference);
    if(!term)return {...o,status:'unresolved',reason:'The callable view activation has no typed constructor subject'};
    const tags=constructor?[constructor.origin]:arms.flatMap(arm=>{const ref=arm.category==='else'?undefined:arm.children?.find(child=>child.kind==='reference'),symbol=ref&&this.resolve(ref);return symbol?.category==='constructor'?[symbol.origin]:[];});
    const propositions=tags.map(origin=>constructorObservationFormula(term,origin,this.graph));if(propositions.some(proposition=>!proposition))return {...o,status:'unresolved',reason:'The callable view activation has no admitted constructor guard'};
    const explicit=(propositions as Formula[]).reduce<Formula>((left,right)=>left.tag==='false'?right:{tag:'or',left,right},falsity);addGuard(constructor?explicit:{tag:'not',arg:explicit});
    const local=new Map(lexical);
    for(const [index,parameter] of (selected.children?.find(child=>child.kind==='pattern-bindings')?.children??[]).entries()){
     const symbol=this.graph.declarations.get(parameter);if(symbol&&constructor)local.set(symbol.origin,{node:subject,bindings:lexical,projection:{constructor:constructor.origin,index}});
    }
    lexical=local;
   }
  }
  return visit(node,lexical,activation);
 }
 private retainedCallables(declaration:SyntaxNode):RetainedCallableInterface[] {
  const entries:RetainedCallableInterface[]=[];
  if(['proof','external-evidence'].includes(declaration.kind))return entries;
  const containsCallable=(type:TypeTerm,seen=new Set<string>()):boolean=>{
   if(type.tag==='callable')return true;const key=termKey(type);if(seen.has(key))return false;const next=new Set(seen).add(key);
   if(type.tag==='apply'&&type.arguments.some(t=>containsCallable(t,next)))return true;
   const head=type.tag==='apply'?type.head:type,origin=head.tag==='atom'?head.origin:undefined;if(!origin)return false;
   const definition=this.staticResult.declarations.find(d=>d.origin===origin),parameters=definition?.generics??[],bindings=new Map(parameters.flatMap((p,i)=>type.tag==='apply'&&type.arguments[i]?[[p.origin,type.arguments[i]] as const]:[]));
   return [...this.graph.members.get(origin)?.values()??[]].some(member=>{const t=this.staticResult.declarations.find(d=>d.origin===member.origin)?.type??member.external?.type;return !!t&&(member.category==='constructor'&&t.tag==='callable'?t.parameters.some(parameter=>containsCallable(substitute(parameter,bindings),next)):containsCallable(substitute(t,bindings),next));});
  };
  const family=(node:SyntaxNode,bindings:DemandBindings,path:string[],type:TypeTerm,values:Map<string,Form>,guard:Formula|undefined,reason:string)=>{
   const scope=this.graph.nodeScopes.get(node)?.id??this.source(node),observations=this.demand(node,'complete',bindings);
   entries.push({path,origin:`retained-family:${this.source(node)}:${node.span.start}`,scope,revision:this.parsed.find(p=>p.source===this.source(node))!.sourceSha256,status:'unresolved',type,parameters:[],mode:'inferred',callerConditions:demandRequirements(observations.equation).formulas,signatureFacts:[],occurrences:this.occurrences(observations.equation,node),observations,captures:[...values].filter(([,value])=>value.term).map(([origin,value])=>({origin,value:value.term})),guard,family:{source:{id:this.source(node),span:node.span},expression:demandTerm(node,bindings,this.graph),term:this.term(node,values),reason}});
  };
  const visitNative=(value:NativeValue,node:SyntaxNode,bindings:DemandBindings,path:string[],active:Set<SyntaxNode>,type:TypeTerm,values:Map<string,Form>,guard?:Formula)=>{
   if(value.tag==='callable'){
    const retained=this.retainedSourceCallable(value);
    if(retained){visit(retained.definition,this.sourceBindings(retained.values),path,active,guard,retained.values,retained.type);return;}
    family(node,bindings,path,type,values,guard,'Stored native callable lacks an independently retained source or mathematical callable interface');return;
   }
   const argument=(index:number)=>type.tag==='apply'?type.arguments[index]??type:type;
   if(value.tag==='list'||value.tag==='finite-set')for(const [i,item] of value.items.entries())visitNative(item,node,bindings,[...path,'element',String(i)],active,argument(0),values,guard);
   else if(value.tag==='finite-map')for(const [i,item] of value.entries.entries()){visitNative(item.key,node,bindings,[...path,'key',String(i)],active,argument(0),values,guard);visitNative(item.value,node,bindings,[...path,'value',String(i)],active,argument(1),values,guard);}
   else if(value.tag==='option'&&value.value!==null)visitNative(value.value,node,bindings,[...path,`${standardOrigin('Core','Option')}::Some`,'0'],active,argument(0),values,guard);
   else if(value.tag==='result')visitNative(value.value,node,bindings,[...path,`${standardOrigin('Core','Result')}::${value.variant}`,'0'],active,argument(value.variant==='Ok'?0:1),values,guard);
  };
  const visit=(node:SyntaxNode,bindings:DemandBindings,path:string[],active:Set<SyntaxNode>,guard?:Formula,retainedValues=new Map<string,Form>(),retainedType?:TypeTerm)=>{
   const resolved=resolveDemandValue(node,bindings,this.graph);if(!resolved)return;
   node=resolved.node;bindings=resolved.bindings;if(active.has(node))return;
   if(node.kind==='reference'){const referenced=this.resolve(node);if(referenced?.node?.kind==='external'&&['fn','operation','predicate'].includes(referenced.category)){visit(referenced.node,bindings,path,new Set(active).add(node),guard,retainedValues,retainedType??this.descriptor(node,retainedValues));return;}}
   const next=new Set(active).add(node),values=new Map([...retainedValues,...this.boundValues(bindings)]),symbol=this.graph.declarations.get(node),type=retainedType??this.descriptor(node,values);
   if(node.kind==='reference'&&type?.tag==='callable'){
    const referenced=this.resolve(node),native=referenced&&nativeInterfaceAuthority(referenced.origin,this.environment),constructor=referenced?.category==='constructor';
    if(referenced&&(constructor||native&&typeof native!=='string')){
     const owner=referenced.owner&&this.graph.symbols.get(referenced.owner),module=typeof native==='object'?native.module:this.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===(owner?owner.origin:referenced.origin))),revision=this.parsed.find(source=>source.source===referenced.source)?.sourceSha256??module?.revision;
     if(!revision){family(node,bindings,path,type,values,guard,'Callable schema lacks its exact source or interface revision');return;}
     const scope=constructor?referenced.scope.id:`interface:${module!.origin}@${revision}`,parameters=type.parameters.map((type,index)=>({origin:`${referenced.origin}/parameter:${index}`,type})),terms:VariableTerm[]=parameters.map(parameter=>({tag:'variable',origin:parameter.origin,type:termKey(parameter.type),scope}));
     // A constructor's complete observation is its labelled payload product.
     // A native callable keeps the existing latent Use predicate: retaining it
     // does not establish an invocation, completion or its caller conditions.
     const requirement:Formula={tag:'predicate',origin:`Use(${JSON.stringify([referenced.origin,'complete'])})`,revision,scope,args:terms};
     const equation:Demand=constructor?{tag:'and',items:terms.map(term=>({tag:'observe',origin:term.origin,observation:'complete',term,relation:{revision,scope}}))}:{tag:'use',origin:referenced.origin,observation:'complete',arguments:terms.map(term=>term.origin),kind:'latent',requirement,terms,relation:{revision,scope}};
     entries.push({path,origin:referenced.origin,scope,revision,status:'established',type,parameters,mode:'inferred',callerConditions:constructor?[]:[requirement],signatureFacts:[],occurrences:[],observations:{status:'complete',equation,capabilities:[]},captures:[],guard});return;
    }
   }
   if(['fn','predicate','operation','operator-declaration','lambda','external'].includes(node.kind)&&type?.tag==='callable'){
    const origin=symbol?.origin??`local:${this.source(node)}:${node.span.start}`,contract=this.contracts.get(origin),scope=symbol?.scope.id??this.graph.nodeScopes.get(node)!.id;
    const captureOrigins=this.staticResult.obligations.filter(o=>o.role==='capture-validity'&&o.source===this.source(node)&&o.span.start===node.span.start).flatMap(o=>(o.target as {origins?:string[]}).origins??[]);
    const typeBindings=new Map([...values].flatMap(([origin,value])=>value.type?[[origin,value.type] as const]:[])),types=new Map<string,string>();
    const registerType=(type:TypeTerm)=>{types.set(termKey(type),termKey(substitute(type,typeBindings)));if(type.tag==='apply'){registerType(type.head);type.arguments.forEach(registerType);}else if(type.tag==='callable'){type.parameters.forEach(registerType);registerType(type.result);}};
    for(const declaration of this.staticResult.declarations)registerType(declaration.type);for(const expression of this.staticResult.expressions)registerType(expression.type);
    const applicabilityClause=node.children?.find(c=>c.kind==='applicability-clause'),formedApplicability=this.applicabilityFormation.get(origin),source=this.parsed.find(p=>p.source===this.source(node))!;
    const applicability:OperatorApplicabilityInterface|undefined=node.kind==='operator-declaration'?{origin,revision:source.sourceSha256,scope:this.graph.nodeScopes.get(applicabilityClause??node)!.id,status:formedApplicability?.status??(applicabilityClause?'unresolved':'established'),conditions:(formedApplicability?.conditions??[]).map(f=>substituteProofFormula(f,values,types)),source:{id:source.source,sha256:source.sourceSha256,span:(applicabilityClause??node).span}}:undefined;
    const callerConditions=(contract?.published??[]).map(f=>substituteProofFormula(f,values,types)),signatureFacts=(applicability?this.options.signatureFacts?.[origin]??[]:contract?.signatureFacts??[]).map(f=>substituteProofFormula(f,values,types)),termBindings=new Map([...values].flatMap(([origin,value])=>value.term?[[origin,value.term] as const]:[]));
    const typedTerm=(term:Term):Term=>term.tag==='application'?{...term,type:types.get(term.type)??term.type,args:term.args.map(typedTerm)}:{...term,type:types.get(term.type)??term.type};
    const occurrences=(contract?.occurrences??[]).map(occurrence=>({...occurrence,proposition:substituteProofFormula(occurrence.proposition,values,types),...(occurrence.guard?{guard:substituteProofFormula(occurrence.guard,values,types)}:{}),domains:occurrence.domains.map(domain=>({...domain,elementType:types.get(domain.elementType)??domain.elementType,...(domain.term?{term:substituteTerm(typedTerm(domain.term),termBindings)}:{})}))}));
    const parameters=(node.parameters??[]).flatMap((parameter,index)=>{const declaration=this.graph.declarations.get(parameter);return declaration&&type.parameters[index]?[{origin:declaration.origin,type:type.parameters[index]}]:[];});
    const localEvidence=this.localProofRecords(node);
    entries.push({path,origin,scope,revision:source.sourceSha256,...(localEvidence.length?{localEvidence}:{}),...(contract?.formationEvidence?{formationEvidence:contract.formationEvidence}:{}),status:applicability&&applicability.status!=='established'?applicability.status:contract?.status??'unresolved',type,parameters,mode:contract?.mode??'inferred',callerConditions,applicability,signatureFacts,occurrences,observations:node.body?this.demand(node.body,'complete',bindings):this.checks.find(c=>c.kind==='observation'&&c.origin===origin)?.observation,captures:captureOrigins.map(origin=>({origin,value:values.get(origin)?.term})),guard});
    if(node.body)visit(node.body,bindings,[...path,'result'],next,guard,values);return;
   }
   if(type?.tag==='apply'&&type.head.tag==='atom'&&type.head.origin===standardOrigin('Collections','List')){
    const sequence=this.nativeSequence(node,values,new Set());
    if(sequence&&!('status' in sequence)){
     for(const [index,item] of sequence.items.entries()){
      const actual=item.argument?.application?resolveDemandApplication(item.argument,this.graph):item.argument;
      if(actual){visit(actual.node,actual.bindings,[...path,'element',String(index)],next,guard,values);continue;}
      if(containsCallable(type.arguments[0])){const result=item();if(result?.status==='established'&&result.value)visitNative(result.value,node,bindings,[...path,'element',String(index)],next,type.arguments[0],values,guard);else family(node,bindings,[...path,'element',String(index)],type.arguments[0],values,guard,'The finite element has no retained callable projection under the admitted observation');}
     }
    }else if(containsCallable(type.arguments[0]))family(node,bindings,path,type,values,guard,'The callable-valued collection has no admitted complete finite enumeration or symbolic callable family');
    return;
   }
   if(node.kind==='record-expression'){
    for(const field of node.children?.find(c=>c.kind==='field-initialisers')?.children??[])if(field.body)visit(field.body,bindings,[...path,field.name!],next,guard,values);return;
   }
   if(node.kind==='if'){
    const [condition,yes,no]=node.children??[],formed=condition&&this.form(condition,values);
    if(!yes||!no||!formed?.formula)return;
    const conditionGuard=(f:Formula)=>guard?{tag:'and' as const,left:guard,right:f}:f;
    if(formed.formula.tag!=='false')visit(yes,bindings,path,next,conditionGuard(formed.formula),values);
    if(formed.formula.tag!=='true')visit(no,bindings,path,next,conditionGuard({tag:'not',arg:formed.formula}),values);return;
   }
   if(node.kind==='call'){
    const target=node.children?.[0],reference=target?.kind==='generic'?target.children?.[0]:target,constructor=reference&&this.resolve(reference);
    if(constructor?.category==='constructor'){for(const [index,arg] of (node.children?.slice(1)??[]).entries())visit(arg,bindings,[...path,constructor.origin,String(index)],next,guard,values);return;}
   }
   if(node.kind==='match'){
    const [subject,...arms]=node.children??[];if(!subject)return;
    const tags=arms.flatMap(arm=>{const r=arm.category==='else'?undefined:arm.children?.find(c=>c.kind==='reference'),s=r&&this.resolve(r);return s?.category==='constructor'?[s.origin]:[];}),subjectTerm=this.term(subject,values);
    if(!subjectTerm){if(type&&containsCallable(type))family(node,bindings,path,type,values,guard,'Returned callable branch has no exact typed constructor observation');return;}
    for(const arm of arms){const reference=arm.category==='else'?undefined:arm.children?.find(c=>c.kind==='reference'),constructor=reference&&this.resolve(reference),body=arm.children?.at(-1);if(!body)continue;
     const choices=(constructor?[constructor.origin]:tags).map(origin=>constructorObservationFormula(subjectTerm,origin,this.graph));if(choices.some(x=>!x)){if(type&&containsCallable(type))family(node,bindings,path,type,values,guard,'Returned callable branch has no admitted constructor observation');continue;}
     const selected=(choices as Formula[]).reduce<Formula>((a,b)=>a.tag==='false'?b:{tag:'or',left:a,right:b},falsity),condition=constructor?selected:{tag:'not' as const,arg:selected},local=new Map(bindings);
     for(const [index,p] of (arm.children?.find(c=>c.kind==='pattern-bindings')?.children??[]).entries()){const s=this.graph.declarations.get(p);if(s&&constructor)local.set(s.origin,{node:subject,bindings,projection:{constructor:constructor.origin,index}});}
     visit(body,local,path,next,guard?{tag:'and',left:guard,right:condition}:condition,values);
    }
    return;
   }
   if(type&&containsCallable(type)){
    const result=this.nativeValue(node,values);if(result?.status==='established'&&result.value)visitNative(result.value,node,bindings,path,next,type,values,guard);
    else family(node,bindings,path,type,values,guard,'Stored callable meaning is retained symbolically; no complete source projection or admitted enumeration is available');
   }
  };
  visit(declaration.kind==='let'&&declaration.body?declaration.body:declaration,new Map(),[],new Set());return entries;
 }
 private publicInterfaces():MathematicalInterface[] {
  const output:MathematicalInterface[]=[];
  for(const module of this.staticResult.interfaces)for(const binding of module.bindings){
   const symbol=this.graph.symbols.get(binding.origin),declaration=symbol?.node;if(!symbol||!declaration)continue;
   const value=declaration.kind==='let'&&declaration.body?resolveDemandValue(declaration.body,new Map(),this.graph)?.node:declaration;
   const origin=value&&(this.graph.declarations.get(value)?.origin??`local:${this.source(value)}:${value.span.start}`),contract=origin?this.contracts.get(origin):undefined,proof=this.proofs.get(binding.origin);
   const observation=contract&&this.checks.find(x=>x.kind==='observation'&&x.origin===contract.origin)?.observation;
   const parameters=(value?.parameters??[]).flatMap(p=>{const s=this.graph.declarations.get(p),t=s&&this.staticResult.declarations.find(x=>x.origin===s.origin)?.type;return s&&t?[{origin:s.origin,type:t}]:[];});
   const captures=this.staticResult.obligations.filter(o=>o.role==='capture-validity'&&o.source===symbol.source&&value&&o.span.start===value.span.start).flatMap(o=>(o.target as {origins?:string[]}).origins??[]);
   const callables=this.retainedCallables(declaration),rootCallable=callables.find(c=>c.path.length===0),callerConditions=rootCallable?.callerConditions??contract?.published??[];
   const valueObservation=declaration.kind==='let'&&declaration.body?this.demand(declaration.body):undefined,valueRequirements=valueObservation?demandRequirements(valueObservation.equation).formulas:[],valueOccurrences=valueObservation?this.occurrences(valueObservation.equation,declaration):[];
   const status=this.formationDefect(declaration)||callables.some(c=>c.status==='invalid'||c.status==='refuted'||c.status==='contradictory')?'invalid':valueObservation?.status==='unresolved'||callables.some(c=>c.status==='unresolved')?'unresolved':rootCallable?.status??contract?.status??proof?.status??(binding.type.tag==='callable'?'unresolved':'established');
   const source=this.parsed.find(x=>x.source===symbol.source)!;
   const localEvidence=rootCallable?.localEvidence??contract?.localEvidence,formationEvidence=rootCallable?.formationEvidence??contract?.formationEvidence;
   output.push({module:module.name,name:binding.name,origin:binding.origin,scope:symbol.scope.id,revision:source.sourceSha256,status,...(localEvidence?.length?{localEvidence}:{}),...(formationEvidence?{formationEvidence}:{}),category:binding.category,type:binding.type,parameters:rootCallable?.parameters??parameters,mode:rootCallable?.mode??contract?.mode,callerConditions,applicability:rootCallable?.applicability,signatureFacts:rootCallable?.signatureFacts??contract?.signatureFacts??structuredClone(this.options.signatureFacts?.[binding.origin]??[]),observations:rootCallable?.observations??observation,occurrences:rootCallable?.occurrences??contract?.occurrences??[],valueObservation,valueRequirements,valueOccurrences,captures:rootCallable?.captures.map(c=>c.origin)??captures,callables,assumptions:proof?.assumptions,conclusion:proof?.target,trust:[...new Set([...(proof?.result?.usedTrust??[]),...(rootCallable?.formationEvidence?.proof.usedTrust??contract?.trust??[]),...(rootCallable?.localEvidence??contract?.localEvidence??[]).flatMap(record=>record.trust)])],source:{id:source.source,sha256:source.sourceSha256,span:declaration.span}});
  }
  return output;
 }
 /** Descriptor arguments retain their original kind and nominal/generic identities. */
 private descriptorTerm(type:TypeTerm):Term|undefined {
  if(type.tag==='unknown'||type.tag==='meta')return;
  const descriptorKind=kindKey(type.kind),scope='pollyaxis:descriptor';
  if(type.tag==='atom'||type.tag==='rigid')return {tag:type.tag==='rigid'?'variable':'constant',origin:type.origin,type:descriptorKind,scope:this.graph.symbols.get(type.origin)?.scope.id??scope};
  if(type.tag==='proposition')return {tag:'constant',origin:'pollyaxis:proposition',type:descriptorKind,scope};
  const children=type.tag==='apply'?[type.head,...type.arguments]:[...type.parameters,type.result],args=children.map(t=>this.descriptorTerm(t));if(args.some(t=>!t))return;
  return {tag:'application',origin:type.tag==='apply'?'pollyaxis:descriptor-application':`pollyaxis:callable-descriptor:${JSON.stringify([type.category,type.generics,type.effects,type.contracts])}`,revision:this.staticResult.profile,scope,type:descriptorKind,args:args as Term[]};
 }
 /** Re-expose a checked definition only when its exact formation conditions hold.
  * Internal derivations keep their original formulas and source dependencies.
  */
 private exposePublicAbstractions(interfaces:MathematicalInterface[]):void {
  const exposed=new Set<string>();for(const module of this.graph.modules.values())for(const accesses of module.public.values())for(const access of accesses)exposed.add(access.symbol.origin);
  const privateOrigin=(origin:string)=>{const reference=origin.startsWith('Constructor(')&&origin.endsWith(')')?origin.slice(12,-1):origin.startsWith('NativeRequirements(')&&origin.endsWith(')')?origin.slice(19,-1):origin,symbol=this.graph.symbols.get(reference);return !!symbol&&!symbol.external&&!exposed.has(reference)&&!['parameter','generic','quantified','pattern'].includes(symbol.category);};
  const privateTerm=(term:Term):boolean=>(term.tag==='constant'||term.tag==='application')&&privateOrigin(term.origin)||term.tag==='application'&&term.args.some(privateTerm);
  const privateFormula=(f:Formula):boolean=>f.tag==='atom'?privateOrigin(f.origin):f.tag==='not'?privateFormula(f.arg):'left' in f?privateFormula(f.left)||privateFormula(f.right):f.tag==='predicate'?privateOrigin(f.origin)||f.args.some(privateTerm):f.tag==='equal'||f.tag==='compare'?f.tag==='equal'&&privateOrigin(f.equality.origin)||privateTerm(f.first)||privateTerm(f.second):f.tag==='member'||f.tag==='forall'||f.tag==='exists'?privateOrigin(f.domain.origin)||!!f.domain.term&&privateTerm(f.domain.term)||(f.tag==='member'?privateTerm(f.term):privateFormula(f.body)):false;
  const candidates=[...this.predicateAbstractions.values()].sort((a,b)=>formulaKey(a.proposition).localeCompare(formulaKey(b.proposition)));
  const generics=(type:TypeTerm)=>type.tag==='callable'?type.generics.map(g=>g.origin):[];
  for(const entry of interfaces){
   const used=new Map<string,PredicateAbstraction>(),rootBinders=new Set([...entry.parameters.map(p=>p.origin),...generics(entry.type)]);
   // Recover admitted public predicate abstractions in the consumer's actual
   // parameter scope even when the predicate is not explicitly called there.
   const localCandidates=[...candidates];
   for(const origin of exposed){
    const symbol=this.graph.symbols.get(origin),definition=symbol?.node;
    if(!symbol||definition?.kind!=='predicate'||!definition.body||definition.genericParameters?.length||this.contracts.get(origin)?.status!=='established')continue;
    const parameters=definition.parameters??[];if(parameters.length!==entry.parameters.length)continue;
    const bindings=new Map<string,Form>();const args:Term[]=[];let matching=true;
    for(const [i,parameter] of parameters.entries()){
     const formal=this.graph.declarations.get(parameter),actual=entry.parameters[i],actualSymbol=this.graph.symbols.get(actual.origin),type=formal&&this.staticResult.declarations.find(d=>d.origin===formal.origin)?.type;
     if(!formal||!actualSymbol?.node||!type||termKey(type)!==termKey(actual.type)){matching=false;break;}
     const value=this.termArgument(actualSymbol.node,new Map(),new Set());if(!value.term){matching=false;break;}bindings.set(formal.origin,value);args.push(value.term);
    }
    if(!matching)continue;
    const expansion=this.form(definition.body,bindings,new Set([origin])).formula;if(!expansion||!privateFormula(expansion))continue;
    const revision=this.parsed.find(p=>p.source===symbol.source)?.sourceSha256;if(!revision)continue;
    const proposition:Formula={tag:'predicate',origin,revision,scope:symbol.scope.id,args};
    localCandidates.push({origin,definition,bindings,genericArguments:[],proposition,expansion});
   }
   localCandidates.sort((a,b)=>formulaKey(a.proposition).localeCompare(formulaKey(b.proposition)));
   const classicalAbstractions=new Set<string>();
   const project=(formula:Formula,premises:Formula[],facts:Formula[],bound:ReadonlySet<string>=rootBinders):Formula=>{
    if(!privateFormula(formula))return formula;
    for(const candidate of localCandidates){
     if(!formulaEqual(candidate.expansion,formula)||privateFormula(candidate.proposition)||[...freeVariables(candidate.proposition)].some(origin=>!bound.has(origin)))continue;
     const contract=this.contracts.get(candidate.origin);if(contract?.status!=='established')continue;
     const types=new Map<string,string>(),typeBindings=new Map([...candidate.bindings].flatMap(([origin,value])=>value.type?[[origin,value.type] as const]:[]));
     const register=(type:TypeTerm)=>{types.set(termKey(type),termKey(substitute(type,typeBindings)));if(type.tag==='apply'){register(type.head);type.arguments.forEach(register);}else if(type.tag==='callable'){type.parameters.forEach(register);register(type.result);}};
     for(const declaration of this.staticResult.declarations)register(declaration.type);
     const requirements=(contract.published??[]).map(f=>substituteProofFormula(f,candidate.bindings,types)),admissionFacts=(contract.signatureFacts??[]).map(f=>substituteProofFormula(f,candidate.bindings,types));
     const contains=(f:Formula):boolean=>formulaEqual(f,formula)||(f.tag==='not'?contains(f.arg):'left' in f?contains(f.left)||contains(f.right):f.tag==='forall'||f.tag==='exists'?contains(f.body):false);
     if(admissionFacts.some(f=>this.decide(f,facts).status!=='established')||this.decide({tag:'implies',left:all(premises.filter(f=>!contains(f))),right:all(requirements)},facts).status!=='established')continue;
     const symbol=this.graph.symbols.get(candidate.origin)!,revision=this.parsed.find(p=>p.source===symbol.source)!.sourceSha256;
     const abstraction:PredicateAbstraction={origin:candidate.origin,revision,scope:symbol.scope.id,genericArguments:candidate.genericArguments,proposition:candidate.proposition,expansion:candidate.expansion,requirements,signatureFacts:admissionFacts,source:{id:symbol.source,span:candidate.definition.span}};
     used.set(formulaKey(candidate.proposition),abstraction);return candidate.proposition;
    }
    if(entail([],formula,{maxAtoms:this.options.maxAtoms??16}).status==='established'){
     const key=formulaKey(formula);if(!classicalAbstractions.has(key)){classicalAbstractions.add(key);const node=this.sourceNode(entry.source.id,entry.source.span);if(node)this.log(node,'interface','D.6.3','established','public-classical-abstraction',{origin:entry.origin,formula,published:[truth],reason:'The formed private condition is a classical tautology without caller assumptions'});}
     return truth;
    }
    if(formula.tag==='not')return {...formula,arg:project(formula.arg,premises,facts,bound)};
    if('left' in formula)return {...formula,left:project(formula.left,premises,facts,bound),right:project(formula.right,premises,facts,bound)};
    if(formula.tag==='forall'||formula.tag==='exists')return {...formula,body:project(formula.body,premises,facts,new Set(bound).add(formula.binder.origin))};
    return formula;
   };
   const applicabilityConditions=entry.applicability?.conditions??[],sourceConditions=[...entry.callerConditions],proofPremises=Object.values(entry.assumptions??{}),background=[...applicabilityConditions,...sourceConditions,...proofPremises];
   const demand=(result:DemandResult|undefined,premises:Formula[],facts:Formula[],bound:ReadonlySet<string>=rootBinders):DemandResult|undefined=>{
    if(!result)return;
    const equation=(node:Demand,active:ReadonlySet<string>):Demand=>{
     if(node.tag==='and'||node.tag==='or')return {...node,items:node.items.map(item=>equation(item,active))};
     if(node.tag==='condition')return node.formula?{...node,formula:project(node.formula,premises,facts,active)}:node;
     if(node.tag==='guard')return {...node,...(node.formula?{formula:project(node.formula,premises,facts,active)}:{}),body:equation(node.body,active)};
     if(node.tag==='forall'||node.tag==='exists')return {...node,body:equation(node.body,new Set(active).add(node.variable?.origin??node.binder))};
     if(node.tag==='use'&&node.requirement)return {...node,requirement:project(node.requirement,premises,facts,active)};
     return node;
    };
    return {...result,equation:equation(result.equation,bound)};
   };
   if(entry.applicability)entry.applicability={...entry.applicability,conditions:applicabilityConditions.map(f=>project(f,applicabilityConditions,entry.signatureFacts))};
   entry.callerConditions=entry.callerConditions.map(f=>project(f,background,entry.signatureFacts));entry.valueRequirements=entry.valueRequirements.map(f=>project(f,entry.valueRequirements,entry.signatureFacts));
   if(entry.assumptions)entry.assumptions=Object.fromEntries(Object.entries(entry.assumptions).map(([label,f])=>[label,project(f,background,entry.signatureFacts)]));
   if(entry.conclusion)entry.conclusion=project(entry.conclusion,background,entry.signatureFacts);
   const occurrences=(items:RequirementOccurrence[],premises:Formula[],facts:Formula[],bound:ReadonlySet<string>=rootBinders)=>items.map(item=>({...item,proposition:project(item.proposition,premises,facts,bound),...(item.guard?{guard:project(item.guard,premises,facts,bound)}:{})}));
   entry.occurrences=occurrences(entry.occurrences,background,entry.signatureFacts);entry.valueOccurrences=occurrences(entry.valueOccurrences,entry.valueRequirements,entry.signatureFacts);
   entry.observations=demand(entry.observations,background,entry.signatureFacts);entry.valueObservation=demand(entry.valueObservation,entry.valueRequirements,entry.signatureFacts);
   for(const callable of entry.callables){
    const applicabilityConditions=callable.applicability?.conditions??[],premises=[...background,...applicabilityConditions,...callable.callerConditions],facts=[...entry.signatureFacts,...callable.signatureFacts],ancestors=entry.callables.filter(parent=>parent.path.length<=callable.path.length&&parent.path.every((part,index)=>part===callable.path[index])),bound=new Set([...rootBinders,...ancestors.flatMap(parent=>[...parent.parameters.map(p=>p.origin),...generics(parent.type)])]);
    if(callable.applicability)callable.applicability={...callable.applicability,conditions:applicabilityConditions.map(f=>project(f,applicabilityConditions,facts,bound))};
    callable.callerConditions=callable.callerConditions.map(f=>project(f,premises,facts,bound));callable.occurrences=occurrences(callable.occurrences,premises,facts,bound);if(callable.guard)callable.guard=project(callable.guard,premises,facts,bound);
    callable.observations=demand(callable.observations,premises,facts,bound);
   }
   entry.abstractions=[...used.values()];
  }
 }
 private mathematicalInterfaceDefects(entry:MathematicalInterface,publicOrigins:readonly string[]):string[] {
  const exposed=new Set(publicOrigins),defects=new Set<string>();
  for(const module of this.graph.modules.values())for(const accesses of module.public.values())for(const access of accesses)if(access.representation)for(const member of this.graph.members.get(access.symbol.origin)?.values()??[])exposed.add(member.origin);
  const generics=(type:TypeTerm)=>type.tag==='callable'?type.generics.map(g=>g.origin):[];
  const rootBinders=new Set([...entry.parameters.map(p=>p.origin),...generics(entry.type)]);
  const checkOrigin=(origin:string,bound:ReadonlySet<string>)=>{const symbol=this.graph.symbols.get(origin);if(symbol&&!symbol.external&&!exposed.has(origin)&&!bound.has(origin))defects.add(`Inaccessible source origin ${origin}`);};
  const checkTerm=(term:Term,bound:ReadonlySet<string>)=>{
   if(term.tag==='variable'&&!bound.has(term.origin))defects.add(`Free local binder ${term.origin}`);
   if(term.tag==='variable'||term.tag==='constant'||term.tag==='application')checkOrigin(term.origin,bound);
   if(term.tag==='application')term.args.forEach(arg=>checkTerm(arg,bound));
  };
  const checkFormula=(formula:Formula,bound:ReadonlySet<string>)=>{
   if(formula.tag==='atom')checkOrigin(formula.origin,bound);
   else if(formula.tag==='not')checkFormula(formula.arg,bound);
   else if('left' in formula){checkFormula(formula.left,bound);checkFormula(formula.right,bound);}
   else if(formula.tag==='predicate'){
    checkOrigin(formula.origin,bound);
    if(formula.origin.startsWith('Constructor(')&&formula.origin.endsWith(')'))checkOrigin(formula.origin.slice(12,-1),bound);
    if(formula.origin.startsWith('NativeRequirements(')&&formula.origin.endsWith(')'))checkOrigin(formula.origin.slice(19,-1),bound);
    formula.args.forEach(term=>checkTerm(term,bound));
   }else if(formula.tag==='equal'||formula.tag==='compare'){
    if(formula.tag==='equal')checkOrigin(formula.equality.origin,bound);checkTerm(formula.first,bound);checkTerm(formula.second,bound);
   }else if(formula.tag==='member'||formula.tag==='forall'||formula.tag==='exists'){
    checkOrigin(formula.domain.origin,bound);if(formula.domain.term)checkTerm(formula.domain.term,bound);
    if(formula.tag==='member')checkTerm(formula.term,bound);else checkFormula(formula.body,new Set(bound).add(formula.binder.origin));
   }
  };
  const checkInternalFormula=(formula:Formula,bound:ReadonlySet<string>)=>{for(const origin of freeVariables(formula))if(!bound.has(origin))defects.add(`Free local binder ${origin}`);};
  const checkInternalTerm=(term:Term,bound:ReadonlySet<string>)=>{if(term.tag==='variable'&&!bound.has(term.origin))defects.add(`Free local binder ${term.origin}`);if(term.tag==='application')term.args.forEach(arg=>checkInternalTerm(arg,bound));};
  const checkDemand=(demand:Demand,bound:ReadonlySet<string>)=>{
   if(demand.tag==='and'||demand.tag==='or')demand.items.forEach(item=>checkDemand(item,bound));
   else if(demand.tag==='condition'&&demand.formula)checkInternalFormula(demand.formula,bound);
   else if(demand.tag==='guard'){if(demand.formula)checkInternalFormula(demand.formula,bound);checkDemand(demand.body,bound);}
   else if(demand.tag==='forall'||demand.tag==='exists'){if(demand.reference?.term)checkInternalTerm(demand.reference.term,bound);checkDemand(demand.body,new Set(bound).add(demand.variable?.origin??demand.binder));}
   else if(demand.tag==='use'){if(demand.requirement)checkInternalFormula(demand.requirement,bound);demand.terms?.forEach(term=>checkInternalTerm(term,bound));}
   else if(demand.tag==='observe'&&demand.term)checkInternalTerm(demand.term,bound);
  };
  // Internal routes retain identity-preserving implementation references. A
  // checked complete view may hide their conditions; public-name closure is
  // checked on the final caller interface, without erasing those observations.
  const checkObservation=(observation:DemandResult|undefined,bound:ReadonlySet<string>)=>{if(!observation)return;const malformed=validateDemand(observation.equation);if(malformed)defects.add(malformed);else checkDemand(observation.equation,bound);};
  [...entry.applicability?.conditions??[],...entry.callerConditions,...entry.valueRequirements,...entry.signatureFacts??[],...Object.values(entry.assumptions??{}),...(entry.conclusion?[entry.conclusion]:[])].forEach(formula=>checkFormula(formula,rootBinders));
  checkObservation(entry.observations,rootBinders);checkObservation(entry.valueObservation,rootBinders);
  for(const callable of entry.callables){
   const ancestors=entry.callables.filter(parent=>parent.path.length<=callable.path.length&&parent.path.every((part,index)=>part===callable.path[index]));
   const bound=new Set([...rootBinders,...ancestors.flatMap(parent=>[...parent.parameters.map(p=>p.origin),...generics(parent.type)])]);
   [...callable.applicability?.conditions??[],...callable.callerConditions,...callable.signatureFacts??[]].forEach(formula=>checkFormula(formula,bound));if(callable.guard)checkInternalFormula(callable.guard,bound);
   checkObservation(callable.observations,bound);
   for(const capture of callable.captures)if(capture.value)checkTerm(capture.value,bound);
  }
  return [...defects].sort();
 }
 private finiteDimensionalPosition(node:SyntaxNode,governing:DemandGoverningRule):boolean {
  const authority=nativeInterfaceAuthority(governing.interface,this.environment);
  if(typeof authority==='string'||authority.module.name!=='Dimensions')return false;
  const selected=node.kind==='call'&&node.children?.[0]?this.nativeTarget(node.children[0],new Map()):undefined;
  if(node.kind==='index'?governing.interface!==standardOrigin('Dimensions','at'):selected?.origin!==governing.interface)return false;
  const arguments_=node.kind==='index'?node.children?.slice(0,1)??[]:node.children?.slice(1)??[],spaces:DimensionalSpace[]=[];
  const context=this.dimensionalConsumer(node);
  for(const argument of arguments_){
   const value=this.nativeValue(argument);if(value?.status!=='established'||value.value?.tag!=='opaque'||!this.dimensionalValues[value.value.origin])continue;
   const object=resolveDimensionalObject(value.value,context);if(object.status!=='established'||!object.value)return false;
   const dimensional=object.value;
   if(dimensional.tag==='space')spaces.push(dimensional);
   else if(['values','coordinate','slot','slot-description','permutation'].includes(dimensional.tag))spaces.push((dimensional as {space:DimensionalSpace}).space);
   else if(dimensional.tag==='coordinate-map')spaces.push(dimensional.from,dimensional.to);
  }
  if(!spaces.length)return false;
  return spaces.every(space=>{const members=observeDimensionalMembers(space,context);return !!space.occurrences&&members.status==='established'&&members.value?.complete===true;});
 }
 private runtimeResolution(o:StaticObligation,proposition:Formula,scope:string):ObligationResolution|undefined {
  const contract=this.options.runtimeContracts?.[o.id],position=this.options.runtimePositions?.[o.id],context=this.options.runtimeContexts?.[o.id];
  if(!contract&&!position&&!context)return;
  if(!contract||!position||!context)return {...o,status:'unresolved',reason:'Runtime checking requires an independently admitted position, complete contract and consumer proof context'};
  if(!['evidence','invocation-contract','coordinate-indexing'].includes(o.role))return {...o,status:'invalid',reason:'This static schema judgement has no runtime classification'};
  const protectedNode=this.sourceNode(position.source,position.span),source=this.parsed.find(p=>p.source===position.source);
  if(!protectedNode||!['call','index','operator-chain'].includes(protectedNode.kind)||source?.sourceSha256!==position.sourceDigest||position.scope!==scope||this.graph.nodeScopes.get(protectedNode)?.id!==scope)return {...o,status:'invalid',reason:'Independent runtime position differs from the exact protected source use, proposition or scope'};
  if(position.source!==o.source||['invocation-contract','coordinate-indexing'].includes(o.role)&&!same(position.span,o.span)||o.role==='evidence'&&(position.span.start<o.span.start||position.span.end>o.span.end))return {...o,status:'invalid',reason:'Runtime checking cannot protect a sibling or unrelated source use'};
  const requirements=this.requirements(protectedNode),occurrences=this.occurrences(this.demand(protectedNode).equation,protectedNode);
  const occurrence=occurrences.find(x=>formulaEqual(x.proposition,position.proposition)&&formulaEqual(x.guard??truth,position.guard)&&x.protectedUse.source===position.source&&same(x.protectedUse.span,position.span));
  if(requirements.gaps.length||!occurrence)return {...o,status:'invalid',reason:'The protected source use does not carry this exact guarded proposition requirement'};
  if(position.governingRule==='F.6:predicate-decision'){
   if(occurrence.governing)return {...o,classification:'static-required',status:'invalid',reason:'A dimensional requirement must use its own controlling discharge rule'};
   if(!formulaEqual(position.proposition,proposition))return {...o,status:'invalid',reason:'Runtime predicate decision differs from the required proposition'};
  }else{
   if(occurrence.quantified||occurrence.governing?.runtimeRule!==position.governingRule||!this.finiteDimensionalPosition(protectedNode,occurrence.governing))return {...o,status:'invalid',reason:'This exact dimensional requirement has no admitted complete finite runtime position'};
   const guarded:Formula=position.guard.tag==='true'?position.proposition:{tag:'implies',left:position.guard,right:position.proposition};
   if([...requirements.formulas,proposition].some(formula=>this.decide(formula,[guarded]).status!=='established'))return {...o,status:'unresolved',reason:'Independent static dimensional requirements remain unresolved outside the runtime proposition'};
  }
  const result=checkRuntimeContract(contract,position,context);
  if(result.status!=='established')return {...o,status:result.status==='invalid'?'invalid':'unresolved',reason:result.reason};
  return {...o,classification:'runtime-checkable',status:'runtime-deferred',proposition:position.proposition,scope,protectedUse:{source:position.source,span:position.span},runtimeContract:contract,provenance:[source.sourceSha256,...result.usedTrust],mechanism:'complete-runtime-checking-contract'};
 }
 private sourceEvidence():Record<string,SourceEvidenceInterface> {
  const output:Record<string,SourceEvidenceInterface>=Object.create(null),declarations=new Map(this.staticResult.declarations.map(d=>[d.origin,d])),sources=new Map(this.staticResult.sources.map(s=>[s.source,s.sha256]));
  for(const schema of this.proofs.values()){
   if(schema.status!=='established'||!schema.result||!schema.nodes||!schema.targetId)continue;
   const roots:ScopedFact[]=[],universe=new Set<string>(),premises:string[]=[],domains=new Map<string,DomainReference>(),identities=new Set<string>(),scopes=new Set([schema.scope]),statements=new Map<string,Formula>(),signatureFacts=new Map(schema.signatureFacts.map(f=>[formulaKey(f),f])),definitions:Record<string,string>={[schema.origin]:schema.revision};
   const formationDefinitions:Record<string,string>=Object.create(null),formationVisited=new Set<string>();
   const formation=(origin:string)=>{
    if(formationVisited.has(origin))return;formationVisited.add(origin);
    const declaration=declarations.get(origin),symbol=this.graph.symbols.get(origin),dependency=symbol&&this.graph.modules.get(symbol.module??symbol.scope.module)?.external,revision=declaration?sources.get(declaration.source):dependency?.revision;
    if(revision&&symbol&&!['parameter','generic','quantified','pattern','assumption','evidence'].includes(symbol.category)){formationDefinitions[origin]=revision;definitions[origin]=revision;scopes.add(symbol.scope.id);}
    declaration?.dependencies.forEach(formation);
   };formation(schema.origin);
   const term=(t:Term)=>{scopes.add(t.scope);if(t.tag==='constant')identities.add(t.origin);if(t.tag==='application'){definitions[t.origin]=t.revision;t.args.forEach(term);}};
   const formula=(f:Formula)=>{
    statements.set(formulaKey(f),f);
    if(f.tag==='not')formula(f.arg);else if('left' in f){formula(f.left);formula(f.right);}
    else if(f.tag==='predicate'){scopes.add(f.scope);definitions[f.origin]=f.revision;f.args.forEach(term);}
    else if(f.tag==='forall'||f.tag==='exists'||f.tag==='member'){scopes.add(f.domain.scope);domains.set(JSON.stringify(f.domain),f.domain);if(f.domain.term)term(f.domain.term);if(f.tag==='member')term(f.term);else {scopes.add(f.binder.scope);formula(f.body);}}
    else if(f.tag==='equal'){scopes.add(f.equality.scope);definitions[f.equality.origin]=f.equality.revision;if(f.equality.kind==='nominal')identities.add(f.equality.origin);term(f.first);term(f.second);}else if(f.tag==='compare'){term(f.first);term(f.second);}
   };
   schema.signatureFacts.forEach(formula);
   const visitedRules=new Set<string>();
   const derivation=(nodes:ProofNode[],target:string,context:ProofContext)=>{
    const records=new Map(nodes.map(n=>[n.id,n])),visited=new Set<string>();
    const visit=(id:string)=>{if(visited.has(id))return;visited.add(id);const node=records.get(id);if(!node)return;scopes.add(node.scope??context.scope);formula(node.conclusion);
     const key=node.data?.rule,rule=key&&context.derivedRules?.[key],localContext=rule?{...context,...rule.context,scope:rule.scope,assumptions:rule.assumptions,derivedRules:{...context.derivedRules,...rule.derivedRules}}:undefined;
     if(rule)for(const fact of rule.signatureFacts??[]){signatureFacts.set(formulaKey(fact),fact);formula(fact);}
     if(node.rule==='derived'&&rule&&localContext){
      const checked=verifyProof(rule.nodes,rule.target,rule.conclusion,localContext);if(checked.category==='engine-failure')throw new Error(checked.reason);
      const labels=Object.keys(rule.assumptions);node.premises.filter((_,index)=>checked.status!=='established'||checked.usedAssumptions.includes(labels[index])).forEach(visit);
     }else node.premises.forEach(visit);
     if(node.data?.witness)term(node.data.witness);node.data?.witnesses?.forEach(term);if(node.data?.template)formula(node.data.template);Object.values(node.data?.substitutions??{}).forEach(term);
     const coverage=node.data?.coverage&&context.domains?.[node.data.coverage];if(coverage){scopes.add(coverage.domain.scope);domains.set(JSON.stringify(coverage.domain),coverage.domain);coverage.elements.forEach(term);}
     const family=node.data?.family&&(context.wellFoundedRelations?.[node.data.family]??context.coinduction?.[node.data.family]);if(family){scopes.add(family.scope);scopes.add(family.domain.scope);definitions[family.origin]=family.revision;domains.set(JSON.stringify(family.domain),family.domain);if('relation' in family)formula(family.relation);else {formula(family.candidate);formula(family.property);formula(family.postfixed);}}
     if(node.rule==='rational'&&(node.conclusion.tag==='equal'||node.conclusion.tag==='compare')){const theory=context.rationalTheories?.[node.conclusion.first.type];if(theory){scopes.add(theory.scope);if(theory.equality){scopes.add(theory.equality.scope);definitions[theory.equality.origin]=theory.equality.revision;}}}
     if(rule&&localContext&&!visitedRules.has(rule.origin+'@'+rule.revision)){visitedRules.add(rule.origin+'@'+rule.revision);definitions[rule.origin]=rule.revision;derivation(rule.nodes,rule.target,localContext);}
    };visit(target);
   };derivation(schema.nodes,schema.targetId,schema.context);
   const authorities={...schema.context.trustedSchemas,...schema.result.trustedSchemas},meanings=Object.fromEntries(schema.result.usedTrust.map(label=>[label,authorities[label]?trustedSchemaStatement(authorities[label]):schema.context.trusted[label]]));
   const addRoot=(id:string,statement:Formula,rule:string,assumptions:string[],provenance:string,trust:string[]=[])=>{universe.add(id);premises.push(id);roots.push({id,formula:statement,scope:schema.scope,rule,assumptions,provenance,applicable:true,trust,trustStatements:Object.fromEntries(trust.map(root=>[root,meanings[root]]))});};
   for(const label of schema.result.usedAssumptions)addRoot(`assumption:${label}`,schema.assumptions[label],'pollyaxis.kernel::assumption',[label],`${schema.origin}:${label}`);
   const trustStatements=Object.fromEntries(schema.result.usedTrust.map(label=>[label,schema.result!.trustStatements?.[label]??[schema.context.trusted[label]]]));
   for(const label of schema.result.usedTrust)addRoot(`trusted:${label}`,meanings[label],'pollyaxis.kernel::trusted',[],label,[label]);
   const conclusion=`${schema.origin}::conclusion`;universe.add(conclusion);
   const inference:ScopedInference={id:`${schema.origin}@${schema.revision}`,conclusion,premises,formula:schema.target,rule:schema.origin,ruleRevision:schema.revision,ruleReferences:schema.result.usedRules,scope:schema.scope,applicable:true,assumptions:schema.result.usedAssumptions,provenance:schema.provenance.join(':'),domains:[...domains.values()],identities:[...identities].sort(),scopes:[...scopes].sort(),statements:[...statements].sort(([a],[b])=>a.localeCompare(b)).map(([,f])=>f),signatureFacts:[...signatureFacts].sort(([a],[b])=>a.localeCompare(b)).map(([,f])=>f),definitions,trust:schema.result.usedTrust,trustStatements:meanings};
   const snapshot=evaluateEvidence(schema.scope,universe,roots,[inference],{assumptions:schema.assumptions,configuration:schema.revision});
   const trustSchemas=Object.fromEntries(schema.result.usedTrust.flatMap(label=>{const authority=authorities[label];return authority?[[label,{...authority,consumerScopes:[...authority.consumerScopes].sort()}]]:[];}));
   output[schema.origin]={origin:schema.origin,revision:schema.revision,scope:schema.scope,parameters:schema.parameters,genericParameters:schema.genericParameters,declaredAssumptions:schema.assumptions,signatureFacts:schema.signatureFacts,formationDefinitions:Object.fromEntries(Object.entries(formationDefinitions).sort(([a],[b])=>a.localeCompare(b))),conclusion:schema.target,nodes:schema.nodes,target:schema.targetId,rules:schema.result.usedRules??[],trustStatements,trustSchemas,provenance:schema.provenance,snapshot};
  }
  return output;
 }
 private resolveStaticObligation(initial:StaticObligation,interfaces:MathematicalInterface[]):ObligationResolution {
  let o:StaticObligation&{signatureFacts?:Formula[]}=initial;
  const records=this.checks.filter(r=>r.source===o.source),node=this.sourceNode(o.source,o.span),scope=node&&this.graph.nodeScopes.get(node)?.id;
  const retained=(reason:string,proposition?:Formula):ObligationResolution=>({...o,classification:'static-required',status:'retained-conditional',reason,proposition,scope,protectedUse:{source:o.source,span:o.span},provenance:[this.parsed.find(p=>p.source===o.source)?.sourceSha256??'',o.clause]});
  const established=(mechanism:string):ObligationResolution=>({...o,classification:'static-required',status:'established',mechanism,scope,protectedUse:{source:o.source,span:o.span}});
  if(['boolean-proposition-interpretation','invocation-contract','quantified-domain'].includes(o.role)){
   for(const ancestor of this.graph.nodeScopes.keys()){
    if(ancestor.kind!=='quantifier'||this.source(ancestor)!==o.source)continue;
    const [,domain,body]=ancestor.children??[];
    if(!body||!domain||o.span.start<body.span.start||o.span.end>body.span.end)continue;
    const ref=this.domain(domain);
    if(ref&&this.exactEmpty(ref))return established('inactive-typed-empty-quantifier-body');
   }
  }
  if(['operator-applicability','operator-selection'].includes(o.role)){
   const selected=this.staticResult.operators?.find(r=>r.source===o.source&&r.span.start===o.span.start&&r.span.end===o.span.end);
   return selected?.status==='selected'?established('correlated-source-operator-selection'):selected?.status==='conditional'?retained('Exact applicability propagates with the selected callable',all(selected.selections.flatMap(s=>s.obligations.map(x=>x.proposition)))):{...o,status:selected&&['ambiguous','contradictory','refuted','invalid'].includes(selected.status)?'invalid':'unresolved',reason:selected?.reason??'No unique admissible operator meaning'};
  }
  const recursiveResolution=(group:SourceRecursionGroup|undefined):ObligationResolution=>group?.status==='established'?established('exact-source-recursion-certificate'):{...o,status:group&&['invalid','refuted','ambiguous'].includes(group.status)?'invalid':'unresolved',mechanism:'exact-source-recursion-certificate',reason:group?.reason??'No exact source interpretation establishes this recursive obligation',scope,protectedUse:{source:o.source,span:o.span}};
  if(o.role==='recursive-interpretation'){
   const origin=(o.target as {origin?:string}).origin,group=origin?this.recursiveGroup(origin):this.recursion.groups.find(g=>g.sites.some(s=>s.source===o.source&&s.span.start===o.span.start&&s.span.end===o.span.end));
   return recursiveResolution(group);
  }
  if(o.role==='productive-carrier-formation'){
   const finality=sourceRecursionCarrierFinality(this.recursion,this.graph,this.staticResult,o);
   if(finality)return {...established('exact-source-coinductive-carrier-finality'),scope:finality.scope,proposition:finality.statement,
    provenance:[finality.sourceDigest,o.clause,`recursion-target:${finality.targetDigest}`,...finality.usedTrust.map(root=>`trusted:${root}`)]};
   return {...o,status:'unresolved',mechanism:'typed-productive-carrier-formation',reason:'A coinductive carrier requires an independently checked observation or finality interface; a concrete prefix theorem alone does not establish the complete carrier',scope,protectedUse:{source:o.source,span:o.span}};
  }
  if(o.role==='invocation-contract'){
   const groups=this.recursion.groups.filter(group=>group.contractSites.some(s=>s.source===o.source&&s.span.start===o.span.start&&s.span.end===o.span.end));
   if(groups.length)return recursiveResolution(groups.find(group=>group.status!=='established')??groups[0]);
  }
  const later:Record<string,number>={'relationship-formation':10};
  if(later[o.role])return {...o,status:'later-task',task:later[o.role],reason:`Retained for Laboratory Task ${later[o.role]}`};
  if(o.role==='axis-description'&&node?.kind==='axis'){
   if(!node.body)return {...o,status:'invalid',reason:'A source axis requires its exact admitted description'};
   const value=this.nativeValue(node.body);
   if(value?.status==='engine-failure')throw new Error(value.reason??'Axis description evaluation failed');
   if(value?.status==='refuted')return {...o,status:'invalid',reason:value.reason};
   if(value?.status==='established'&&value.value){
    const description=resolveDimensionalObject(value.value,this.dimensionalConsumer(node.body));
    if(description.status==='engine-failure')throw new Error(description.reason??'Axis description admission failed');
    if(description.status==='established')return description.value?.tag==='axis-description'?established('source-axis-description-and-nominal-origin'):{...o,status:'invalid',reason:'The source axis description has the wrong dimensional descriptor'};
    return {...o,status:description.status==='unresolved'?'unresolved':'invalid',reason:description.reason};
   }
   const requirements=this.requirements(node.body),enclosing=this.enclosingContract(node);
   return !requirements.gaps.length&&enclosing?.status==='established'?retained('Source axis description formation remains in its exact enclosing contract',all(requirements.formulas)):{...o,status:'unresolved',reason:value?.reason??(requirements.gaps.join('; ')||'The exact source axis description is not established')};
  }
  if(o.role==='callable-view')return this.callableView(o);
  if(o.role==='clause-formation'&&node?.kind==='applicability-clause'){
   const formed=records.find(r=>r.kind==='formation'&&r.span.start===node.span.start&&r.span.end===node.span.end);
   return formed?.status==='established'?established('explicit-applicability-formation'):{...o,status:formed?.status==='invalid'?'invalid':'unresolved',reason:formed?.reason??'Applicability formation is unresolved'};
  }
  if(o.role==='interface-contract-closure'){
   const target=o.target as {origin?:string;publicOrigins?:string[]},entry=interfaces.find(x=>x.origin===target.origin);
   if(entry){const defects=this.mathematicalInterfaceDefects(entry,target.publicOrigins??[]);if(defects.length){entry.status='invalid';if(node)this.log(node,'interface','D.6.3','invalid','mathematical-interface-closure',{origin:entry.origin,reason:defects.join('; ')});return {...o,status:'invalid',reason:defects.join('; ')};}}
   return entry?.status==='established'?established('mathematical-interface-closure'):{...o,status:entry?.status==='invalid'?'invalid':'unresolved',reason:'Exported mathematical interface is not established'};
  }
  if(o.role==='boolean-proposition-interpretation'){
   const expression=node?.kind==='operator'?[...this.graph.nodeScopes.keys()].filter(n=>n.kind==='operator-chain'&&this.source(n)===o.source&&n.span.start<=o.span.start&&n.span.end>=o.span.end).sort((a,b)=>(a.span.end-a.span.start)-(b.span.end-b.span.start))[0]:node;
   return expression&&(this.form(expression).formula??this.proofForm(expression).formula)?established('formed-classical-proposition'):{...o,status:'unresolved',reason:'Boolean proposition formation is not established'};
  }
  if(o.role==='quantified-domain')return node&&this.form(node).formula?established('exact-typed-quantified-schema'):{...o,status:'unresolved',reason:'Quantified domain or body formation is not established'};
  if(o.role==='record-formation')return established('checked-labelled-product-schema');
  if(o.role==='capture-validity'){
   const captures=(o.target as {origins?:string[]}).origins??[];
   return captures.every(origin=>this.graph.symbols.has(origin))?retained('Capture origins and lexical validity remain attached to the callable', {tag:'atom',origin:`CaptureValidity(${JSON.stringify([scope,captures])})`}):{...o,status:'invalid',reason:'Captured declaration identity is absent'};
  }
  let checked:MathematicalCheck|undefined;
  if(o.role==='callable-contract'||o.role==='provider-interface')checked=records.find(r=>r.kind==='contract'&&r.span.start===o.span.start);
  else if(o.role==='proof-schema')checked=records.find(r=>r.kind==='proof'&&r.span.start===o.span.start);
  else if(o.role==='evidence')checked=records.find(r=>r.kind==='check'&&r.span.start===o.span.start);
  else if(['clause-formation','proof-application','proof-rule-application'].includes(o.role))checked=records.filter(r=>(o.role==='clause-formation'?r.kind==='contract':r.kind==='proof'||r.kind==='check')&&r.span.start<=o.span.start&&r.span.end>=o.span.end).sort((a,b)=>(a.span.end-a.span.start)-(b.span.end-b.span.start))[0];
  if(['invocation-contract','coordinate-indexing'].includes(o.role)&&node){
   const admission=this.sourceCallAdmission(node);if(admission){o={...o,signatureFacts:admission.signatureFacts};if(admission.status!=='established'){
    const enclosing=this.enclosingContract(node),evidence=enclosing?.origin?this.clauseFormationAuthority.get(enclosing.origin):undefined;
    const certified=evidence?.proof.status==='established'&&enclosing?.status==='established'&&admission.status!=='invalid'&&admission.status!=='refuted'&&evidence.target.clauses.some(clause=>clause.source.id===o.source&&clause.source.start<=o.span.start&&clause.source.end>=o.span.end&&clause.admissions.some(site=>site.source===o.source&&site.start===o.span.start&&site.end===o.span.end&&site.origin===admission.origin&&same(site.signatureFacts.map(formulaKey).sort(),admission.signatureFacts.map(formulaKey).sort())));
    if(certified)return {...established('independent-simultaneous-clause-formation-use'),signatureFacts:admission.signatureFacts,provenance:[formulaKey(evidence!.goal),...evidence!.proof.usedTrust]};
    return {...o,classification:'static-required',status:admission.status==='refuted'?'invalid':admission.status,signatureFacts:admission.signatureFacts,mechanism:'source-signature-admission',scope,protectedUse:{source:o.source,span:o.span},reason:admission.reason};
   }}
   const requirements=this.requirements(node),enclosing=this.enclosingContract(node);
   const decisions=requirements.formulas.map(f=>this.decide(f));
   if(requirements.gaps.length)return {...o,status:'unresolved',reason:requirements.gaps.join('; ')};
   // An admitted callable retains its schema, but a supplied check belongs to this use.
   if(scope&&!decisions.some(d=>d.status==='refuted'||d.status==='contradictory')){const runtime=this.runtimeResolution(o,all(requirements.formulas),scope);if(runtime)return runtime;}
   if(enclosing?.status==='established')return retained('Invocation and its activation guard remain in the checked enclosing contract',all(requirements.formulas));
   const parent=records.filter(r=>['check','proof'].includes(r.kind)&&r.span.start<=o.span.start&&r.span.end>=o.span.end).sort((a,b)=>(a.span.end-a.span.start)-(b.span.end-b.span.start))[0];
   if(parent?.status==='established')return established(parent.mechanism);
   if(decisions.every(x=>x.status==='established'))return established('source-invocation-requirements');
   const owner=[...this.graph.nodeScopes.keys()].find(n=>this.source(n)===o.source&&n.kind==='let'&&n.span.start<=o.span.start&&n.span.end>=o.span.end);
   if(owner)return retained('Pure value observation retains its invocation conditions',all(requirements.formulas));
   return {...o,status:decisions.some(d=>d.status==='refuted'||d.status==='contradictory')?'invalid':'unresolved',proposition:all(requirements.formulas),scope,reason:'Invocation requirements are not discharged'};
  }
  if(!checked)return {...o,status:'unresolved',reason:'No admitted mathematical rule discharges this obligation'};
  if(checked.status==='established'){
   if(o.role==='callable-contract'&&checked.published?.length)return retained('The checked interface retains its declared and inferred caller requirements',all(checked.published));
   if(o.role==='evidence'&&checked.mechanism==='conditional-source-check')return retained('Local check is established under the containing callable contract',checked.formula);
   return established(checked.mechanism);
  }
  if(checked.status==='unresolved'&&checked.formula&&scope&&checked.mechanism!=='source-signature-admission'){
   const needed=checked.mechanism==='source-obligation-discharge'&&checked.requirements?.length?all(checked.requirements):checked.formula;
   if(formulaEqual(needed,checked.formula)||this.decide({tag:'implies',left:needed,right:checked.formula}).status==='established'){const runtime=this.runtimeResolution(o,needed,scope);if(runtime)return runtime;}
  }
  return {...o,status:checked.status==='unresolved'?'unresolved':'invalid',mechanism:checked.mechanism,proposition:checked.formula,scope,reason:checked.reason};
 }
 run():MathematicalResult {
  const items:SyntaxNode[]=[];const visited=new Set<SyntaxNode>();
  const inactive=new Set<SyntaxNode>();
  const visit=(n:SyntaxNode,enabled=true)=>{
   if(visited.has(n))return;
   visited.add(n);items.push(n);
   if(!enabled&&n.kind==='check')inactive.add(n);
   const test=n.kind==='if'&&n.children?.[0]&&clean(n.children[0]);
   const omitted=test&&test.kind==='literal'&&test.literalKind==='BOOLEAN'?(test.value==='true'?2:1):-1;
   for(const [i,c] of (n.children??[]).entries())visit(c,enabled&&i!==omitted);
  };
  for(const p of this.parsed)for(const n of p.items)visit(n);
  // Dependency traversal checks schemas independently of source declaration order.
  for(const n of items)if(n.kind==='operator-declaration')this.analyseApplicability(n);
  const contractStart=this.checks.length,diagnosticStart=this.diagnostics.length;
  for(const n of items)if(['fn','predicate','operation','operator-declaration','lambda'].includes(n.kind)||n.kind==='external'&&n.category!=='type')this.analyseContract(n);
  for(const n of this.graph.nodeScopes.keys())if(n.kind==='callable-descriptor'&&n.contract)this.analyseContract(n);
  const contractCount=this.checks.length-contractStart,diagnosticCount=this.diagnostics.length-diagnosticStart;
  for(const n of items)if(n.kind==='proof')this.analyseProof(n);
  for(const n of items)if(n.kind==='external-evidence')this.analyseExternalEvidence(n);
  const independentChecks=new Map<SyntaxNode,MathematicalCheck>();
  for(const n of items)if(n.kind==='check'){
   if(inactive.has(n)){
    // Static formation still applies. An unreachable occurrence proves nothing.
    this.log(n,'check','D.4.4/F.6','established','inactive-literal-source-check');
    continue;
   }
   const prior=this.checks.length;this.analyseCheck(n);
   const recorded=this.checks.slice(prior).find(record=>record.kind==='check'&&record.source===this.source(n)&&record.span.start===n.span.start&&record.span.end===n.span.end);
   if(recorded)independentChecks.set(n,recorded);
   if(n.body&&this.checks.some(c=>c.kind==='check'&&c.source===this.source(n)&&c.span.start===n.span.start&&c.status!=='established')){
    const value=this.nativeValue(n.body);
    if(value?.status==='refuted'&&value.reason?.startsWith('Operator applicability:'))this.diagnostics.push(diagnostic(this.source(n),n.body.span,'E_OPERATOR_INAPPLICABLE','applicability','established-invalidity',value.reason));
   }
  }
  // E.8/D.8.1: source checks were analysed before this second recursion
  // inspection. A source proposition proved independently of the recursive
  // interpretation may justify the checked body. A conditional check is not
  // unconditional evidence; a trusted recursion premise is not a source proof.
  const admittedCheck=(node:SyntaxNode):'established'|'invalid'|'unresolved'=>{
   const record=independentChecks.get(node);
   if(!record?.formula)return 'unresolved';
   const budget={maxAtoms:this.options.maxAtoms??16};
   if(entail([],{tag:'not',arg:record.formula},budget).status==='established')return 'invalid';
   if(record.status!=='established')return 'unresolved';
   if(entail([],record.formula,budget).status==='established')return 'established';
   if(!['verified-source-proof','external-evidence-use','source-primitive-proof'].includes(record.mechanism))return 'unresolved';
   const enclosing=this.enclosingContract(node);
   return !(record.assumptions?.length||record.requirements?.length||enclosing?.published?.length)?'established':'unresolved';
  };
  // Do not feed the refreshed contracts back into independent proof checking.
  if(this.recursion.groups.length&&independentChecks.size){
   const initial=this.recursion;
   this.recursion=inspectSourceRecursion(this.graph,this.staticResult,this.options.recursion??{},admittedCheck);
   if(this.recursion.groups.some((group,i)=>group.status==='established'&&initial.groups[i]?.status!=='established')){
    this.contracts.clear();
    // Proof discovery may have occurred inside the first contract pass.
    // Retain those roots and their diagnostics during the one-way refresh.
    const refresh=new Set(this.checks.slice(contractStart,contractStart+contractCount).filter(r=>r.kind==='contract'||r.kind==='observation'));
    for(let i=diagnosticStart+diagnosticCount-1;i>=diagnosticStart;i--){
     const d=this.diagnostics[i];
     if([...refresh].some(r=>r.source===d.primary.source&&r.span.start===d.primary.span.start&&r.span.end===d.primary.span.end&&d.evidence?.some(e=>typeof e==='object'&&e!==null&&'mechanism' in e&&e.mechanism===r.mechanism)))this.diagnostics.splice(i,1);
    }
    for(let i=contractStart+contractCount-1;i>=contractStart;i--)if(refresh.has(this.checks[i]))this.checks.splice(i,1);
    this.recursiveDemandObservers.clear();
    for(const n of items)if(['fn','predicate','operation','operator-declaration','lambda'].includes(n.kind)||n.kind==='external'&&n.category!=='type')this.analyseContract(n);
    for(const n of this.graph.nodeScopes.keys())if(n.kind==='callable-descriptor'&&n.contract)this.analyseContract(n);
   }
  }
  for(const group of this.recursion.groups){
   if(group.status==='engine-failure')throw new Error(group.reason??'Recursive interpretation checking failed');
   for(const site of group.sites){
    const node=this.sourceNode(site.source,site.span);if(!node)continue;
    this.log(node,'interpretation','D.8.1–D.8.9',group.status==='established'?'established':group.status==='unresolved'?'unresolved':group.status==='refuted'?'refuted':'invalid','exact-source-recursion-certificate',{origin:group.id,reason:group.reason,assumptions:group.verification?.usedAssumptions,trust:group.verification?.usedTrust});
   }
  }
  for(const gap of this.recursion.capabilityGaps)this.gaps.add(gap);
  this.checks.sort((a,b)=>a.source.localeCompare(b.source)||a.span.start-b.span.start||a.kind.localeCompare(b.kind));
  this.diagnostics.sort((a,b)=>a.primary.source.localeCompare(b.primary.source)||a.primary.span.start-b.primary.span.start||a.code.localeCompare(b.code));
  const interfaces=this.publicInterfaces();this.exposePublicAbstractions(interfaces);
  const obligations=this.staticResult.obligations.map(o=>this.resolveStaticObligation(o,interfaces)),sourceEvidence=this.sourceEvidence(),evidenceTransfers=(this.options.evidenceTransfers??[]).map(request=>verifyEvidenceTransfer(request.record,request.source,request.target,request.verification));
  const staticInvalid=this.staticResult.status==='invalid',mathInvalid=this.checks.some(x=>x.status==='invalid'||x.status==='refuted'||x.status==='contradictory')||obligations.some(x=>x.status==='invalid')||evidenceTransfers.some(x=>x.status==='invalid');
  const unresolved=this.staticResult.status==='unresolved'||this.checks.some(x=>x.status==='unresolved'&&!obligations.some(o=>o.source===x.source&&o.span.start===x.span.start&&o.status==='runtime-deferred'))||obligations.some(x=>x.status==='unresolved')||evidenceTransfers.some(x=>x.status==='unresolved');
  const status=this.staticResult.status==='engine-failure'?'engine-failure':staticInvalid||mathInvalid?'invalid':unresolved?'unresolved':'checked';
  const mathematicalAdmission:MathematicalAdmission={status:status==='checked'?'admitted':status,scope:'Task 7 mathematical schemas, Task 8 operator and dimensional contracts, and Task 9 recursive interpretations',staticRequired:obligations.filter(x=>x.status==='established').map(x=>x.id),conditional:obligations.filter(x=>x.status==='retained-conditional').map(x=>x.id),runtimeDeferred:obligations.filter(x=>x.status==='runtime-deferred').map(x=>x.id),laterTasks:obligations.filter(x=>x.status==='later-task').map(x=>({id:x.id,task:x.task!}))};
  return {profile:this.staticResult.profile,status,semanticAdmission:'not-checked',mathematicalAdmission,interfaces,sourceEvidence,evidenceTransfers,recursion:this.recursion,recursiveObservations:this.recursiveObservations,static:this.staticResult,checks:this.checks,obligations,diagnostics:[...this.staticResult.diagnostics,...this.diagnostics],capabilityGaps:[...this.gaps].sort(),checkedLayers:[...this.staticResult.checkedLayers,'source-contracts-and-proposition-formation','typed-scoped-proof-kernel','source-observation-equations','mathematical-interface-admission','scoped-evidence-maintenance-and-transfer','correlated-operator-selection-and-invocation','typed-dimensional-observation-and-correspondence','source-recursion-and-interpretation-certificates'],pendingLayers:['effect-and-collective-execution']};
 }
}
export function analyseMathematics(parsed:SourceProcessingResult[],environment:InterfaceEnvironment=standardInterfaces(),options:MathematicalOptions={}):MathematicalResult {
 environment=snapshotInterfaces(environment);
 let checked=checkProgramme(parsed,environment,options);
 try{
  if(parsed.some(p=>p.groupings.some(g=>g.node.children?.some(n=>n.kind==='operator'&&!['not','and','or','implies'].includes(n.value??''))))){
   const sourceChecker=new MathematicalChecker(parsed,checked,environment,options);
   checked=checkProgramme(parsed,environment,{...options,operatorResolver:request=>sourceChecker.resolveSourceOperator(request)});
  }
  const checker=new MathematicalChecker(parsed,checked,environment,options),result=checker.run();checker.retainExecutionObligations(result.obligations);retainRelationOrigins(checker.graph,checker.staticResult);checkedEvaluators.set(result,checker);return result;
 }
 catch(error){const site=error instanceof LocatedProofFailure?error.site:undefined;const failure=diagnostic(site?.source??'mathematical-engine',site?.span??{start:0,end:0,line:1,column:0},'E_MATH_ENGINE','engine','engine-failure',error instanceof Error?error.message:String(error));return {profile:checked.profile,status:'engine-failure',semanticAdmission:'not-checked',mathematicalAdmission:{status:'engine-failure',scope:'Task 7 mathematical schemas, Task 8 operator and dimensional contracts, and Task 9 recursive interpretations',staticRequired:[],conditional:[],runtimeDeferred:[],laterTasks:[]},interfaces:[],sourceEvidence:{},evidenceTransfers:[],recursion:{schema:'pollyaxis.source-recursion/1',status:'engine-failure',groups:[],capabilityGaps:[]},recursiveObservations:[],static:checked,checks:[],obligations:[],diagnostics:[...checked.diagnostics,failure],capabilityGaps:[],checkedLayers:[],pendingLayers:['mathematical-analysis-interrupted']};}
}
export async function processMathematics(inputs:{id:string;source:string|Uint8Array}[],tables:Unicode18Tables,environment:InterfaceEnvironment=standardInterfaces(),options:SourceOptions&MathematicalOptions={}):Promise<MathematicalResult> {
 const parsed=await prepareProgrammeSources(inputs,tables,environment,options);
 return analyseMathematics(parsed,environment,options);
}
