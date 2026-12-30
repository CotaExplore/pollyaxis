/** Exact simultaneous integer equations. Each row ends in its right-hand side.
 * The vectors in directions are columns, with one independent Z parameter each.
 * See evidence/task38/proof.md for the induction and complete projection law.
 */
export type IntegerFibre = {base: bigint[]; directions: bigint[][]};
const dot = (a: bigint[], b: bigint[]) => a.reduce((s,x,i) => s+x*b[i],0n);
const combine = (a: bigint[], u: bigint, b: bigint[], v: bigint) => a.map((x,i) => u*x+v*b[i]);

function bezout(a: bigint, b: bigint) {
 let u=1n, v=0n, r=0n, s=1n;
 while (b!==0n) {
  const q=a/b;
  [a,b]=[b,a-q*b];
  [u,r]=[r,u-q*r];
  [v,s]=[s,v-q*s];
 }
 return a<0n ? [-a,-u,-v] : [a,u,v];
}

export function integerFibre(n: number, rows: bigint[][]): IntegerFibre|null {
 if (!Number.isSafeInteger(n)||n<0) throw new RangeError('Invalid dimension');
 let base=Array<bigint>(n).fill(0n);
 const directions=base.map((_,i) => base.map((_,j) => i===j ? 1n as bigint : 0n));
 for (const row of rows) {
  if (row.length!==n+1) throw new RangeError('Equation width differs from its carrier');
  const normal=row.slice(0,n), residual=row[n]-dot(normal,base);
  let pivot=directions.length ? dot(normal,directions[0]) : 0n;
  for (let j=1;j<directions.length;j++) {
   const a=directions[0], b=directions[j], c=dot(normal,b);
   if (c===0n) continue;
   const [g,u,v]=bezout(pivot,c);
   // This integral change of coordinates has determinant +1.
   directions[0]=combine(a,u,b,v);
   directions[j]=combine(a,-c/g,b,pivot/g);
   pivot=g;
  }
  if (pivot===0n) {
   if (residual!==0n) return null;
   continue;
  }
  if (residual%pivot!==0n) return null;
  base=combine(base,1n,directions.shift()!,residual/pivot);
 }
 return {base,directions};
}
