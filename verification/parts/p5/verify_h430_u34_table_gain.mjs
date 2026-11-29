#!/usr/bin/env node
// P5.6 h34. Deterministic, exact rational interval audit for the original
// U3/U4 H248->H430 table gain. NO floating-point comparisons.
// This is an EXTERNAL numerical verifier, not a Lean theorem or AP/count licence.
// Run from repository root:
//   node verification/parts/p5/verify_h430_u34_table_gain.mjs [repo-root]
import {readFileSync} from "node:fs";
import {resolve} from "node:path";
import {createHash} from "node:crypto";
const pinned = {
  "ImbalancedChen/Part5AdoptedUpperTableData.lean": "05cb106e895c37867be8de12520019db30d3c7e5",
  "ImbalancedChen/P5OriginalCoefficientArithmetic.lean": "6836653337106815e5a2fe2bde6691d7689a136e",
  "ImbalancedChen/Part5UpperTableLookup.lean": "e23221849dc023139ffd5bd8d1a0f31b4f6ce041",
  "ImbalancedChen/Part5OriginalUpsilon5FloorKernel.lean": "78e5079f4c8af61d3ea7ffc756f1db9a5042a9e4",
  "ImbalancedChen/VariableEnvelope.lean": "bd8c3bca6059699daa18089a86c511aa4f48bcc3",
  "ImbalancedChen/Part5OriginalUpsilon5CausalDictionary.lean": "ca9684b6a8faeaf9daddfc769057d414968afb8a",
  "ImbalancedChen/Part5OriginalU34H430Integrable.lean": "c3ae404aebe0702fb2a7b6c8431d422f4c607c8c"
};
function readPinned(root,path){
  const content=readFileSync(resolve(root,path),"utf8");
  const gitBlob=createHash("sha1").update("blob "+Buffer.byteLength(content))
    .update(Buffer.from([0])).update(content).digest("hex");
  if(gitBlob!==pinned[path])throw Error("source drift: "+path+" "+gitBlob+" expected "+pinned[path]);
  return content;
}
function auditTableGain(tableText,budgetText){
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a;};
  function q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("division by zero");if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return {n:n/g,d:d/g};}
  const add=(x,y)=>q(x.n*y.d+y.n*x.d,x.d*y.d);
  const sub=(x,y)=>q(x.n*y.d-y.n*x.d,x.d*y.d);
  const mul=(x,y)=>q(x.n*y.n,x.d*y.d);
  const div=(x,y)=>q(x.n*y.d,x.d*y.n);
  const cmp=(x,y)=>x.n*y.d<y.n*x.d?-1:x.n*y.d>y.n*x.d?1:0;
  const loDiv=(n,d)=>n>=0n?n/d:(n-d+1n)/d;
  const hiDiv=(n,d)=>n>=0n?(n+d-1n)/d:n/d;
  const N=16,S=10n**60n,Z=q(0),O=q(1),TWO=q(2),FIVE=q(5),FIFTY=q(50),D80=2n**80n;
  function getArray(label){
    const pos=tableText.indexOf(`def ${label} : Fin 200 → ℤ :=`);
    if(pos<0)throw Error("missing "+label);
    const begin=tableText.indexOf("![",pos)+2,end=tableText.indexOf("]",begin);
    const a=tableText.slice(begin,end).match(/\d+/g)?.map(BigInt)||[];
    if(a.length!==200)throw Error("bad array length "+label+":"+a.length);
    return a;
  }
  const A=getArray("H248Numerators"),B=getArray("H430Numerators"),D=A.map((v,i)=>B[i]-v);
  if(D.some(v=>v<=0n))throw Error("H430 not strictly above H248");
  const knot=x=>x[49]<x[50]?x[49]:x[50],dKnot=knot(B)-knot(A);
  if(dKnot<=0n)throw Error("clamp-knot difference not positive");
  const saved=budgetText.match(/def table248to312 : ℝ := (\d+) \/ (\d+)\s+def table312to430 : ℝ := (\d+) \/ (\d+)/m);
  if(!saved)throw Error("missing original two-stage saving");
  const required=mul(q(4),add(q(saved[1],saved[2]),q(saved[3],saved[4])));
  const a=q(417,5000),mu=q(25,128),tail=q(57,224),end4=q(59,250);
  const segments=[
    ["U3.main.A",a,mu,q(1,2),q(-1,2)],
    ["U3.main.C",mu,tail,q(57,64),q(-5,2)],
    ["U3.tail",tail,q(1,3),q(1,2),q(-1)],
    ["U4.main.A",a,mu,q(1,2),q(-1,2)],
    ["U4.main.C",mu,end4,q(57,64),q(-5,2)]
  ];
  function encloseLog(R){
    if(cmp(R,O)<=0)throw Error("expected log argument >1");
    const x=div(sub(R,O),add(R,O));if(x.n<=0n||x.n>=x.d)throw Error("atanh domain");
    let n=x.n,d=x.d,L=0n,U=0n;
    for(let k=0;k<N;k++){
      const z=loDiv(S*n,d*BigInt(2*k+1));
      L+=2n*z;U+=2n*(z+1n);
      n*=x.n*x.n;d*=x.d*x.d;
    }
    // Tail <= 2*x^(2*N+1)/((2*N+1)*(1-x*x)).
    U+=hiDiv(S*2n*n*x.d*x.d,BigInt(2*N+1)*d*(x.d*x.d-x.n*x.n));
    return [L,U];
  }
  const format=n=>{let sign="";if(n<0n){sign="-";n=-n;}const t=n.toString().padStart(61,"0");return sign+t.slice(0,-60)+"."+t.slice(-60);};
  let GL=0n,GU=0n,subintervals=0,nonzero=0;
  const pieces=[];
  for(const [name,L,U,alpha,beta] of segments){
    const pts=[L,U];
    for(let j=50;j<=200;j++){
      const t=div(sub(mul(a,add(O,q(j,50))),alpha),beta);
      if(cmp(t,L)>0&&cmp(t,U)<0)pts.push(t);
    }
    pts.sort(cmp);
    let partL=0n,partU=0n,count=0;
    for(let i=0;i+1<pts.length;i++){
      const l=pts[i],u=pts[i+1];if(cmp(l,u)>=0)throw Error("bad partition");
      subintervals++;
      const r=add(alpha,mul(beta,div(add(l,u),TWO)));
      if(cmp(r,Z)<=0)throw Error("non-positive residual");
      const s=div(r,a);
      let delta;
      if(cmp(s,TWO)<=0)delta=dKnot; // max-two clamp has positive measure: keep knot min.
      else if(cmp(s,FIVE)>=0)delta=0n;
      else{
        const index=mul(sub(s,O),FIFTY),i0=loDiv(index.n,index.d);
        if(i0<50n||i0>199n)throw Error("bad floor-cell index");
        delta=D[Number(i0)];
      }
      if(delta===0n)continue;
      const rl=add(alpha,mul(beta,l)),ru=add(alpha,mul(beta,u));
      if(cmp(rl,Z)<=0||cmp(ru,Z)<=0)throw Error("bad residual endpoint");
      const R=mul(div(u,l),div(rl,ru));
      const [logL,logU]=encloseLog(R);
      const factorN=4n*delta*alpha.d,factorD=D80*alpha.n;
      partL+=loDiv(factorN*logL,factorD);
      partU+=hiDiv(factorN*logU,factorD);
      count++;nonzero++;
    }
    if(partL>partU)throw Error("inverted interval");
    GL+=partL;GU+=partU;
    pieces.push({piece:name,cells:count,lower:format(partL),upper:format(partU)});
  }
  const margin=q(163,10n**33n); // 1.63e-31
  const tgtMargin=add(required,margin);
  const pass=GL*tgtMargin.d>tgtMargin.n*S;
  return {pass,strict_gt_original:GL*required.d>required.n*S,
    strict_margin_gt_1p63e_minus31:pass,
    table_entries:200,all_entries_strictly_increased:true,
    min_numerator_delta:D.reduce((x,y)=>x<y?x:y).toString(),
    clamp_knot_delta:dKnot.toString(),
    total_subintervals:subintervals,active_subintervals:nonzero,
    log_terms:N,integer_scale:"10^60",
    lower:format(GL),upper:format(GU),
    original_target_rounded_down:format(loDiv(required.n*S,required.d)),
    original_target_exact:{numerator:required.n.toString(),denominator:required.d.toString()},
    segments:pieces};
}
const root=process.argv[2]||process.cwd();
const data=Object.fromEntries(Object.keys(pinned).map(path=>[path,readPinned(root,path)]));
const result=auditTableGain(data["ImbalancedChen/Part5AdoptedUpperTableData.lean"],
 data["ImbalancedChen/P5OriginalCoefficientArithmetic.lean"]);
console.log(JSON.stringify({scope:"EXTERNAL numerical integral inequality only",pinned,result},null,2));
if(!result.pass||result.active_subintervals!==219||result.table_entries!==200)process.exit(1);
