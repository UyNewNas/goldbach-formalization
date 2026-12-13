#!/usr/bin/env node
// Exact independent BigInt replay of the fullQ80 arithmetic.
// Not a Lean execution or a proof of the integral/parent binding.
const fs = require("node:fs");
const crypto = require("node:crypto");
const path = process.argv[2] || "ImbalancedChen/Certificates/PairedV2FullMaskData.lean";
const raw = fs.readFileSync(path);
const blob = crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
if(blob !== "7371a3b91c8739d0479681e023087800f4cde871") throw Error("mask blob mismatch");
const first=raw.toString("utf8").match(/!\[([\d,\s]+)\]/)[1].split(",").map(Number);
const Q=1n<<80n,L=122880000n,a=10248192n,mu=24000000n,dt=9765n,du=16464n;
const fl=(n,d)=>{if(d<=0n)throw Error("denominator");return n>=0n?n/d:-((-n+d-1n)/d)};
const ce=(n,d)=>-fl(-n,d);
const pt=(n,d=1n)=>[fl(n*Q,d),ce(n*Q,d)];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[1],x[1]-y[0]];
const mul=(x,y)=>{const c=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];return[fl(c.reduce((a,b)=>a<b?a:b),Q),ce(c.reduce((a,b)=>a>b?a:b),Q)]};
function atanh(lo,hi){
  const sq=[fl(lo*lo,Q),ce(hi*hi,Q)];
  if(lo<0n||hi>=Q||sq[1]>=Q)throw Error("guard");
  let p=[lo,hi],s=[0n,0n];
  for(let j=0;j<32;j++){s=add(s,[fl(p[0],BigInt(2*j+1)),ce(p[1],BigInt(2*j+1))]);p=mul(p,sq)}
  return [2n*s[0],2n*s[1]+ce(2n*p[1]*Q,65n*(Q-sq[1]))];
}
const l2=atanh(Q/3n,ce(Q,3n));
function logPoint(x){
  if(x<=0n)throw Error("log domain");
  if(x===Q)return[0n,0n];
  const k=BigInt(x.toString(2).length-1)-80n;let lo,hi;
  if(k>=0n){lo=x/(1n<<k);hi=ce(x,1n<<k)}else{lo=hi=x<<(-k)}
  if(lo<Q)throw Error("range");
  const y=atanh(fl((lo-Q)*Q,hi+Q),ce((hi-Q)*Q,lo+Q));
  return add(y,k>=0n?[k*l2[0],k*l2[1]]:[k*l2[1],k*l2[0]]);
}
function logI(n,d){let p=pt(n,d);return[logPoint(p[0])[0],logPoint(p[1])[1]]}
const t=Array.from({length:513},(_,i)=>mu+BigInt(i)*dt),u=Array.from({length:513},(_,i)=>a+BigInt(i)*du);
const lt=Array.from({length:512},(_,i)=>logI(t[i+1],t[i]));
const lu=Array.from({length:512},(_,j)=>logI(u[j+1],u[j])),la=u.map(x=>logI(x,a));
const br=lu.map((x,j)=>sub(add(mul(pt(L,a),x),mul(pt(L,u[j+1]),add(pt(2n),la[j+1]))),mul(pt(L,u[j]),add(pt(2n),la[j]))));
const ts=lt.map(x=>mul(pt(8452171n,10000000n),x));
let sums=[[0n,0n],[0n,0n]],counts=[0,0],min=Q;
for(let i=326;i<512;i++)for(let j=first[i-326];j<512;j++){
  const g=+(57n*(L/32n)-5n*t[i]-2n*u[j]>4n*a);
  counts[g]++;const y=mul(ts[i],br[j]);sums[g]=add(sums[g],y);if(y[0]<min)min=y[0];
}
const pass=sums.map((s,i)=>s[0]*1000000000n>Q*[2095161n,3799514n][i]);
if(counts[0]!==6091||counts[1]!==11481||!pass.every(Boolean)||min<0n)throw Error("certificate failed");
console.log(JSON.stringify({status:"INDEPENDENT_Q80_INTEGER_REPLAY_PASS",blob,counts,Q:String(Q),bounds:sums.map(s=>s.map(String)),pass,min:String(min),lean_kernel:"NOT_RUN"},null,2));
