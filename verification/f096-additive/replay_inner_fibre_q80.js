#!/usr/bin/env node
// Exact independent BigInt replay of the original pairedQ80 inner-fibre arithmetic.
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
const tf=Array.from({length:186},(_,k)=>mul(pt(8452171n,100000000n),logI(t[k+327],t[k+326])));
const uf=Array.from({length:191},(_,k)=>logI(u[k+322],u[k+321]));
const br=new Map();
function bracket(n){
  const key=String(n);
  if(!br.has(key))br.set(key,sub(pt(L,a),mul(pt(13n*L,n),add(pt(1n),logI(n,13n*a)))));
  return br.get(key);
}
let sum=[0n,0n],cut=0,count=0,min=Q;
const strips=[];
for(let i=326;i<512;i++){
  let strip=[0n,0n];
  for(let j=first[i-326];j<512;j++){
    const z=3n*(L-t[i+1]-u[j+1]),n=z<13n*u[j]?z:13n*u[j];
    if(z<13n*u[j])cut++;
    const y=mul(mul(tf[i-326],uf[j-321]),bracket(n));
    strip=add(strip,y);count++;if(y[0]<min)min=y[0];
  }
  strips.push(strip[0]);sum=add(sum,strip);
}
const pass=sum[0]*10n**20n>55858378943374979n*Q;
if(count!==17572||!pass||min<0n)throw Error("inner certificate failed");
console.log(JSON.stringify({status:"INDEPENDENT_Q80_INNER_INTEGER_REPLAY_PASS",blob,count,active_cutoff:cut,distinct_z:br.size,Q:String(Q),lower:String(sum[0]),upper:String(sum[1]),minimum_row_lower:String(min),strict_historical_endpoint:pass,strip_lower:strips.map(String),lean_kernel:"NOT_RUN"},null,2));
