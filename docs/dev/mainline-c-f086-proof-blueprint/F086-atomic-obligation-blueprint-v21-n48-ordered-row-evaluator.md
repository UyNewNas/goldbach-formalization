# F086 V21 — exact n48 ordered row evaluator, low-domain directed aggregate
Baseline 511d9590cc4bc93bf6f2950c46e6f64c8e9b2a11. Design only. Same a,h,d,K,C,H248,n48; no Lean changes or builds. V19 H248 numeric sufficiency retained, V20 actual omega grid reused. This independently evaluates original ordered bins, not original witness identity.

## Exact geometry and row cost
Common coordinate denominator D=1920000. Low endpoints 160128+2744*i, high 291840+3360*i, i=0..48. All endpoints divisible by 8; cap pieces and full/selected tests exact integers. For selected mask m, right cap (57D/64-3*s_hi/2) minus any gate is coordinatewise nonincreasing; check at all-high. Left cap minus full-square j has minimum D/2+s_lo/2+sum_{selected i<=j}(hi_i-lo_i)/2-full_j(hi), since selected slots in gate have nonpositive coefficients and outside gate positive. Left cap minus selected remaining square on unselected j has minimum D/2+s_hi/2-[s_hi+sum previous unselected hi_i+2 hi_j]. Check strict positive, plus cap>1/2. W test at high: x_hi<25D/128, cap B(z_hi)>max(D/2,full squares at high,(D+x_hi)/2). These reproduce all strict affine inequalities on the closed rectangle, including repeated bins. Not a test of nonaffine expressions solely at vertices. The original W gate v(x)=(1+x)/2 on x<mu.
Every residual cap-S is min of affine functions whose coefficients are negative, hence coordinatewise decreasing. Ratio by positive smallest coordinate w is decreasing wherever residual positive; thus exact lower/upper at high/low corners. Clamp at2 and choose minimum of all closed overlapping frozen H248 cells (including knot neighbors). Compute indices via ceil(50*(smin-1))-1 and floor(50*(smax-1)); exact integer rational quotient (in implementation Number products all integers <2^53, quotient floor/ceil exact for these bounded denominators, prove via integer division in Lean). H remains original frozen array, not V19 stronger witness.
Ordered log masses and inverse-z moments via V1 finite alternating polynomials degree15/16 (upper even, lower odd), Q80 outward operations. Bin log atanh 24 terms plus exact tail, powers directed. All repeated blocks preserve actual ordering. Strict row ordinary upper via 16 tensor chord barycentric masses, V1 formula; tied row constant reciprocal maximum times exact ordered mass. All eligible candidates checked; for strict row choose one by approximate score, then compute its upper exactly; selection heuristic never supplies a bound. Switch actual omega query over closed intersecting cells of V20, range max, Q112 to Q80 upward. Reference per row lower, subtract min certified cost upper, max zero. Per row floor Q80, sum integers; no floating proof. The sum is an independent directed lower saving, no claim exactly reproduces historical row choices.
## Executed low-domain result
```json
{"kind":"low","from":0,"to":48,"rows":249900,"wins":105655,"eligible":127403,"total":"54662295293760222781200","diagnostic":0.045215590904647066,"hist":[144245,7656,0,1354,0,1167,14311,0,0,2367,18277,0,60523,0,0,0,0]}
```
Original low saving 27331146559517734089717/2^79. Independent low result expressed Q80; compare with original low target by integer multiplication. Full target S48 not yet tested until high domain executed. No claim that low result alone proves B48.
## Reproducible evaluator
Inputs H=200 frozen integer strings, omegaCode=V20 original code block (Q112 actual grid). Run one low or high x-index range, no overlap. 
```javascript

const Q=2n**80n, D=1920000, DB=BigInt(D), QN=Number(Q), Knum=67619n,Kden=10000n,Cnum=70893n,Cden=125000n;
const ceil=(a,b)=>(a+b-1n)/b;
const mulL=(a,b)=>a*b/Q,mulU=(a,b)=>ceil(a*b,Q);
const fact=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f};
const bins=Array.from({length:96},(_,i)=>i<48?[160128+2744*i,160128+2744*(i+1)]:[291840+3360*(i-48),291840+3360*(i-47)]);
function logI(l,u){const n=BigInt(u-l),d=BigInt(u+l);let p=n,q=d,L=0n,U=0n;for(let i=0;i<24;i++){let k=BigInt(2*i+1);L+=2n*p*Q/(q*k);U+=ceil(2n*p*Q,q*k);p*=n*n;q*=d*d}U+=ceil(2n*p*Q*d*d,49n*q*(d*d-n*n));return[L,U]}
const log=bins.map(([l,u])=>logI(l,u));
const mass=bins.map((_,i)=>{let L=Q,U=Q,out=[[Q,Q]];for(let k=1;k<=4;k++){L=mulL(L,log[i][0]);U=mulU(U,log[i][1]);out.push([L/fact(k),ceil(U,fact(k))])}return out});
const mom=bins.map(([l],i)=>{let out={};for(let r=0;r<=2;r++)for(let s=0;s<=1;s++){let m=r+s+1,PL=Q,PU=Q;for(let j=0;j<m;j++){PL=mulL(PL,log[i][0]);PU=mulU(PU,log[i][1])}let L=0n,U=0n;for(let n=0;n<=16;n++){let num=fact(s+n)*DB,den=fact(s)*fact(n)*fact(m+n)*BigInt(l);let tL=PL*num/den,tU=ceil(PU*num,den);if(n%2===0){if(n<16)L+=tL;U+=tU}else{L-=tU;U-=tL}PL=mulL(PL,log[i][0]);PU=mulU(PU,log[i][1])}if(L<0n)throw Error("moment negative");out[r+","+s]=[L,U]}return out});
const bary=bins.map(([l,u],i)=>[ceil(BigInt(u)*log[i][1],BigInt(u-l))-Q,Q-BigInt(l)*log[i][0]/BigInt(u-l)]);
const baryN=bary.map(x=>x.map(v=>Number(v)/QN));
function measures(ids){let ML=Q,MU=Q,JL=Q,JU=Q;for(let k=0;k<4;){let end=k+1;while(end<4&&ids[end]===ids[k])end++;let m=mass[ids[k]][end-k];ML=mulL(ML,m[0]);MU=mulU(MU,m[1]);let j=k<=2&&2<end?mom[ids[k]][(2-k)+","+(end-3)]:m;JL=mulL(JL,j[0]);JU=mulU(JU,j[1]);k=end}return[ML,MU,JL,JU]}
const hmin=Array.from({length:200},(_,i)=>{let v=BigInt(H[i]);return Array.from({length:200-i},(_,j)=>{let n=BigInt(H[i+j]);if(n<v)v=n;return v})});
function lookup(Lmin,Lmax,wlo,whi){let lnum=Math.max(2*whi,Lmin),unum=Math.max(2*wlo,Lmax);let i=Math.max(0,Math.ceil(50*(lnum-whi)/whi)-1),j=Math.min(199,Math.floor(50*(unum-wlo)/wlo));if(i>j||j>=100)throw Error("H interval outside");return hmin[i][j-i]}
const omega=new Function(omegaCode+"\nreturn run();")(),omQ=2n**112n,M=4096;
const om=omega.C.map(v=>v?ceil(v[1]*Q,omQ):0n);let sparse=[om];for(let k=1;(1<<k)<=24576;k++){let d=1<<(k-1),prev=sparse[k-1],row=[];for(let j=8192;j+(d<<1)<=32768;j++)row[j]=prev[j]>prev[j+d]?prev[j]:prev[j+d];sparse.push(row)}
function omUpper(lo,hi){let l=Math.max(8192,Math.ceil(M*(D-hi.reduce((a,b)=>a+b,0))/hi[2])-1),u=Math.min(32767,Math.floor(M*(D-lo.reduce((a,b)=>a+b,0))/lo[2]));if(l>u)throw Error("omega range");let k=31-Math.clz32(u-l+1),d=1<<k,a=sparse[k][l],b=sparse[k][u-d+1];return a>b?a:b}
function cap(m,v){if(m===16)return 153*D/256-3*v[2]/8;let s=0;for(let i=0;i<4;i++)if(m>>i&1)s+=v[i];return Math.min(D/2+s/2,57*D/64-3*s/2)}
function candidates(lo,hi){let full=[],sum=0;for(let j=0;j<4;j++){full[j]=sum+2*hi[j];sum+=hi[j]}let out=[],Tlo=lo.reduce((a,b)=>a+b,0);
 for(let m=1;m<=15;m++){let sl=0,sh=0;for(let j=0;j<4;j++)if(m>>j&1){sl+=lo[j];sh+=hi[j]}let right=57*D/64-3*sh/2;if(right<=D/2)continue;let dsel=0,unsel=0,ok=true;
 for(let j=0;j<4;j++){let bit=m>>j&1;if(bit)dsel+=hi[j]-lo[j];if(right<=full[j]||D/2+sl/2+dsel/2<=full[j]){ok=false;break}if(!bit){let g=sh+unsel+2*hi[j];if(right<=g||D/2+sh/2<=g){ok=false;break}unsel+=hi[j]}}
 if(ok){let Lmin=Math.min(D/2+sh/2,right)-sum,Lmax=Math.min(D/2+sl/2,57*D/64-3*sl/2)-Tlo;out.push([m,Lmin,Lmax,lookup(Lmin,Lmax,lo[3],hi[3])])}}
 let w=cap(16,hi);if(hi[0]<25*D/128&&w>Math.max(D/2+(hi[0]/2),D/2,...full)){let Lmin=w-sum,Lmax=cap(16,lo)-Tlo;out.push([16,Lmin,Lmax,lookup(Lmin,Lmax,lo[3],hi[3])])}
 return out}
function row(ids){let lo=ids.map(i=>bins[i][0]),hi=ids.map(i=>bins[i][1]),[ML,MU,JL,JU]=measures(ids);let ref=JL*Knum*Cnum/(Kden*Cden),sw=ceil(omUpper(lo,hi)*JU*Knum,Q*Kden);
 let best=sw,method=0,cs=candidates(lo,hi),strict=new Set(ids).size===4;
 if(cs.length){if(!strict){for(const [m,Lmin,Lmax,h] of cs){let u=ceil(MU*4n*DB*(Q-h),Q*BigInt(Lmin));if(u<best){best=u;method=m}}}else{
 // Approximate rank only; no float supplies bound. Exact arithmetic for chosen ordinary candidate.
 let vertices=[],weights=[],nw=[];for(let k=0;k<16;k++){let v=lo.map((l,i)=>k>>i&1?hi[i]:l);vertices.push(v);let wt=Q,n=1;for(let i=0;i<4;i++){let bit=k>>i&1;wt=mulU(wt,bary[ids[i]][bit]);n*=baryN[ids[i]][bit]}weights.push(wt);nw.push(n)}
 let win=null,score=Infinity;for(const c of cs){let m=c[0],s=0;for(let k=0;k<16;k++){let v=vertices[k],L=cap(m,v)-v.reduce((a,b)=>a+b,0);s+=nw[k]*4*D/L}s*=1-Number(c[3])/QN;if(s<score){score=s;win=c}}
 let [m,,,h]=win,v=0n;for(let k=0;k<16;k++){let t=vertices[k],L=cap(m,t)-t.reduce((a,b)=>a+b,0);if(L<=0||!Number.isInteger(L))throw Error("invalid residual");v+=ceil(weights[k]*4n*DB*(Q-h),Q*BigInt(L))}if(v<best){best=v;method=m}
 }}
 return[ref>best?ref-best:0n,method,cs.length>0?1:0]}
function runRows(kind,from,to){let total=0n,rows=0,wins=0,eligible=0;let hist=Array(17).fill(0);for(let x=from;x<to;x++){let yhi=kind==="low"?x:47;for(let y=0;y<=yhi;y++)for(let z=0;z<=y;z++)for(let w=0;w<=z;w++){let [g,m,e]=row([kind==="low"?x:48+x,y,z,w]);total+=g;rows++;wins+=m>0?1:0;eligible+=e;hist[m]++}}return{kind,from,to,rows,wins,eligible,total:total.toString(),diagnostic:Number(total)/QN,hist}}

```
## Atomic integration design
N48C01 exact coordinate bins and weak tuples; C02 affine gate minima; C03 monotone residual and ratio extrema; C04 exact closed H index range; C05 ordered moments and directed log; C06 barycentric chord upper; C07 tied upper; C08 actual omega range maximum; C09 row selected candidate exact upper; C10 directed saving; C11 low aggregate (executed); C12 high aggregate (remaining); C13 total >= S48 and reference C0; C14 actual real count bridge V8. All semantic Lean proofs and actual shared F041/F043/F023/F037 still open. F086 DESIGN_OPEN / construction LOCKED. No new axiom/sorry/admit/native_decide/unsafe.
