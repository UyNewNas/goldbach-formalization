# F086 V20 — n48 actual Buchstab directed node and full-cell enclosure

Baseline 72ab4f72d48c5f53e289492b98e19d092338a580. DESIGN ONLY. H248 independent numeric sufficiency from V19 retained. Frozen n48 B48=408427750921032759710349/2^79, S48=5008990161747276788863/2^76, C0=B48+S48. Source paper b09e5791235ea2249ebc100db9d728251b276efa verification/data/sharp-248-four-min-48.json, sharp-248-four-min48-independent-review-20261008.tex, four-prefix-safe-minimum.tex. The original 1,190,700 ordered cells and exact geometry remain unchanged. No full row replay here. Historical witness bytes still unavailable. Original source uses m=4096; independent replay m=8192. This round independently executes a tighter-than-first-order actual omega grid, not an assertion of historical table identity.

## 1. Reuse-first findings

Inspected source, not compile receipts:
- P5ZU1011AutomaticBuchstabNodes.lean 94e9538a025f1691f97067a7bdae395a1fa18edc, generated_valid and actual_node_bounds.
- P5ZU1011AutomaticBuchstabCells.lean 80d040af5caf693a43ba15f401a3feb1d5e7521d, cellUpper=node(k+1).upper/grid(k), first-order monotone envelope; no claim sufficiently sharp for B48.
- P5ZU1011AutomaticBuchstabIntervals.lean 84405c09dc096adedbf77d625e3ed8898ebff556, actual_interval_bounds and closed grid cover, reuse interval aggregation.
- Part5OriginalOmegaGridCore.lean fc846577aef40a6405798ba8810c0cc1d6221e7b, OriginalGridRecord.Valid has node ratios and interpolationError=scale/(4*m²); it is source-only record schema, not by itself proof of recurrence or all actual interval values. OmegaCoverCertificate.check_sound via polynomial Bernstein source on available half-cells is a different existing supplier. Do not mistake its covered range for [2,8].
- P5ZU1011OriginalSixteenTightRationalIntegralCertificates.lean 3f041b6ef32c2a7ff4f4faaa821364ea6ac69331, actual_fullIntegral_le_rationalUpper uses different rational cube geometry and constant density bounds; not n48 ordered simplex chord sums.
- P5ZU1011OriginalSixteenStaticCellWinner chooses a corner winner, not original integrated cost winner. Use actual chosen integrated upper cost with V8 real enhanced receiver, not ordinary unenhanced count.
- Existing RationalLogCertificate.check_sound and generic P2BuchstabRationalSemantics for exact initial log/delay identities.

## 2. Whole-domain actual omega argument and derivative bounds

On low domain all t_i in [a,h], and high domain first in [h,d], other 3 in [a,h]. z>=a, S<=d+3h=0.692, z<=h=0.152; (1-S)/z>=77/38>2. Also S>=4a, hence argument <=(1-4a)/a=3332/417<8. No unit quotient possible since S<1. Need actual positive switched U count, not a pointwise claim.

Write y(s)=s omega(s). On [2,3], y=1+log(s-1), derivative y'=1/(s-1) in [1/2,1]. On s>=3, y'=omega(s-1), with 0<=omega<=1 (the original stronger C=70893/125000 on s>=2 supplied by V5). Thus on each open unit interval s>=2,
 omega'=(y'-omega)/s, so |omega'|<=1/s<=1/2.
On (2,3), |y''|=1/(s-1)^2<=1, hence from differentiating y=s omega,
 |omega''|<= (|y''|+2|omega'|)/s<=1.
On each later open unit interval, y''=omega'(s-1), so |omega''|<= (1/2+1)/s<=1/2. This is a finite unit-interval induction, using differentiability of delay integral, not global C² through breakpoints. omega continuous at 2,3,...; one-sided derivative limits suffice for interpolation/trapezoid on closed grid cells with integer breakpoints as endpoints. Prove on interior trimmed intervals and take continuous limit if library requires endpoint differentiability. Therefore |omega''|<=1 on all actual grid open cells in [2,8]. No assertion omega monotone.

## 3. Directed delay trapezoid and interpolation

Grid t_j=j/m, m=4096, Q=2^112. For 2m<=j<=3m, direct y_j=1+log(t_j-1), outward Q112 log interval. For j>3m use exact y_j=y_(j-1)+int_(t_(j-1))^t_j omega(s-1) ds. Trapezoid remainder <=1/(12*m³) by previous derivative bound on delayed cell (both endpoints in same unit interval, j-m>=2m+1). Set e=ceil(Q/(12*m³)). With node enclosures wL_j=floor(m*L_j/j), wU_j=ceil(m*U_j/j) for omega_j,
 L_j=L_(j-1)+floor((wL_(j-m-1)+wL_(j-m))/(2m))-e,
 U_j=U_(j-1)+ceil((wU_(j-m-1)+wU_(j-m))/(2m))+e.
Each delayed index <j; proof by simple finite induction. Initial y enclosures positive, actual omega nonnegative; arithmetic here all positive except subtract error (checked output positive, no general negative ceil misuse).
On [t_j,t_(j+1)] linear interpolation error <=1/(8m²) from second derivative bound; elementary proof via barrier +/- (x-l)(h-x)/2 and convexity (or standard Lagrange interpolation). Thus whole-cell upper =min(C_up,max(wU_j,wU_(j+1))+ceil(Q/(8m²))). Lower=max(0,min(wL_j,wL_(j+1))-ceil(Q/(8m²))). This improves original conservative h²/4 but does not change original target. Query actual rational [l,u] subset [2,8] by max over all intersecting closed grid cells (including exact grid endpoints), optionally use range-max segment tree with verified cover; exact finite index arithmetic. C_up is a rounded upper bound, not a lower cap. Reuse original C exact if desired.

## 4. Executed directed grid

24577 nodes and 24576 closed cells, no four-dimensional rows. Exact e=6296488643826193618262, interpolation numerator=38685626227668133590597632. Maximum omega NODE interval width 42749028391529122855497403/2^112 (~8.233163387270604e-9), max full cell interval span ~0.00006102771082213339 (includes actual variation, not pure numerical error), at j=8192. 0 cells clipped to uniform cap. Samples:
```json
[{"s":2,"lo":"2596148429267413814265248164610048","hi":"2596148429267413814265248164610048","decimal":[0.5,0.5]},{"s":3,"lo":"2930440928886168200690301260355232","hi":"2930440928886168200690301260355249","decimal":[0.5643823935199818,0.5643823935199818]},{"s":4,"lo":"2915257854857336278088369926619293","hi":"2915257867752545020644414456820911","decimal":[0.5614582398279843,0.5614582423115111]},{"s":5,"lo":"2915238259225810304744532211096330","hi":"2915238281270982377589967313265160","decimal":[0.5614544658466307,0.5614544700923764]},{"s":6,"lo":"2915265341082715294407246408813790","hi":"2915265370979162810318144234225045","decimal":[0.561459681622547,0.5614596873803933]},{"s":7,"lo":"2915264277860399051508895119845213","hi":"2915264314578900563112812007414510","decimal":[0.5614594768533774,0.5614594839251035]},{"s":8,"lo":"2915264289616840623528277146540512","hi":"2915264332365869015057400002037915","decimal":[0.5614594791175856,0.561459487350749]}]
```
No floating arithmetic supplies a bound. The printed decimals are orientation. This new node algorithm can be reproduced using:
```javascript

const Q=2n**112n,m=4096n,cap=(70893n*Q+124999n)/125000n;
const ceil=(n,d)=>(n+d-1n)/d;
function log(n,d){let zl=(n-d)*Q/(n+d),zh=ceil((n-d)*Q,n+d),z2l=zl*zl/Q,z2h=ceil(zh*zh,Q),l=zl,h=zh,L=0n,H=0n;for(let i=0;i<48;i++){let k=BigInt(2*i+1);L+=2n*l/k;H+=ceil(2n*h,k);l=l*z2l/Q;h=ceil(h*z2h,Q)}H+=ceil(2n*h*Q,97n*(Q-z2h));return[L,H]}
function run(){const M=Number(m),L=[],U=[],wL=[],wU=[],C=[];let err=ceil(Q,12n*m*m*m),interp=ceil(Q,8n*m*m);
for(let j=2*M;j<=8*M;j++){let lo,hi;
 if(j<=3*M){let [a,b]=log(BigInt(j)-m,m);lo=Q+a;hi=Q+b}else{
 let k=j-M;lo=L[j-1]+(wL[k-1]+wL[k])/(2n*m)-err;hi=U[j-1]+ceil(wU[k-1]+wU[k],2n*m)+err;
 }
 L[j]=lo;U[j]=hi;wL[j]=lo*m/BigInt(j);wU[j]=ceil(hi*m,BigInt(j));}
 let maxNode=0n,maxCellExtra=0n,maxCellSpan=0n,maxAt=0,capCount=0;
 for(let j=2*M;j<8*M;j++){let hi=(wU[j]>wU[j+1]?wU[j]:wU[j+1])+interp;hi=hi<cap?hi:cap;let lo=(wL[j]<wL[j+1]?wL[j]:wL[j+1])-interp;if(lo<0n)lo=0n;C[j]=[lo,hi];if(hi===cap)capCount++;let span=hi-lo;if(span>maxCellSpan){maxCellSpan=span;maxAt=j}}
 for(let j=2*M;j<=8*M;j++){let d=wU[j]-wL[j];if(d>maxNode)maxNode=d}
 return {L,U,wL,wU,C,err,interp,maxNode,maxCellSpan,maxAt,capCount};
}

```
No claim actual n48 aggregate passes yet. The grid certificate is conditional on the derivative and delay semantic proof, not independently kernel accepted.

## 5. Remaining n48 minimal design cut
OM01 actual domain and argument [2,8]; OM02 initial log formula and delay derivative; OM03 nonnegative uniform omega; OM04 first derivative bound; OM05 second derivative per unit; OM06 trapezoid remainder; OM07 Q112 initial log checks; OM08 directed node finite induction; OM09 convexity interpolation; OM10 actual closed query coverage; OM11 actual numeric grid execution (done). D14.A03 ordered tie moment and barycentric chord design previously supplied, D14.A04–07 actual exact gates and H248 lookup still need bind to original ordered rows; D14.A12–13 now concrete switched semantic design and numeric grid; D14.A14–17 total saving >=S48 still not evaluated; no claim that narrower omega node enclosure automatically implies aggregate. Next use precomputed per-bin moments, affine extrema and interval lookup; verify exact original row coverage and total only once, no per-row theorem zoo. Actual count-level V8 receiver and shared F041/F043/F023/F037 remain open. No new Lean code, no kernel receipts, no axiom/sorry/admit/native_decide/unsafe. F086 DESIGN_OPEN, construction LOCKED.
