# F086 V25 — independent initial Seed directed certificate and precise real family admission

Baseline be8371b52cc942c26399631d36a73449c03cb881. Design only, no Lean source/build. Original Seed parameters (11/5,227/50,353/100,29/10,61/25), K=681/100, C=70893/125000, no V15 gains. V19 H248 and V22 n48 unchanged. Read actual frozen source second-seed-omega-certified.tex, second-seed-certified-finite-feedback.tex, second-seed-finite-feedback.tex (paper b09e5791235ea2249ebc100db9d728251b276efa). Independent numerical proof of same sufficient endpoints, not historical archive identity.

## 1. Seed ordinary base and first feedback
Use V18 exact signed ordinary base and all original 21 occurrences, at K=6.81. On good pair regions original A(rho)=1, and bad pair remains switched. Keep both unit surface terms, no variable-kernel gain. Use V18 affine fibre and Simpson with 128 panels per piece (same derivative and log semantics V24). Singleton and J integrals as V18. All original triple argument bounds have m_i*C>1 (source). Base lower is directed Q80.

Let S=11/5. For old seed J, H_J(t)=J 1_[1,S], h_J(t)=J log(S/(t-1)) 1_[2,1+S]. For the seed action anchors s0,phi1>S hence zero. Singleton contribution divided by J on each upper endpoint e=1/S,c=1/phi2,d=1/phi3 is integral over [max(a0,67/227), min(endpoint,1-2/s0)] of
 [log S-log(s0(1-u)-1)]/[u(1-u)].
Use V18 affine log derivative method with 256 Simpson panels. For pair contributions use actual original D5+,D6,D7,D8 and intersect v>=1-u-S/s0 (fixed), or v>=1-(1+S)u (moving), respectively. These are exactly source support inequalities u+v>=117/227 and v>=1-16u/5. Use full affine crossing and fibre formula V18, 128 panels per piece. Each term integrated with correct positive kernel; no Gamma5- feedback. Lambda is sum three singles + four pair masses divided by5. All closed endpoints measure null except no constant pullback here. Signed log derivative bounds use absolute endpoints. Exact integer comparisons to 20249/1e6 and 13/100.

## 2. Actual computation
```json
{
  "base": [
    "24588771629705095149989",
    "24588775594635107293851"
  ],
  "lambda": [
    "157652488810875560857620",
    "157652488824338860867489"
  ],
  "basePass": true,
  "lambdaPass": true,
  "baseSlack": "109232708328468991363642176",
  "lambdaSlack": "49213226097376814581712",
  "single": [
    [
      "150163171101930493924094",
      "150163171114673218443589"
    ],
    [
      "14471665847751445382091",
      "14471665847779480147679"
    ],
    [
      "76805914503288024957976",
      "76805914505412468649389"
    ]
  ],
  "pair": [
    [
      "218221914203154318137094",
      "218221914229042274473861"
    ],
    [
      "141501376519960333059960",
      "141501376534337953961259"
    ],
    [
      "50474975131386494423073",
      "50474975134446610641098"
    ],
    [
      "136623426746906694403812",
      "136623426756002298020570"
    ]
  ],
  "pieces": 466,
  "panels": 60032
}
```
Q80. Base lower 24588771629705095149989/Q and lambda lower 157652488810875560857620/Q. Both required comparisons PASS. This is a numeric witness conditional on V24 mathematical primitive soundness, not kernel proof. Seed Q80 calculation entirely independent of original saved endpoints. No new H248 or n48 replay. Reproducible using V18 code block, replace K=R(67619n,10000n) with K=R(681n,100n), replace bad?128:16 with 128, append:
```javascript

const params=["11/5","227/50","353/100","29/10","61/25"];
const bank=run([params],["0"]);
let [s,s0,p1,p2,p3]=params.map(parse),a=div(O,s0),b=div(O,p1),c=div(O,p2),d=div(O,p3),e=div(O,s);
let start=sub(O,div(add(O,s),s0)),singles=[],pairs=[];
for(const u of [e,c,d]){
 const lower=max(a,start),upper=min(u,sub(O,div(T,s0)));
 singles.push(integrate(lower,upper,[[1,A(s)],[-1,A(sub(s0,O),neg(s0))]],1,256));
}
const supportFixed=A(sub(O,div(s,s0)),R(-1n)),supportMoving=A(O,neg(add(O,s)));
const domains=[[a,c,[A(Z,O),supportFixed],[A(c),A(O,R(-2n))]],[a,b,[A(c),supportFixed],[A(d)]],[a,b,[A(Z,O),supportMoving],[A(b)]],[a,b,[A(b),supportMoving],[A(c)]]];
for(const [l,h,L,U] of domains)pairs.push(fibre(l,h,L,U));
let lambda=scale([...singles,...pairs].reduce(plus,[0n,0n]),R(1n,5n));
let low=BigInt(bank[0].base),high=BigInt(bank[0].coarseUpper),l0=fl(lambda[0]*Q,P),l1=ce(lambda[1]*Q,P);
return {base:[low.toString(),high.toString()],lambda:[l0.toString(),l1.toString()],basePass:low*1000000n>=20249n*Q,lambdaPass:l0*100n>=13n*Q,baseSlack:(low*1000000n-20249n*Q).toString(),lambdaSlack:(l0*100n-13n*Q).toString(),single:singles.map(v=>[fl(v[0]*Q,P).toString(),ce(v[1]*Q,P).toString()]),pair:pairs.map(v=>[fl(v[0]*Q,P).toString(),ce(v[1]*Q,P).toString()]),pieces,panels};

```

## 3. Critical real admission distinction
Actual Seed comparison theorem must require L/S<chi for enhanced parent states (classical uses actual sub-half level, not new external estimate). Do not define ClosedSound as forall arbitrary stable state with no comparison licence. For each positive fixed chart actual log coordinates t, old marked prefix B=N^T, total Q=N^nu fixed, residual L=nu-T, alpha=(1-T)/L>=2. State carries existing full/selected squares, original chosen branch, stable ceiling chi (including future third constraint if necessary), positive residual floor, fixed finite depth. Actual physical cutoff exponent is L/s. Ordinary comparison for s<2 uses a larger argument and smaller cutoff, always below old ceiling if original cutoff admitted. Seed H_J on [1,S] needs admission of seed cutoff L/S; for s<=S and original cutoff admitted, L/S<=L/s so this follows (strict if original strict). For s>=2 ordinary upper/lower estimates are actual count not arbitrary density; lower h_J at w>=2 needs only its own cutoff L/w<chi, not parent L/S<chi. For each Buchstab child with v in [w-1,S], new marked exponent L/(v+1), residual Lv/(v+1), seed cutoff exponent Lv/[S(v+1)] <= new prime exponent; old ceiling retained since new prime <= parent cutoff L/w. Strict inequality in interior v<S, equality at v=S or v=w-1 allowed only as limit via compact strip and directed error. v>1 inside (w-1,S) yields strict square 2/(v+1)<1; endpoint v=1 handled by nonnegative discarded strip for lower bound (subtract upper child requires positive switched payment, V7). For fixed s=2 seed support actual clamped right cell; not treating structural cutoff equality as null. In all descendants actual alpha rises via alpha'=1+(alpha-1)/(1-u) or pair, never reset to2. Fixed positive chart refinement and absolute errors before relative normalization as V13/V23.

A genuine closed-cell invariant must quantify over each fixed positive marked family satisfying those admission predicates pointwise with compact strict margins, and for every fixed s in the cell whose physical cutoff is admitted, not over all possible families uniformly in N. Each statement has its own eventual threshold; for finite graph take max. To propagate upper defect to smaller s<=target<=3, apply target count with smaller cutoff to same family; admissibility of smaller cutoff follows from monotonicity and unchanged old tests. For variable child profile use joint fixed affine family/finite refinement (V13) and directional count comparisons; absolute o(H_N) boundary payments, never assume uniform pointwise error. Need actual F041/F043 and F023/F037 to construct those estimates; V25 only spells exact real admission and numeric seed. No new proof of spectrum.

## 4. Atomic obligations
SD01 literal original tuple and K; SD02 actual ordinary coarse base from V18; SD03 Q112 directed base -> Q80 lower; SD04 fixed singleton support; SD05 affine log kernel; SD06 exact pair supports; SD07 directed fibre integral; SD08 signed/positive interval sum; SD09 exact two threshold comparisons (executed); SD10 J0=1/50 via base; SD11 four steps Jnext=20249/1e6+13J/100 -> J4=23273777353/1e12>2327/100000; SD12 precise seed comparison admission; SD13 lower child cutoff and old gate propagation; SD14 actual upper/lower family closed-cell invariant; SD15 actual real count supplier binding (OPEN). No new axiom/sorry/admit/native_decide/unsafe, no Lean receipt. F086 DESIGN_OPEN / construction LOCKED.