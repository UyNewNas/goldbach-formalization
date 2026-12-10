# F043 — pay the large additive-gcd part of the literal two-long completion

Baseline 62d24749f1bc17a94d87de67b2998be3d974b403. S1 b=3/4; original F041/F043 and S2 unchanged. Mathematical source-level payment, not Lean acceptance or a proof of the remaining full discrepancy. Same .12 occupied row and dense raw .5977--.5978 band as REMAINING_DENSE_RAW_QVDC_REDUCTION_20261210.md. The twisted inverse-correlation route remains stopped at its unapproved general rational Weil input. No new classical input.

## 1. Exact existing consumer, not a new spectral family

Read source-only ImbalancedChen/P3BSharpTwoLongCompletion.lean: norm_sharpCoeff_le, divisorMultiple_harmonic, sum_sharpCoeff_norm_mul_divisorWeight_le, residueError_sharpModes_norm_le, norm_twoLongResidueError_interval_le (exact hEq). Also ImbalancedChen/Part3CompletedReciprocalWeil.lean (blob 43c2ce0883694f1c5230de154be551c4a8d64589): completeKloosterman_weil call and completeKloosterman_zero_left_norm_le_gcd. Frozen proof-library/source/distribution-medium-completion-20261010.txt at release/20261106-aixiv explicitly uses Fourier/Poisson and complete Kloosterman Weil. No use of a twisted rational-function estimate.

For a fixed literal rectangle and frozen multiplier m, if gcd(m,q)>1 both congruence and coprime mean vanish by the original nonunit supplier. Otherwise b=N/m mod q is a unit. Let c(r)=sharpCoeff q L U r, d(s)=sharpCoeff q M V s, i.e. normalized interval Fourier coefficients. The existing hEq removes the zero modes EXACTLY, by the original primitive mean:
 E= sum_{r,s=1..q-1} c(r)d(s) [K_q(r,s*b)-C_q(r)C_q(s)/phi(q)].
Here K is the ordinary complete Kloosterman sum and C the Ramanujan sum; this identity is already present, not newly proved. In particular do not substitute an independent mean or discard any zero-frequency contribution without the exact centered identity.

Set w(r)=1/min(r,q-r), H=sum_{r=1}^{q-1}w(r)<=2(1+log q), T=tau(q), W(r)=sum_{d|q,d|r}d. Then |c(r)|,|d(r)|<=w(r), sum w(r)W(r)<=T H by the existing harmonic lemma (also directly, sum_{d|r} w(r)=H(q/d)/d<=H/d). Ordinary Weil gives |K_q(r,s*b)|<=T sqrt(q) sqrt(gcd(r,s,q)), since b is a unit, so either T sqrt(q) W(r) or T sqrt(q) W(s) is a valid upper bound. The exact Ramanujan correction has total absolute bound T^2 H^2/phi(q) over ALL nonzero pairs, using |C_q(r)|<=gcd(r,q)<=W(r). These are not new external results.

## 2. New frequency payment

For real D>=1 define B_D={r in [1,q-1]:gcd(r,q)>=D}. The divisor multiple harmonic lemma gives
 sum_{r in B_D} w(r) <= sum_{d|q,d>=D} H/d <= T H/D.
For the pairs with s in B_D use the Kloosterman bound depending on r; for r in B_D use the bound depending on s. The union (counted once, or bounded by both absolute pools) costs at most
 2 T^3 H^2 sqrt(q)/D
for its Kloosterman part. This argument uses independent divisor conditions only in a NONNEGATIVE majorant, never replaces the signed coefficients or drops the mean.

There is a second disjoint extension of the paid set: gcd(r,s,q)>=D0, outside that union. Using the actual square root in ordinary Weil,
 sum_{gcd(r,s,q)>=D0} w(r)w(s) sqrt(gcd(r,s,q))
 <= sum_{d|q,d>=D0} sqrt(d) (H/d)^2
 <= T H^2 / D0^(3/2).
Indeed each pair is covered by d=gcd(r,s,q), and all terms in the majorant are nonnegative. Hence the union of these three masks costs at most
 T^3 H^2 sqrt(q) * 2/D + T^2 H^2 sqrt(q)/D0^(3/2) + T^2 H^2/phi(q)
for the literal centered expression. The Ramanujan term is bounded over the whole union only once. The surviving frequency set retains BOTH original coefficients and the exact centered kernel: gcd(r,q)<D, gcd(s,q)<D, gcd(r,s,q)<D0. No claim it is empty or that the remaining signed sum is small.

## 3. Apply to the actual .12 occupied row, keeping the original Brun gap

Use the owner-preserving rectangles and exact thin owner-strip payment of OWNER_TWO_LONG_BAND_PAYMENT_20261210.md, not a replacement owner mask. The .12 witness has frozen short product M=N^(.12+o(1)); use s=.121 eventually, original band cap theta=.5978. The number/variation of rectangles is polylogarithmic; the same actual normalized profiles are used. P3BSharpTwoLongRough.norm_twoLongJointError_Ioc_rough_le uses hCompare:
 |Rough-Upper| <= |GapError| + 2 GapMean.
Read P3BSharpTwoLongBrun.norm_twoLongProductError_Ioc_brunUpper_le, norm_twoLongProductError_Ioc_brunGap_le, and P3BSharpTwoLongMellin.norm_twoLongProductError_Ioc_brunUpper_weighted_le. Expand the upper polynomial into the literal two divisor families with signed Brun coefficients, and the gap into its two original terms F+G. Each divisor pair gives the same quotient right-closed interval completion (nonunit multiplier gives zero), with the same norm<=1 coefficients and O(z^(2(h+1))) terms. Abel prefix variation of the weighted upper contributes only the same original polylog factor. Original z^(h+1)=N^o(1), gap factorial bound beats all fixed log powers; the independent positive GapMean is paid by the existing reciprocal-totient budget. IMPORTANT: the full GapError is NOT paid merely by its factorial mean; split its completion into exactly the same high/low gcd masks. Do not drop the remaining low-gcd gap error.

Take D=N^(.02), D0=N^(.013). Using the original fixed-order divisor subpower bounds, summing at most N^theta actual moduli with |rho|<=1, frozen short mass <=N^s, and all rectangle/Brun variation costs N^o(1), gives exponents
 s+3*theta/2-.02 = .9977,
 s+3*theta/2-3*.013/2 = .9982.
Both strictly <1; the Ramanujan correction costs at most N^(s+o(1)) via sum_{q<=N^theta}1/phi(q) and divisor subpower. Thus the large-gcd pieces of BOTH the upper and gap completions are O_A(N/log^A N) for any fixed A, in the already specified actual band and row (and the original owner/rectangle geometry). The original <=13 owner and log^2 mode costs preserve this accuracy. This is a sufficient reduction of the original Rough estimate: remaining upper low-gcd signed sum and the original comparison gap low-gcd error (which may be bounded by an absolute pool), not a claim that the entire actual rough Fourier sum has exactly this partition without the comparison. It is not evidence of nonempty high-gcd contributions on a particular actual Full87 instance, nor an estimate of their percentage. The previous .9783 conditional q-vdC route is unchanged. Do not make the stronger per-rectangle or per-modulus gap bound a compulsory terminal assumption if a cheaper joint signed route exists.

## 4. Executed exact finite regression (local Python, not asymptotic or Lean verification)

```python
from fractions import Fraction as F
from math import gcd,isqrt
cases=0
for q in range(2,101):
 ds=[d for d in range(1,q+1) if q%d==0]; t=len(ds)
 w={r:F(1,min(r,q-r)) for r in range(1,q)}
 H=sum(w.values(),F(0)); W={r:sum(d for d in ds if r%d==0) for r in w}
 assert sum(w[r]*W[r] for r in w)<=t*H
 for D in (2,3,5,9,16):
  big=[r for r in w if gcd(r,q)>=D]
  assert sum(w[r] for r in big)<=t*H/D
  one=sum(w[r] for r in big)*sum(w[s]*W[s] for s in w)
  assert one<=t*t*H*H/D
  ce=lambda x:isqrt(x-1)+1
  joint=sum(w[r]*w[s]*ce(gcd(gcd(r,s),q)) for r in w for s in w if gcd(gcd(r,s),q)>=D)
  upper=sum((F(ce(d),d*d)*H*H for d in ds if d>=D),F(0))
  assert joint<=upper
  assert upper*upper*D**3<=4*t*t*H**4
  cases+=1
s=F(121,1000); theta=F(5978,10000); delta=F(2,100); joint=F(13,1000)
print('PASS',cases,'exact rational harmonic checks; old',s+3*theta/2,'one-large',s+3*theta/2-delta,'joint-large',s+3*theta/2-F(3,2)*joint)
```
Actual exit 0: PASS 495 exact rational harmonic checks; old 10177/10000 one-large 9977/10000 joint-large 4991/5000. Integer ceil sqrt is a rational majorant in the finite check (factor 2); the mathematical bound uses sqrt itself. No Kloosterman numerical certification or actual Full87 runtime test.

## 5. Terminal delta / stopping rule

S1 hUpper, F043 original full projection residual, actual upper consumer checked_original_upper_from_active_raw_algebraic_remainder (source-only). Before: .12 row high band ordinary completion budget fails. After: large individual/joint additive-gcd portions of the upper and comparison gap completions paid on paper, Ramanujan correction and old mean retained; low-gcd upper and gap correlations remain OPEN, as do all other residual rows and F041 actual same-family applicability. This is a local reduction, not a new global distribution theorem. New accepted Lean declarations 0; new certified numerical coverage 0; new closed F/S1 formulas 0. No compiler task launched after repeated import failures; no new source wrapper or external input. Supporting skill reference files previously unavailable; main and reuse skills reread. No A/C/G19 edits. Next only attack low-gcd oscillation retaining original signs (or a weaker joint bound); do not keep partitioning if no actual improvement in low-gcd estimate is possible. No automatic restart of twisted rational Weil or generic switched variance.
