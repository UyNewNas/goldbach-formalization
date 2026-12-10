# F043 — exact PaperLib candidate for the existing twisted reciprocal blocker

Baseline 16fee8d92b4979b6b9332c89ba1c6dfd9d4b0264; S1 b=3/4; original F041/F043 and S2 unchanged. This is a bounded source-level reuse audit of the already documented missing prime correlation in REMAINING_DENSE_RAW_QVDC_REDUCTION_20261210.md, not a new Lean provider or a change of proof route.

## 1. Source identity and exact limitation

Google repository google-deepmind/formal-papers pinned 4573418837ba257bb7b870b5536c64527b803642.
- PaperLib/NumberTheory/ExponentialSum/WeilRationalBound.lean blob eb6ce37864f6987adeb8c69897008dfc937e3e88, lines 1237ff: ExponentialSum.norm_sum_addChar_ratFunc_le. Actual proof body. Requires nontrivial additive character, g != 0, deg f <= deg g and exclusion of H^p-H over the algebraic closure for every character shift. Conclusion (deg g + number of distinct algebraic roots of g - 2)*sqrt(|F|)+1.
- PaperLib/NumberTheory/ExponentialSum/ArtinSchreierBound.lean blob ab588f50fe22342a49f739f2d81048ffceec25ef, lines 929ff: ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le. Requires exact constant field, complete poles with orders prime to p, and nontrivial character. Direct alternative, not selected for migration.
- PaperLib/AlgebraicGeometry/LangWeilHypersurface/CurveRiemannHypothesis.lean blob 1a7515623beb09d107b0f89afa5f35e54401ea4e: actual curve RH proof body, imports CurveBombieriBound and TauCeti. Text screening of these files found no explicit megatheorem/sorry/admit/axiom declaration. Transitive axiom audit NOT run; this is not acceptance.
- Google Lean v4.36.0; project v4.33.0-rc1. No dependency upgrade or import attempted.
- CompositeConductorBV.lean blob c63f859f93d28a6ef4bac709ca61da1e0d946d25, LargeSieve.compositeModulus_globalBilinear_le: absolute sum over primitive characters with physical conductor loss Q0 sqrt(X), not F041's signed three-factor estimate. No direct replacement or migration.

## 2. Exact specialization with a degree-preserving change of variable

Existing unresolved sum, over F_p, for c,h nonzero and arbitrary k:
  S = sum_{x != 0,-h} psi(c*((x+h)^(-1)-x^(-1))+k*x).
Naive numerator over x(x+h) has degree 3 for k != 0, so it DOES NOT satisfy the rational theorem's degree gate.

For p >= 3 choose a != 0,-h and put x=a+1/t. This bijects t outside {0,-1/a,-1/(a+h)} with x outside {0,-h,a}. Define
  g(t)=t*(a*t+1)*((a+h)*t+1),
  f(t)=-c*h*t^3+k*(a*t+1)^2*((a+h)*t+1).
Then f/g equals the original phase on this domain. g has degree 3 and three distinct roots over F_p (h != 0), while deg f <= 3 for every k. At t0=-1/a, f(t0)=-c*h*t0^3 != 0, g has a simple zero. Thus f/g has a simple pole, unchanged under extension to the algebraic closure or multiplication by a nonzero scalar. If H has a pole of order m>0 then H^p-H has pole order pm (orders p*m and m cannot cancel); if H is regular then H^p-H is regular. A simple pole excludes Artin-Schreier form. Nontrivial psi forces its trace-character shift scalar nonzero. This handles all additive frequencies, not just k=0. The one omitted x=a summand has norm one.

Conditional on exact theorem instantiation and admissible audited proof supplier, |S| <= (3+3-2)*sqrt(p)+1+1 <= 6*sqrt(p). For p=2 original domain empty; no special theorem required. No claim that this is already a Lean theorem. Direct ArtinSchreier bound would give 4 sqrt(p) for k!=0 and 2 sqrt(p)+1 for k=0, but requires extra function-field adapters and is not needed for the existing fixed-rank exponent budget.

Exact local integer regression (Python, exit 0): 68 domain bijections, 13824 noncancelled-pole checks, 188112 phase identities on p=3,5,7,11,13,17,19. This is sanity checking only, not exhaustive proof, not new Full87 coverage. Reproduce:
```python
n=maps=poles=0
for p in (3,5,7,11,13,17,19):
 for h in range(1,p):
  a=next(x for x in range(1,p) if (x+h)%p)
  roots={0,(-pow(a,-1,p))%p,(-pow((a+h)%p,-1,p))%p}
  assert len(roots)==3
  domain=set(range(p))-roots
  assert {(a+pow(t,-1,p))%p for t in domain}==set(range(p))-{0,(-h)%p,a}
  maps+=1
  for c in range(1,p):
   for k in range(p):
    f=lambda t:(-c*h*t**3+k*(a*t+1)**2*((a+h)*t+1))%p
    g=lambda t:(t*(a*t+1)*((a+h)*t+1))%p
    t0=(-pow(a,-1,p))%p
    assert f(t0)!=0 and g(t0)==0
    poles+=1
    for t in domain:
     x=(a+pow(t,-1,p))%p
     phase=(c*(pow((x+h)%p,-1,p)-pow(x,-1,p))+k*x)%p
     assert f(t)==phase*g(t)%p
     n+=1
print(maps,poles,n)
```

## 3. Actual consumer and stopping rule

The prior actual dense .12 row's conditional q-van der Corput calculation gives .12+.5978+.2605=.9783 < 1, margin .0217. No change of scales. This specialization would fill the existing prime twisted-correlation premise in that local calculation, not F041 or the entire F043 signed modulus sum. CRT, gcd degeneracy and actual consumer binding remain to prove. The frozen manuscript analytic-appendix.tex lines 297–316 (b09e5791235ea2249ebc100db9d728251b276efa) explicitly invokes ordinary complete Kloosterman Weil for inverse completion, not the broader rational bound at this location. The broader theorem remains an external reuse candidate and must NOT be inserted as a new mathematical input. Stop before migration unless source boundary and full proof dependency admissibility are established. Do not substitute a conditional wrapper.

Existing main F043 path is unchanged: reciprocal_actual_signed_zero_gcd_sum_log_le historical strict and independent kernel PASS (6379835d62ae4f0f899cc3f09882cd90), cached ordinary Weil import/axiom audit PASS only (7c792797b76d42338b020d922321610f), reciprocal_phase_Ioc_variation_le latest source repair pending strict receipt; sharp prefix, actual second moment and owner assembly still open. Workspace Compile probe returned HTTP 429; Slava compiler available but read-only cache-location task 925627efd1194ddfad27bfe35cee23d6 remained queued during last poll. No new build, no repeat of accepted objects, no interference with production. Plugin mandatory supporting reference files returned Resource not found; main and reuse/audit/feedback/bounded-prove skill texts loaded. No A/C/G19 changes.

Delta: one exact source-level specialization for a previously recorded analytic gap; zero newly accepted Lean declarations, zero new certified finite coverage, zero S1/frozen formula closures. F041/F043 OPEN. Next prioritize existing strict variation receipt and original sharp-prefix cache; rational-bound candidate remains isolated until boundary/admissibility and version feasibility are resolved.
