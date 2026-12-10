# F041/F043 proof design round 5 — frequency-adaptive reciprocal budget, actual S08 application atoms (DESIGN ONLY)

Baseline 667982e5e5e45b1d0f8ec526045553a93d6a03bf. Frozen 1106 formulas, active S1 b=3/4, S2, A/C/G19 untouched. User requires both proof designs complete before any formal construction. No Lean edits, compilation, new external theorem or assumption.

## 1. F043: remove avoidable uniform variation loss in the existing three-slot route

Sources at baseline:
- evidence/f043_deep_mobius_20261209/MIDDLE_FREQUENCY_MODULUS_RECIPROCITY_PAYMENT_20261210.md blob 99bb777c1a0a05dd024344d2181e6acd3f3b21a6.
- ReciprocalPhysicalPairBound.lean blob cd76410dc684728321dc81fade728ab9544857dc; ReciprocalPhysicalOffdiagAggregate.lean blob 3f544fcb927b77926958bd256a23cc422405dfbf (latter candidate unaccepted; reuse its exact math, no new acceptance).
- PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT_20261210.md, original owner rectangles and Brun/Abel expansion, ordinary complete Weil only.

Exact setting: same selected Mobius m, unit slot, two free one/log slots n,v with q-independent retained owner rectangles and q-independent fixed Brun/Abel constituents. Fix positive c=N^o(1), |a(m)|,|f(n)|<=1, m,n in fixed quotient intervals, v in right-closed positive interval J. Original physical rho and masks have |rho|<=1 and gcd(q,N)=1, cap q<=N^Theta with 0<Theta<=3/5. Require actual lower and upper exponent box s_-<=log_N M<=s_+, x_-<=log_N X<=x_+ (up to uniform o(1)), m>=N^(s_--o(1)), n>=N^(x_--o(1)), actual endpoint product bound and |J|<=N^(1-s_--x_-+o(1)) from original occupied geometry, not arbitrary row. All constants and box fixed before N. Preserve all original gap, owner strip and signed coefficients. No new universal row geometry.

D5-F01 (input actual q-dependent signed mask, q-independent a,f,J and c): original signed constituent E=sum_{q,m,n,v} rho(q)a(m)f(n)1_J(v) [1_(cmnv=N mod q)-1_(gcd(cmnv,q)=1)/phi(q)]. Reuse owner reindexing. q=1 discrepancy identically zero. Nonunit cmn implies both original terms zero. No independent mean.

D5-F02 (input E, fixed h=1-s_+-x_+-epsilon>0, epsilon>0, H=floor N^h): replace 1_J with W=1_J*B_H and add exact signed difference. B_H uniform on 0..H-1. At most 2(H-1) modified v values; product upper bound N^(1+o(1)) using original endpoint product and added MXH. Noncollision count via divisors of |cmnv-N|; collision c|N handled by d3(N/c), at most N^(Theta+o(1)). Boundary error N^(1-epsilon+o(1))+N^(Theta+o(1)). Mean harmonic sum subpower. No new truncation of original owner mask after smoothing.

D5-F03 (input F02, q>=2): periodize W modulo q, exact Fourier coefficient dW_q(k)=dJ_q(k)*Hhat_q(k), zero-mode correction |J|/q-C_W/phi(q) with |C_W-|J|phi(q)/q|<=tau(q) by translated interval inclusion-exclusion. Cost N^(s_++x_++o(1)). This identity does not need |J|<q or H<q.

D5-F04 (input F03, dyadic modulus band Q<=q<2Q, dyadic signed frequency block K<=|k|<2K): set local theta=log_N Q,u=log_N K, y_upper=1-s_--x_-, v0=theta-y_upper, D=s_+-s_-+x_+-x_-+epsilon. Use the FULL Fourier bound
|dW_q(k)| << K^(-1) N^[-max(0,v0-u)-max(0,u-v0-D)+o(1)].
This follows from min(1,|J|K/Q) min(1,Q/(HK)). All dyadic constants absorbed uniformly. Each q uses one signed representative for its Nyquist residue. For q-dependent valid frequency range |k|<=q/2, extend only after taking nonnegative absolute majorant (fixed m,k). T_q(m,k) is defined for all q even if this k not selected; extension does not assert additional original terms.

D5-F05 (input F04, actual pair formula): for fixed m,k,c, T_q=sum_n f(n)1_(gcd(cmn,q)=1)e_q(Nk inv(cmn)). Diagonal <= QX; for n!=n' use same g,a,b,L,C as original, L<=N^(s_++2x_++o(1)), 1+|C|/(LQ) <= N^[max(0,u-v0)+o(1)] using actual lower m,n. Existing ordinary Weil and zero-GCD sum yields
sum_q |T_q|^2 <= N^[max(theta+x_+,s_+/2+3x_+)+max(0,u-v0)+o(1)].
The zero frequency and diagonal are allowed the same variation majorant, a harmless overestimate. No claimed new offdiagonal improvement. Aggregate ordinary Weil term absolute only after exact pair expansion.

D5-F06 (input F04,F05): apply Cauchy to q, multiply Fourier bound, sum <=O(K) frequencies and <=N^(s_++o(1)) m. Exponent
e=s_++(theta+max(theta+x_+,s_+/2+3x_+))/2 + psi(u)+o(1),
psi(u)=max(0,u-v0)/2-max(0,v0-u)-max(0,u-v0-D).
D5-F07: input D>=0; if u<=v0 then psi=u-v0<=0; if v0<=u<=v0+D then psi=(u-v0)/2<=D/2; if u>=v0+D then psi=D-(u-v0)/2<=D/2. Pure three affine inequalities.
D5-F08: input F06,F07,theta<=Theta; base monotone in theta, bound all nonzero dyadic blocks by E_star=s_++(Theta+max(Theta+x_+,s_+/2+3x_+))/2+D/2. Number of q,k dyadic blocks O(log² N) since q<=N^Theta; both signs and endpoint clipping retained. Uniform o(1). No separate low/high cutoff theta_0 or k_max required.
D5-F09: input F02,F03,F08, h>0 and E_star<1, s_++x_+<1, Theta<1, epsilon>0; take common positive margin min(epsilon,1-Theta,1-s_+-x_+,1-E_star). Choose uniform subpower slack less than half margin. Sum original Brun/Abel costs, gap and owner strip at arbitrary fixed precision, then at most 13 owners and modeScalar<=36 log² N. Gives arbitrary fixed log saving on this same actual slot-pattern and cap, conditional on exact bindings. This is source-level design, not Lean acceptance or complete family coverage.

Point-exponent sufficient region (choose fixed small box and epsilon by strict continuity):
2s+2Theta+x<2, (5/2)s+3x+Theta<2, s+x<1. Unlike round 4, uses the full dW rather than treating mid/high uniformly. Do not infer pointwise exponents varying with N provide uniform constants; use finite fixed boxes with strict margins. No claim of necessity of this sufficient test or full T4 exhaustion.

## 2. Exact arithmetic and actual geometry candidates
For s=.14,x=.34,y=.52 the round-4 parameter test fails: a=.48,T=.573333...,K=.16,B=.03; K>B-1+T+a=.083333.... New point criterion gives base=max(.91,.985)=.985<1. A fixed box s=[.1395,.1405], x=[.3395,.3405], Theta=.6, epsilon=.002 yields h=.517, D=.004, E_star=7907/8000=.988375, common exponent gap .002 (boundary .998). This box lies outside old simple wedge. Actual same-slot occupancy candidate from Bertrand p,r,v in (2^(140j),2^(140j+1)], (2^(340j),2^(340j+1)], (2^(520j),2^(520j+1)], N=2prv: group exponents .48,.52, .48-.75*.52=.09>0, 3s=.42<.48, first medium .14 and original zeta<=.001. Same original chart selection and owner witness as prior occupancy notes. Must confirm full actual binding, not a new accepted row.

For the previous .13/.36/.51 candidate, on cap Theta=.594 use fixed box s=[.12999,.13001],x=[.35999,.36001],epsilon=.0002, h=25489/50000, E_star=399859/400000=.9996475, common gap .0002. Thus the source route can pay all q<=N^.594 on these rows under exact slot/owner licenses. At full cap .6 base=401/400=1.0025, so removing variation does not solve high band. At cap .5978 base=1.0014; at cap .5977 base=1.00135. Required second moment nonzero completion improvement on .5978 band is >.0028 in exponent (strict extra slack for uniform box/log cost); at .6 >.005. No new genuine signed correlation estimate proved. Previous nonclustered dense family at .5977–.5978 stays outside this sufficient route, subject to checking other paid branches and actual licenses. Need not claim T4 nonempty or lower bound on signed discrepancy.

Precise next missing arithmetic subproblem (not new hypothesis in root): with actual fixed d=cm, T_q above and band Q~N^theta, at s=.13,x=.36 require a uniform weighted/dyadic improvement strong enough for E_star<1. At theta=.6 and variation removed, second moment target <N^(2-2s-theta)=N^1.14; old nonzero completion majorant N^1.145. At .5978 required <N^1.1422. It is sufficient to gain strictly >.005/.0028 on the nonzero completion contribution or prove a joint sum over m,k with the same signed owner weights. Do not confuse with zero completion term N^(theta+.36), already smaller. Naive pointwise pair gcd/near-diagonal refinements alone not established to improve generic coprime well-separated pairs. No external twisted rational Weil admitted.

Local exact Fraction regression executed in container:
```python
from fractions import Fraction as F
for v in [('new actual candidate','.1395','.1405','.3395','.3405','.6','.002'),('old remaining band','.12999','.13001','.35999','.36001','.594','.0002'),('old remaining top','.13','.13','.36','.36','.6','.0002')]:
    name,*rest=v
    sl,su,xl,xu,t,e=map(F,rest)
    h=1-su-xu-e; D=su-sl+xu-xl+e
    base=su+(t+max(t+xu,su/2+3*xu))/2
    mid=base+D/2
    print(name,h,1-e,base,mid)
    for j in range(601):
        u=F(j,1000); v0=t-1+sl+xl
        psi=max(0,u-v0)/2-max(0,v0-u)-max(0,u-v0-D)
        assert psi<=D/2
```
Actual output (h,boundary,base,mid): new 517/1000,499/500,7891/8000,7907/8000; band 25489/50000,4999/5000,399811/400000,399859/400000; top 2549/5000,4999/5000,401/400,5013/5000. All 1803 arithmetic checks passed. Also re-executed previous round mesh code; 18040, exact maxima 99/100,249/250,451/1000,124/125,991/1000. These are regressions only; no Lean or actual arithmetic distribution certification.

## 3. F041 S08: narrow actual normalized envelope construction

Historical strict/kernel receipt: evidence/f041_ordinary_test_application_20261209/README.md blob 3b9af876fba5f4792b2744da32f34ac89c02ed77. Existing ordinaryTest_of_classical_envelopes already accepted conditional on R10,R11. Source application evidence: evidence/f043_above_direction_audit_20261207/ORDINARY_TEST_REUSE_AUDIT.md blob d5668b0e53cb980b30ec1d281b75de4695f9ec32, sections 9,10. No new claims of external proof term. The following atomization of existing source application avoids handing an opaque BHM 17-piece task to construction.

D5-T01 input actual holomorphicWeight z v=2*v.1+2 (Part3ActualHolomorphicPacketMeasure.lean), natural v.1 -> k_hol>=2, k_hol-1>=1, natural subtraction equals real difference. Actual canonical H eliminates generic k=0,1 branches in S08 candidate; do NOT change generic ClassicalInputs API or assert generic theorem for other H. Arithmetic substitution.
D5-T02 input fixed smooth cutoff vartheta, nonincreasing, 1 on u<=1 and 0 on u>=11/10. Provider for exact smooth cutoff definition and derivatives still needs lookup, not new classical theorem. Fix a=sqrt2 and j in [-8,8], eta_j(u)=vartheta(u/a^j)-vartheta(u/a^(j-1)), c_j=(2/3)a^j.
D5-T03 input T02, u<=a^(j-1) -> both cutoff arguments <=1 -> eta_j=0.
D5-T04 input T02,u>=(11/10)a^j -> both >=11/10 -> eta_j=0. Closure of support confined to [a^(j-1),(11/10)a^j].
D5-T05 input 2/3<1/sqrt2 and 11/10<4/3 -> this closed interval lies strictly in (c_j,2c_j).
D5-T06 input T02, 1/16<=u<=16 -> telescope 17 differences = vartheta(u/16)-vartheta(16 sqrt2 u)=1. First argument<=1; second>=sqrt2>11/10.
D5-T07 input original f=spectralTest ell Y with support in (Y/16,16Y), Y>0,T05,T06 -> f=sum_j eta_j(q/Y)*f(q) identically and each f_j smooth compact support (X_j,2X_j), X_j=c_jY. Zero outside support handles all q.
D5-T08 input existing spectralTest_jet_bound C_m, W=1+|ell0|>=1, finite fixed eta_j derivative norms A_r -> by scaling and Leibniz E_m=sum_{r=0}^m binom(m,r) A_r C_(m-r), ||f_j^(m)||<=E_m (W/Y)^m. For m arbitrary, not just four derivatives.
D5-T09 input c_j<=32/3,Z=2W -> E_m(W/Y)^m<=E_m(16/3)^m (Z/X_j)^m. Constants chosen before ell,Y,j.
D5-T10 input Y<1/64,T>=1 -> 2X_j<1/3<=T; Z>=1; call original registered BHM Lemma 2.1 (2.14), p=2, get 4 C_B W² (T^-5/2+c_j Y T^-3) per piece. EXTERNAL_APPLICATION, actual Lean theorem provider still unresolved, not a new external assumption.
D5-T11 input T01,T10 and original transform identities from source audit: positive Maass 4*hat, negative Maass 2*check, positive H 2*tilde (|i^k|=1), continuous corresponding Maass /4, negative H zero; T=|t| via kernels symmetry, no t=0 at high range. Same original multiplier. Exact normalization proof binding not independently checked. 
D5-T12 input T07,T11 and linearity for integrals (actual integrability on compact pieces), 17 terms, c_j<16,W²<=W⁴ -> 4352 C_B W⁴ (T^-5/2+YT^-3) bounds all actual branches (no generic weight zero needed). This is raw R11 on canonical H. Existing ordinaryTest_of_classical_envelopes then takes R10,R11; do not repeat final scalar conversion. R10 still requires exact Drappeau envelope and four-derivative normalization from source section 9.

Status: T01 structural; T03–T09 and T12 detailed source applications; T02 cutoff and T11 normalization bindings need exact providers; T10 original external proof term boundary. No promotion to construction ready. All other F041 classical input/actual same-family cuts remain unresolved. Historical actual spectral eigenbasis source chain unavailable in previously checked 28 LEAN_PATH directories; not a proof of absence elsewhere. No new hypotheses/axioms or re-formalization of registered external bodies.

## 4. Design freeze gate
Both F041/F043 OPEN. Source-level F043 sufficient region improved, high dense non-diagonal gap and full lower/marked/switched census still open. F041 S08 application detailed but not actual unconditional proof; same-family and S01–S07 proof-term suppliers outstanding. No final atom count or permission for construction. No Lean edits/compilation. User's stage boundary unchanged.
