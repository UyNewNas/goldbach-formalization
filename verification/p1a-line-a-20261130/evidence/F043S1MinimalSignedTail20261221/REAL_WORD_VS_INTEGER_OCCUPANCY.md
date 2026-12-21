# F043/S1: real-word rounding versus integer occupancy

**Decision: OPEN.** The accepted F037/S1 physical ρ is unchanged. This check shows that the historical integer-cell compiler is not an identity for that ρ, even when the actual raw P_m is supplied as its keep. A fixed wall strip cannot be paid by absolute support or divisor moments at the required logarithmic accuracy. No assertion is made about the size or sign of the real signed prime-product error. No build, numerical replay, or new external hypothesis was used.

## 1. Which suppliers are being compared

- The exact historical tagged coefficient uses actual integer cells: [P4AUpperTaggedParityCompiler.lean L27–58](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P4AUpperTaggedParityCompiler.lean#L27-L58), Git blob 67b59569885b66a60c7b6c8769c3cbf85b32562e. Its label is (tag d, primeWordLabel N τ d). For a positive/even word the rounded verdict is existential over the intersection of the *actual integer* cell and raw support. Recovering the original raw keep before applying this compiler does not change that existential domain. The small attachment has b^+(1)=1.
- Accepted actual V4 P_m and X37b [whole-word license](https://github.com/UyNewNas/goldbach-formalization/blob/e384d601e36869bdf13ccf79c877e284cd26ba93/verification/p1a-line-a-20261130/evidence/F037S1FrozenCut20261221/F037-V4-original-rank8-and-whole-word-license-20261221.md) use the *real* strictly decreasing lifts in the prescribed half-open intervals: ANY at even rank, nonempty ALL at odd rank. The real and integer verdicts need not coincide even for an occupied word. This is not the previously rejected R319 across-row cancellation.
- Actual front sources and tests are in [the immutable rank 1–4 front archive](https://github.com/UyNewNas/goldbach-formalization/commit/afcb988c3b8dafc96955dd170da12319a687b00b), front SHA-256 2ad755079b5cc7e4770cb719cce29f0a581b713f2f1df3b130d9456523ae9152. The accepted same-rho S1 joint signoff is cd144c78; its common parameters were chosen before N and they are not modified.

## 2. Actual real-only successful lift, not an empty-word objection

Use μ=25/128, Θ=299/500, Λ=153/256, actual buffered coarse width χ and buffer e on the original common grid (m≥48). Choose an admissible nested fine grid, with μ a fine boundary, the fine slot on the right containing μ, and 0<τ<χ/16. Such refinements satisfy the upper bounds on the fixed pre-N τ by further subdivision; this is a counterexample to an unconditional compiler identification on the admitted parameter family, not a claim about every possible fine phase.

The original front assigns x=μ to a special lower coarse face with X=μ. With the lower cut passed, the right-corner six-way maximum equals Λ because A(μ)=Λ and all options are at most Λ; the real rank-three cap there is L_f=Λ−2e. But every x∈(μ,μ+τ) is in the first high coarse box [μ,μ+χ), whose two G5/G6 whole-box priority gates require μ<x_l. Both fail because x_l=μ. The original fallback cap is L_h=Λ−3χ/2−2e. These are genuine whole-box decisions, not pointwise cap replacements.

Consider the four real coordinates
$$
(x,y,z,t_4)=\left(\mu,\frac18,\frac{71}{768}-\frac{2e}3-\frac\chi4,\frac7{80}\right).
$$
They are strictly decreasing, inside the rough/prime cutoff exponents and the lower cut at x=μ. Their H_3=x+y+3z is (L_f+L_h)/2, so the actual face lift passes. The fourth rank is retained by the original even-rank rule. In its same fine word any lift with x>μ has H_3 within 5τ of this displayed value. Since 5τ<3χ/4=H_3−L_h at the displayed point, every such lift fails at rank three.

For every actual prime p∤N the equality log(p)/log(N)=μ is impossible: p^128=N^25 would give 128=25v_p(N)=0. Every actual realization of this word therefore fails the original raw P_m. Thus, no matter how a historical tag refines that word, its integer outer verdict is zero. The actual V4 real-word verdict is +1. At h=1 the same difference is present in the physical attachment. This comparison feeds the historical compiler the actual P_m; it does not assume equality with some unrelated historical raw policy.

The word is arithmetically occupied. Choose a fixed positive-length open interior interval I_i=(a_i,b_i) in each of its four fine bins so that I_1⊂(μ,μ+τ). The intervals can be disjoint and descending. Their sums can be constrained to (1/2,3/5): the displayed sum is 1921/3840−2e/3−χ/4>1/2 with the actual buffers, with room beyond the fine uncertainty. For all large N each window (N^{a_i},N^{b_i}) contains more primes than can divide N. Consequently each such product q is an actual coprime squarefree modulus with modulus q>N^{1/2}>D_N=floor(N^{191/384}). It also admits a primitive CRT character of conductor f=q by selecting any nonprincipal character modulo each prime, so f>H_N=floor(N^{1/2}/log(N)^{2097177}). These two cutoff conditions do not exclude this difference. This does not claim a nonzero high discrepancy at a specified occupied HB row, nor exclusion from its regular-eligible cells.

## 3. Why a fixed strip is not log-sparse, even in AP incidence

Let P_i be the primes in the four fixed open exponent windows not dividing N, and Q be the distinct products q=p_1p_2p_3p_4 with p_i∈P_i. The windows are disjoint, so this parameterization is injective. By ordinary Mertens (and deletion of at most log(N)/log(2) divisors of N, all at least N^{min a_i}),
$$
L_i(N)=\sum_{p\in P_i}\frac1p\ \longrightarrow\ \log(b_i/a_i)>0.
$$
The same limit holds for 1/(p−1) since the difference is bounded by an integer-square tail going to zero. Therefore
$$
\sum_{q\in Q}\frac1q=\prod_i L_i(N),\qquad 
\sum_{q\in Q}\frac1{\varphi(q)}
 =\prod_i\sum_{p\in P_i}\frac1{p-1}
 \longrightarrow A_\tau:=\prod_i\log(b_i/a_i)>0,
$$
and the first product has the same positive limit. For m=N−n, 1≤m<N, put r(m)=Σ_{q∈Q}1_{q|m}; this is actual incidence of n≡N (mod q), not merely geometric volume. Since |Q|≤N^{3/5},
$$
\sum_{m<N}r(m)=N\sum_{q\in Q}1/q+O(|Q|)\sim A_\tau N.
$$
Also
$$
\sum_{m<N}r(m)^2
 \le N\sum_{q,q'\in Q}1/[q,q']
 \le N\prod_i (L_i(N)+L_i(N)^2)=O_\tau(N).
$$
Indeed the equal-prime terms in slot i sum to L_i(N), the unequal ones are bounded by L_i(N)^2, and no prime can occur in two different slots. Cauchy–Schwarz thus shows that a positive, τ-dependent fraction of integers is incident to these moduli.

Even imposing (n,N)=1 cannot fix an absolute support argument at accuracy 17. Count each q using inclusion-exclusion: the first moment becomes φ(N)Σ_q(1/q)+O(|Q|2^{ω(N)}) since (q,N)=1. The error is N^{3/5+o(1)}, using ω(N)!=O(N) (indeed ω(N)!≤N). The elementary product bound φ(N)/N≥1/(ω(N)+1) gives a first moment ≫_τ N/log N and the same second moment applies. There are hence ≫_τ N/(log N)^2 coprime integers in this union. The strip's tiny coefficient A_τ is fixed, independent of N; it cannot provide a factor (log N)^{-17}. These incidence estimates do **not** bound from below the centered prime-product sum or any primitive-character projection, which can cancel. They rule out the proposed generic support/divisor-moment payment, not a new signed transfer theorem.

## 4. Least honest repair / remaining cut

Do not let τ vary with N as a way to pay this error: that changes the accepted pre-N policy and physical ρ. Nor does subdividing the strip solely in a proof remove its actual coefficient discrepancy. The two valid alternatives are:

1. Give the historical decomposition a bank whose amplitude is the actual real-word k (a characteristic number attached to the complete fine word); prove that the affected atom materialization/eligibility and analytic supplier use exactly the same physical support and ρ. Old integer-surjectivity/raw-witness assumptions are not inherited. Local reductions already verified can transfer where their literal new premises are proved. This is a possible repair of the coefficient binding, not an estimate and not a directive to rebuild unrelated compiled modules.
2. Keep the old compiler's accounting but prove a genuinely signed transfer on the literal difference Δρ=ρ_real−ρ_integer, or the precise projected difference including any changed eligibility terms. The transfer must use the original row weights, physical q>D_N, primitive f>H_N, actual owner bank and non-Brun scope; it asks for uniform O(N/log^17 N) at the existing S1 upper consumer. The real per-row norm cannot be replaced by an absolute strip estimate, nor by cancellation across HB rows after the consumer takes absolute values. A new transfer alone would not close the independent old shell estimate if that estimate is still open.

The existing [S1 fixed-17 consumer L21–90](https://github.com/UyNewNas/goldbach-formalization/blob/e26103cd9bdf7b82f13f12c36c785e2d76ecde70/docs/source-only/20261129-p3b-pp-hdistribution/evidence/f043_conductor_loghalf_20261208/UpperConductorLogHalfApplicationCheck.lean#L21-L90) and [Above definition L17–36](https://github.com/UyNewNas/goldbach-formalization/blob/e26103cd9bdf7b82f13f12c36c785e2d76ecde70/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualTaggedHighConductorAbove.lean#L17-L36) fix these consumers and row exclusions. Full [frozen F043](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex#L489-L503) is a larger all-A upper/lower/marked statement. F041 remains a separate analytic input; its medium result has not been assumed or substituted here.

Audit: F043 | actual S1 fixed-17 upper consumer | old high-conductor shell still open; same-ρ support identification specifically falsified, absolute-wall repair excluded | newly accepted exact negative statement, no new analytic supplier | no numerical coverage | explicit real/prime exponent witness and Mertens/divisor proof, with immutable source pins | actual tagged bank or signed transfer and shell | OPEN, zero new frozen formula closures.
