# F037 V4 — exact same-ρ projection, rounding and small attachment

**Result (paper-level).** For the actual complete buffered P_m whose rank-six parent, rank-eight owner, tail and finite wall alphabet were restored in the previous F037 handoff, the same physical ρ_N used in F037.signed obeys, for every sufficiently large even N,

$
D_\rho(N):=\frac{\log N}{C_N}\sum_{q\ge1}\frac{\rho_N(q)}{\varphi(q)}
\le D_P(N)+u,\qquad
D_P(N)=\frac{\log N}{C_N}\sum_{d\mid P_N(N^a)}\frac{\lambda_P(d)}{\varphi(d)},\quad a=19/96.
$

Here u is *only* the second implementation reserve. The proof gives each of the two implementation charges limsup <u/4 by one pre-N parameter choice, and the identical ρ is a nonnegative rough-indicator majorant. This pays F037.reprice.projection, round.rev1–3, beta and the implementation part of choose. It does not assert D_P≤E+u: that is the separate actual same-policy ordinary gain ledger. When that input is accepted, the same ρ has D_ρ≤E+2u<K with the frozen strict slack. No F043/PP, price, geometry or new external theorem is used. Mathematical proof with source-level supplier matching; no new Lean compilation or kernel credit.

## 1. Raw presieve is an exact positive-exit identity

Let $\mathcal P=\{p<N^a:p\text{ odd prime},p\nmid N\}$, $\mathcal S=\{p\in\mathcal P:p<w=N^\omega\}$, $\mathcal R=\{p\in\mathcal P:p\ge w\}$, $g(p)=1/(p-1)$, extended multiplicatively to their distinct products, $V_N(x)=\prod_{p<x,p\in\mathcal P}(1-g(p))$. At the endpoint w equality goes to rough; all these are actual deleted prime sets. Use the same original raw tree on the full and rough carriers: in descending order all rough positions precede every small position and no cap or owner depends on a later prime. Raw coefficient $\lambda_P(d)=(-1)^r 1_{\text{raw kept}}$ for the ordered prime product of rank r. The first rejected selected prefix is always odd (failed first cutoff or own odd cube), because even ranks never reject.

For any finite carrier B in this order and any $0\le x_p\le1$, complete all formally possible subsets and split every rejected subset at its unique first failed selected prefix F. Its remainder is any subset of primes of B below the last p_F. Summing that remainder yields exactly

$
T_B(x):=\sum_{\mathrm{kept}\ d}(-1)^{r(d)}\prod_{p\mid d}x_p
=\prod_{p\in B}(1-x_p)+
 \sum_{F\ {\rm first\ odd\ failure}}\Big(\prod_{p\in F}x_p\Big)
  \prod_{p<p_F,\ p\in B}(1-x_p).
$

This identity includes the empty subset and is valid for x_p=1 as well. With x_p=g(p), true first exits in $\mathcal R$ are precisely full first exits with last prime ≥w. Multiplying $T_\mathcal R(g)$ by $V_N(w)$ restores *exactly* the full Euler product and exactly their full tails, including all small primes. Hence $T_\mathcal P(g)-V_N(w)T_\mathcal R(g)$ is the positive sum of first exits with last prime <w. No sign multiplication of individual truncated leaves, no adjustment of a rank8 parent, and no assumption that the rounded kept-word family is a tree.

## 2. The actual physical ρ and its pointwise and density identity

The accepted actual P_m gives the raw keep truth on every strictly descending real lift. For each weakly decreasing label word use the original fine half-open intervals of diameter at most τ. Empty lift gives k=0; on a nonempty lift domain, even r is EXISTS and odd r is ALL. Set $a_N(d)=(-1)^r k(\mathrm{word}(d))$ for the true squarefree rough carrier, with a_N(1)=1 and zero beyond the same J. Then $\Delta(d)=a_N(d)-\lambda_P(d)\in\{0,1\}$. For r>J, raw and rounded are both zero (a raw retained word has exponent sum <0.599, but r rough factors have total ≥rω). No arithmetic occupancy may replace the real lift condition.

Use the exact original small Rosser $b^-,b^+$ on $\mathcal S$ at level L. In the unique support factorization $q=dh$, d rough, h small, set

$
\rho_N(q)=a_N(d)b_{\mathrm{sgn}(a_N(d))}(h)
$

and zero outside. For c=0 either sign gives zero. Coprimality of the support halves gives unique factors, $\varphi(dh)=\varphi(d)\varphi(h)$, squarefree genuine support and $|\rho_N|\le1$. These are the same $a_N,b^\pm,\rho_N$ in the finite three-factor transport, not a second density-only weight.

Use $x_p=1_{p\mid n}$ for any integer n in the raw rough identity; its Euler product is the actual rough-prime indicator $I_\mathcal R(n)$. The rounded divisor sum dominates it by Δ≥0. Exact small Rosser sandwich $B^-\le I_\mathcal S\le B^+$ yields

$
\sum_{q\mid n}\rho_N(q)=\sum_{d\mid n}a_N(d)B_{\mathrm{sgn}(a_N(d))}(n)
 \ge I_\mathcal S(n)\sum_{d\mid n}a_N(d)
 \ge I_\mathcal S(n)I_\mathcal R(n)\ge0.
$

The sums are always over the finite actual supports; the product identity therefore applies to n=0 and negative n as well. The lower small weight is selected by the sign of a_N(d), not by the sign after multiplying b.

Write $V^\pm_N=\sum_h b^\pm(h)/\varphi(h)$. The exact same rank-coefficient attachment yields

$
B_N := \sum_q\rho_N(q)/\varphi(q)
       -V_N(w)\sum_d a_N(d)g(d)
=\sum_d a_N(d)\big(V_N^{\mathrm{sgn}(a_N(d))}-V_N(w)\big)g(d).
$

Every summand on the right is nonnegative by the actual small density sandwich. Its sum is bounded by $\mathcal E_\beta(D)V_N(w)M_N$, $M_N=\sum_d|a_N(d)|g(d)$, by the exact small Rosser error in §4. This uses absolute rough mass, not the signed sum.

## 3. Deletion/insertion with no additional rank charge

For each fixed m, let $C_m$ bound the total early wall count plus the count of distinct terminal cap values (twice this is also harmless). The actual first eight slots use a finite table of affine boundaries and odd gates. In higher slots, the cap never changes and each extra odd gate contributes at most one wall $H_j=\lambda$ per admissible frozen cap. Constant identities do not define changing walls; exact equalities use the same prescribed branch. Thus at any rank r≥1 use a normalized list of ≤$C_m r$ nonconstant affine walls; each maximum absolute coordinate coefficient is 1. The numerical positions of λ enter only through intercepts; the bound is uniform in those positions, depends on the fixed coarse policy/table size, and is independent of β,ω,J,τ and N. It is not a uniform-in-m claim.

If Δ(d)=1, the actual decreasing real coordinates and some other real lift of its same fine word have opposite raw truth. Their segment stays in the strict-order cone, has each coordinate diameter <τ, and must meet an actual wall (including a possible endpoint). Thus at the actual point some normalized affine wall $W(t)=c_0+\sum_i c_i t_i$ satisfies $|W(t)|≤r\tau$. For this W choose once and for all a coordinate i with $|c_i|=1$. Delete that prime p from the squarefree factor set. If T is the remaining unordered set, $r=|T|+1$ is fixed. For fixed T and W, the sorted list of T fills all positions except i uniquely, so the insertion of p into that position is the only degree of freedom; at most one product for each p. The wall forces its exponent into an interval of length ≤2rτ, potentially clipped by the order and the rough cutoff. There is no second choice of i to pay.

For fixed r,ω,τ use the finite prechosen grid of width rτ intersected with [ω,a). Any interval of length ≤2rτ is covered by at most three consecutive cells, plus harmless endpoint conventions (the pair of endpoints belongs to actual half-open cells, or contributes O(N^{−ω})). The actual prime reciprocal measure of every fixed cell tends to its $\int dt/t$ by F027.measure. Replacing 1/p by 1/(p−1) costs O(N^{−ω}); deletion of p|N costs ≤ $\log N/[(N^\omega-1)\log2]$, uniformly along even N. The finitely many cells and ranks $1≤r≤J$ give a common single o_N(1), independent of T and wall placement. Thus the sum of g(p) over the allowed insertions is ≤$3r\tau/\omega+o_N(1)$ per wall. This remains valid arbitrarily close to the fine-grid equality walls.

Now sum over T **once**. By nonnegative overcounting possible walls, weighting exact factorizations with $g(T)g(p)$, and using $r≤J$,

$
E_{\rm round}:=V_N(w)\sum_d\Delta(d)g(d)
\le V_N(w)\left(\frac{3C_mJ^2\tau}{\omega}+o_N(1)\right)
  \sum_{T\subseteq\mathcal R}g(T).
$

The total subset mass is $\prod_{p\in\mathcal R}(1+g(p))\le V_N(w)/V_N(N^a)$, because $1+g≤1/(1-g)$. F025 gives respectively the limits $a/\omega$ of the ratio and $2e^{-\gamma}/\omega$ of $V_N(w)\log N/C_N$. Consequently

$
\limsup_N(\log N/C_N)E_{\rm round}
\le 6a C_m J^2\tau/\omega^3
\le 24a C_m\tau/\omega^5
$

with $J=\lceil (599/1000)/\omega\rceil+3<2/\omega$, since $\omega<a$ and $599/1000+4a=1043/750<2$. The constants deliberately round $e^{-\gamma}$ up to 1. There is no $J^3$ loss from summing rank again. This is the actual ReviewDensity rev1–3 application to the restored policy, not its older exponentially expensive slab-sum.

## 4. Exact A-EXT-05 and the common pre-N choice

Fix any allowed common ν>0 and use the **actual** Rosser instantiation D=N^ν, L=D^β, $w=D^{\beta^2}=N^\omega$, $\omega=\nu\beta^2$, enumeration cap=N, 0<β<1/8. The latter cap contains every p<w since we require ω<a<1. Use

$
\mathcal E_\beta(D)=C_s\left(e^{-1/\beta}
  +e^{\sqrt{K_s}-1/\beta}(\beta\log D)^{-1/3}\right).
$

This is the exact imported A-EXT-05 error used by actualSmallRosser_density_sandwich, uniform in even N and enumeration cap after β is fixed; $K_s$ is its dimension constant, not the manuscript's upper K. For fixed β and ν, N→∞ gives $C_s e^{-1/\beta}$, not zero. Since $M_N≤\prod_{\mathcal R}(1+g)≤V_N(w)/V_N(N^a)$, the *same ρ* attachment satisfies

$
\limsup_N (\log N/C_N)B_N
 \le 2a C_s e^{-1/\beta}/\omega^2
 = 2a C_s \nu^{-2}\beta^{-4} e^{-1/\beta}.
$

This remains independent of J and τ, which have not yet been chosen. Summing the actual upper projection, rounding and attachment gives $D_\rho(N)≤D_P(N)+(\log N/C_N)(E_{\rm round}+B_N)$.

Choose one m from the independent actual ordinary ledger, then the common original finite families and minimum positive input exponent a*, and the fixed P_m permit margin $r_*≤1/2048$. Choose $0<\zeta<\min(r_*/128,a_*/100,\text{other given B2 caps})$, $\sigma=\zeta/2000$. Choose β now with $0<\nu\beta≤\zeta/128$, $0<\omega=\nu\beta^2<h_m$ and the displayed attachment upper bound <u/4 (exponential beats fourth power). Freeze J; choose rational τ>0 small enough for $(J+2)\tau≤r_*/128$, $24a C_m\tau/\omega^5<u/4$, and any common refinement constraint. Original half-open endpoint rules persist. Never impose ζ<ω: the permitted choices actually give ω<νβ≤ζ/128. Support inflation $J\tau+\nu\beta≤129/33554432<1/1000$, and even $\Lambda+129/33554432<0.5977$ for $\Lambda=153/256$; low ranks are below 19/48 before inflation. Therefore q≤N^{599/1000} for this actual nonzero ρ. A later trimming constraint θ*/(1−κ₀)<3/5 follows for any κ₀<1/600 if no stronger later requirements intervene (e.g. κ₀=1/1200 exact gives 3594/5995). This local analytical trim, moment order, and requested log accuracy A do not redefine ρ_N. With every choice fixed, let N increase and take the maximum actual thresholds; eventually the two errors cost <u together. The first independent u remains with the raw ordinary ledger. Optional finite constants were checked with Python Fraction exit 0, without any archive price or geometry rerun.

## Reusable source pointers and remaining cut

Source anchors: frozen [sieve-appendix.tex L317–350](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L317-L350); X37c §5 and ReviewDensity §§1–2 in the locked V4 dependency records. In goldbach-formalization@9239115d44d4034d5d95ad2101dd9ffba7069631, reuse:
- FirstExitPresieveProjection.lean blob 7882597397f241daa195ea29e11e2f447c4a8b85 L198–205; only call it on the actual *raw* P_m state.
- ActualSmallRosser.lean blob 7694cfab8b78a5df4a927ed14878935d2b4855f1 L225 onward, original integer sandwich; ActualSmallRosserDensity.lean blob 964f2774dc2900a6e6dda0d5f8f833ada2803d4a L130–199, exact signed small density supplier including the nonvanishing fixed-β floor.
- SmallRoughMainTerm.lean blob dbdededd1e3d8f3f7cea9018d625d68a3ad824b2 and SmallRoughDensityError.lean blob 1765ebb92497277a04c8a185b63b611821023f2d L82–99, whole physical density/errors for this coefficient, arbitrary actual rough support.
- FullPowerEulerNormalization.lean blob 0ab6bec46412233748f730224a7e391b01784926 L150–213, actual F025 with C_N; NormalizedSmallRosserError.lean blob 39e97a7bc9b5d47ca17758ff40e7d355debe1146, exact scalar absorption. A-EXT-05 and Mertens are the previously approved external inputs, not new assumptions.

The new source-independent mathematical step is the concrete raw policy substitution into the deletion/insertion bound and strict shared selection while retaining the exact signed physical coefficient. No new numeric table or pure Lean threshold is warranted. The one mathematical root consumer still needs D_P≤E+u on the *same* P_m and the actually selected S1 (or frozen 22-slot) net, with accepted F031 and gain budgets. Nothing here pays the separately open signed F043 estimate. This file itself has not been Lean-compiled, and no new supplier receipt is claimed by reading the pinned declarations.
