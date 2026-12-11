# F086 V26 — fixed-anchor to variable-profile real count transport, no new uniformity assumption

Baseline V25 55a9e1a537204cdd72891ebe0577e1592d3b132d, V23 8f955f34805bb2008a4e69fe09461a37d5f55e2c, V24 be8371b52cc942c26399631d36a73449c03cb881. DESIGN ONLY. Original S1 E=false, B48=408427750921032759710349/2^79, K0=67619/10000, H248, all 16 policies and full original negative domains unchanged. No Lean source/build or numerical replay. V25 numerical Seed thresholds passed; no claim of actual Seed licence. This note supplies an explicit nonuniform finite-chart transport implication and its construction atoms, not the missing F041/F043 theorem.

## 1. Fixed-family interface, required upstream proof

For each fixed admitted positive labelled chart T at total level nu, actual tuple has old product B=N^S(t), residual L(t)=nu-S(t)>0, alpha=(1-S)/L>=2, stable ceiling chi, original full/selected gates and finite-depth prime floors. Count C_N(T;r) uses literal quotient roughness cutoff N^(L(t)/r), even for a constant r (the physical cutoff still depends on the tuple). Use the same count labels and positive weights at every r. Let Theta_N(T) be same-level ordinary normalization, independent of r, finitely additive in disjoint restrictions; Theta_N/H_N tends to positive measure M(T)=4 int_T dmu/L (or the actual corresponding parent measure at descendant level, without assuming that every descendant has four-slot density). H_N>0 eventually.

At generation j the required actual fixed-anchor statements are, for each fixed chart T and fixed r in closed grid cell I_i whose physical cutoff is admitted on all T:
  C_N(T;r)/H_N <= (A(r)-H_j[i]/Q80)*M(T)+epsilon,
  C_N(T;r)/H_N >= (a(r)+h_j[i]/Q80)*M(T)-epsilon.
The lower statement is for r>=2; below 2 use zero lower count. Each statement has its own eventual threshold. It is essential to require the cell-specific bounds at BOTH closed endpoints, not just lookup-min at knots; the latter alone cannot license the larger adjacent cell entry at a knot. If only interior estimates are available, prove endpoint transport separately (section 3). H_j,h_j here are integer arrays, not formal proofs of real count licence. A,a are original normalized ordinary multipliers. Absolute error formulation avoids dividing by zero chart mass; weighted or restricted chart forms require genuine supplier binding. No uniform threshold over all charts or r.

## 2. Pointwise sandwich and finite refinement

For a continuous actual profile r(t)>0, all other physical data fixed, compare r_-<=r(t)<=r_+. Since L(t)>0 and N>1, N^(L/r_+)<=N^(L/r(t))<=N^(L/r_-). Literal roughness is decreasing in cutoff, hence C_N(T;r_-)<=C_N(T;r(t))<=C_N(T;r_+). This is a finite positive count inequality; does not hold for arbitrary signed Rosser coefficients. For lower comparison at r_- verify cutoff admission. On a compact chart with L/r(t)<chi by a fixed margin and r>=rmin>0, choose interval width d so Lmax*d/rmin^2 is smaller than margin; all comparison anchors then admitted (or restrict to r>=2 for lower; at exact structural equality prove by one-sided limiting argument, not delete the chart).

Use a finite chart partition before N. Split profile range at all grid knots and further into intervals of width <=d, keeping one closed cell per interval. Constant knot components are separate and use certified adjacent minimum (or a genuinely licensed single cell bound); proper nonconstant level walls can be covered by small strips. For continuous affine-rational profiles with denominator bounded below, a finite rational microbox refinement covers compact off-wall sets; boxes crossing a proper wall lie in a vanishing-width strip. If chart restrictions are already supported by the actual supplier, use exact half-open ownership directly. Otherwise retain disjoint interior boxes and apply actual positive U to discarded boundary tuples for an upper count. For lower counts discard boundary contributions by nonnegativity. Do not infer small actual count from Lebesgue-nullness alone. No assumption of general measurable-set PP. Exact structural constant knots are not proper walls. For remaining chart T_k, take anchors r_- and r_+ in its closed cell, fixed before N. Apply actual fixed-anchor bounds, with epsilon_k=epsilon/(4 max(1,m)), to sandwich variable profile count.

## 3. Endpoint transport (conditional on interior fixed-anchor licence)

For upper count at a cell right endpoint b, an anchor r<b gives SMALLER count and cannot give upper by monotonicity. Likewise lower at left endpoint a cannot be obtained from r>a. Use actual adjacent right-side licence if sufficient, or derive boundary cutoff payment. More precisely for x<y in same admitted compact range:
 C_N(T;y)-C_N(T;x)=sum over actual marked tuples and quotient n with least prime q in [N^(L/y),N^(L/x)), residual quotient rough at q.
This follows by the exact least-prime partition including repeated primes and n=1 cancellation (V7). A genuine positive product-family bound on this added-prime strip gives, for any fixed x,y, limsup (difference/H_N)<=D_T |y-x| with finite D_T. Need actual rough envelope and reciprocal-prime normalization for these labels and level, not a bound on the difference of two signed main terms. On a compact range with rmin>0 and residual/floor positive, the q logarithmic coordinate lies between L/y and L/x; the band width <=Lmax|y-x|/rmin^2. Product mass has bounded density there; prove finite chart strip upper with U and the same residual rough mass; units handled separately by existing V5 bounds (not assumed zero). All constants depend only on fixed compact chart and fixed admission. If that positive strip supplier is not available, endpoint licence remains OPEN. For b choose fixed x<b close to b, pay D_T(b-x), then use interior upper and continuity A; for a choose fixed y>a and subtract D_T(y-a), then use interior lower and continuity a. First choose gap to fit epsilon, then choose N threshold. Other two endpoint directions follow monotonicity directly. This yields each cell-specific closed bound without assuming continuity in N or a threshold uniform in anchors. At a structural clamp exactly r=2 use cell50 or certified min as required, never erase it. Below 2 retain lower zero. At comparison with ceiling equality use an admitted smaller cutoff for upper; for lower require actual count strip payment or independent admitted endpoint theorem.

## 4. Integrate profile without uniform error in N

Let omega_A(d),omega_a(d) be moduli of continuity on the compact relevant ordinary argument range; both tend to zero. For t in T_k same cell i, A(r_+)<=A(r(t))+omega_A(d), a(r_-)>=a(r(t))-omega_a(d). Multiply by positive measure M, integrate; cell defect is constant. For upper, add epsilon_k; for lower, subtract epsilon_k. Sum finitely many charts (M is additive); total interior oscillation <=max(omega_A,omega_a)*M(T). Upper discarded count is paid by actual U; lower discarded count may be dropped but MUST pay the missing lower main integral, bounded by (sup|a|+sup h_j/Q80)*M(strip). Upper main integral on strips can be omitted only with nonnegative target integrand or with an additional sup-absolute bound. Choose strip mass and d so each payment <=epsilon/4, using finite M(T) and bounded table. Then choose common maximum of all finite thresholds. Conclude:
 limsup C_N(T;r(t))/H_N <= int_T [A(r(t))-H_j(r(t))] dM,
 liminf C_N(T;r(t))/H_N >= int_T [a(r(t))+h_j(r(t))] dM.
At proper knot boundaries use pointwise min as frozen lookup; constants on structural components use their actual selected lookup. This conclusion follows from arbitrary absolute epsilon; no interchange of limit and infinite partitions. Only a fixed finite set of charts is ever used for a given epsilon and generation. Extension to a fixed nonnegative continuous chart weight, if needed, uses lower/upper simple approximations and absolute count bounds, not signed density multiplication.

## 5. Applications and dependency boundary

W1/W2 child arguments and Buchstab child arguments are actual rational/affine profiles; preserve physical cutoff, alpha, branch, labels, old table arrays and source signs. For lower child subtraction upper strips MUST be paid. For upper child subtraction lower strips may be discarded with their missed main-integral reserve. This transport is compatible with V7 old-only induction and V25 admitted seed comparison. It cannot be used to derive a generation's fixed-anchor theorem from the same generation's variable-profile theorem: first establish generation j fixed-anchor licence using generation j-1 transported child estimates and actual anchor/action suppliers; then establish generation j transport. Seed starts from actual zero-defect ordinary and switched suppliers, not numerical seed data alone. At root V23 use fixed s_B directly; transport is needed in descendant action graph, not a new n48 row replay. V8 ordinary native density remains distinct from H248 enhanced count.

## 6. Atomic obligations (no new assumptions declared)

| ID | Inputs | Single output |
|---|---|---|
| VP01 | L>0, N>1, 0<x<=y | cutoff order |
| VP02 | literal rough predicate, VP01 | pointwise count indicator inequality |
| VP03 | fixed positive labelled finite sum, VP02 | two-sided count sandwich |
| VP04 | compact margin, Lmax,rmin,d | anchor cutoff deviation <=Lmax*d/rmin^2 |
| VP05 | grid, exact rational profile range | finite ordered subintervals inside cells |
| VP06 | continuous profile, compact interior, VP05 | rational microbox range containment |
| VP07 | proper wall equations, actual harmonic measure | small strip mass (bind existing supplier) |
| VP08 | structural constant profile, exact lookup | preserve entire knot component |
| VP09 | half-open ownership, fixed labels | exact disjoint finite count sum |
| VP10 | fixed-anchor licence, VP03–09 | per-chart upper count bound |
| VP11 | same, lower admission | per-chart lower count bound |
| VP12 | exact least-prime identity V7 | difference count as positive band |
| VP13 | compact range, positive floor | logarithmic band width bound |
| VP14 | actual positive product U, rough/unit and reciprocal mass bounds, VP12–13 | absolute band payment (OPEN real supplier) |
| VP15 | VP14, interior upper, continuity | right closed endpoint upper |
| VP16 | VP14, interior lower, continuity | left closed endpoint lower |
| VP17 | VP03, interior licence, continuity | other endpoint directions |
| VP18 | finite M, uniform continuity A,a | choose d for total oscillation |
| VP19 | bounded table and baseline, strip mass | omitted-main-integral error |
| VP20 | actual positive U, strip charts | upper omitted-count error (OPEN real supplier) |
| VP21 | nonnegative counts | lower omitted-count inequality |
| VP22 | all fixed chart errors | finite threshold maximum |
| VP23 | VP10,18–20,22 | variable-profile upper integral |
| VP24 | VP11,18–19,21–22 | variable-profile lower integral |
| VP25 | generation j-1 VP23/24, real anchors/actions, directed recurrence | generation j fixed-anchor licence (OPEN actual analytic inputs) |
| VP26 | VP25 then VP23/24 | noncircular generation transport |
| VP27 | V25 real seed + VP26, checked V19 causal certificate | H248 real licence (OPEN supplier + verifier) |
| VP28 | VP27, V23 TC01–07 and V22 certificate | original S1 F086 terminal (OPEN) |

VP01–04,12–13,15–19,21–24 logical/elementary derivations given conditional on exact inputs; VP05–09 need source geometry binding, VP14/20/25 require genuine analytic suppliers. No claim all atoms are construction-ready until those inputs proven or separately mapped to exact already licensed declarations. No new axiom/sorry/admit/native_decide/unsafe, no Lean source/build, no acceptance receipt. F086 DESIGN_OPEN, construction LOCKED. Next blocker: bind actual positive U and ordinary signed marked chart estimates with F023/F037 and F041/F043, including least-prime band licence; no numeric replay.
