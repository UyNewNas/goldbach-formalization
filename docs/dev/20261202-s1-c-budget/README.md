# S1 C-line exact budget audit

The budget calculation uses the saved endpoint values and exact rational
arithmetic. The verified ordinary start and second-start third-gain suppliers
are recorded below. The final `hLower` and frozen F089 remain open. Lean
verification of the same-policy nonnegativity and physical-density handoff is recorded in
[the baseline receipt](../20261202-s1-c-baseline/README.md).

## Source bindings

The authoritative arithmetic file is
`UyNewNas/goldbach-formalization@b6a454b7e12d9b3bb4834a3e9c4abec455c1cb0f`,
`ImbalancedChen/P5OriginalCoefficientArithmetic.lean`, blob
`6836653337106815e5a2fe2bde6691d7689a136e`.
The frozen paper is
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/numerical-appendix.tex`, blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`.
The stage map is `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458`.
The exact six archived values were compared with
`f089-source/record-0572.json` (SHA-256 is reproduced in the JSON output).

## Direct signed calculation

Using all ten stored endpoints for the eleven occurrences, with weights
`3,1,1,1,-1,-1,-2,-1,-1,-1`, let

`B = savedRoot + (ordinaryStartChange - removedH248)/4 - 2*baselineReserve`.

This is evaluated directly, without an assumption about `R_base` and without
back-subtracting any K-feedback or pairing credit:

`B = 5271085630451777928719348359171257541801824013 /
2742952509978644604793778369418231808000000000`

or approximately `1.921683153928471`.

Here `ordinaryStartChange` is **negative**, approximately
`-0.05438000377287676`; `removedH248` is positive, approximately
`0.01663942998941066`, and is subtracted. Both original reserves are retained.
No negative cost or negative-domain coverage is omitted.

For candidate `c1 = 973/500 = 1.946`, the following alternatives have positive
strict scalar slack, if the actual corresponding suppliers are proved:

| I3(h_s) lower floor | Existing restoration used | Saved endpoint after both reserves | Slack above c1 |
| --- | --- | --- | --- |
| 1/10 | No | 1.946683153928471 | 0.000683153928471 |
| 1/10 | Yes | 1.947903439848282 | 0.001903439848282 |
| 19/200 | Yes | 1.946653439848282 | 0.000653439848282 |
| 3/32 | Yes | 1.946340939848282 | 0.000340939848282 |

The restoration is the previously kernel-certified actual sourceBank floor
`5900940623085383187303 / 2^80`, entering once with coefficient `1/4`.
The exact I3(h_s) threshold with this restoration is

`63352767640028105333818774253638900566175987 /
685738127494661151198444592354557952000000000`

or approximately `0.09238624060687269`. Without restoration it is
`0.09726738428611550`. The original saved I3(h_s) value is approximately
`0.10757961993334506`.

Accordingly, a coarse same-policy I3(h_s) certificate can potentially avoid
the high precision certificates for I3(a_s), both I4 terms, and both I5 terms
in S1. The omitted five terms have now been proved nonnegative for the same actual
historical policy and are omitted through the compiled
`ordinary_third_restore_le_full_baseline` inequality. The original
full six-term F089 remains unchanged and open. The already accepted common
history, inherited caps and full limit machinery should be reused verbatim.

Priority P and the two table-increment credits are also absent from these
candidates. This requires taking the actual baseline cover and H248 costs,
or proving that retaining the stronger policy and omitting its positive credit
is valid. It does not license setting physical signed contributions to zero.

For comparison, retaining the original I3(h_s) and I4(h_s) alone gives
`1.955659994126834`, so the larger candidate c1=1.955 would still need a second
substantial historical numerical supplier. There is no need to insist on it
if the user-authorized S1 goal can be supplied with c1=1.946.

## Numerical margin to the S1 transfer

For `K1 = 3380883/500000`, the four-term positive log-series upper candidate is

`L4 = 1791104291/6225985080`.

The rational comparison is

`c1 - K1*L4 = 789811390349/1037664180000000 > 0`,

approximately `0.000761143542942`. This calculation presupposes a proved
directed log bound and actual A/B `hUpper(K1)`; it is not the terminal theorem.
The strict action compatibility `K1 < 6761767/1000000` is also checked.

## Actual root coefficients remain essential

`savedL6` is a real-number constant, not a theorem about the corrected Runbo
ordinary integral. The arithmetic file explicitly keeps
`correctedOrdinarySixth` distinct. Its `correctedOrdinarySixth_gap_exact`
is only an algebraic identity.

The frozen F084 L6 integrand has residual `V(t,u)-t-u` with the admitted
enhanced cap. `correctedOrdinarySixth` uses the fixed ordinary residual
`1/2-t-u` on its original product domain. The two cannot be identified by
naming, by a scalar budget, or by a file import.

Inspected current U6 suppliers:

| File | Blob | Remaining boundary |
| --- | --- | --- |
| P5U6AdoptedH248Binding.lean | f49101a5a0dc70f6c6e6083e0f028b07262506f2 | Integral identities and buffer limit; no scalar floor license, numerical endpoint, or physical mean. |
| P5U6OriginalRationalIntegralCertificates.lean | 507fbd2b26885b5ac813068020f004fc161ff500 | Generic rational enclosure; directedCheck_sound requires hcheck; no instantiated savedL6 comparison. |
| P5U6OriginalH248ClosedCellLicense.lean | dda2e0888de996e375a635578b4a8edad8b04d60 | OriginalClosedCellBounds h remains an explicit input; result reaches harmonic main, not the physical Y6 count. |
| P5OriginalFixedDensitySupplierAssembly.lean | c40decdd7a0ad7ed2543876c689678050899b28a | h6 remains the actual retained sixth-count estimate as a premise; original assembly also contains pairing credits. |

`argument_ge_two_iff` now gives the exact sixth-row cutoff for the original
piecewise physical level on the full pair rectangle. The enhanced branch
passes the cutoff square. From the nonenhanced boundary onward the wall is
`u + (5 / 2) * t ≤ 57 / 64 - 2 * a`. `root_squares_at_argument_ge_two`
derives the two strict prefix squares and the closed cutoff square on that
region. The existing buffered `root_squares` reuses this result. The source
module and its arithmetic consumer `CurrentChenP5CausalPrimeCorrectionPayment`
compiled strictly and passed independent kernel replay. The actual L6
integral endpoint and the corresponding Y6 count remain open.

`nonEnhanced_ordinary_numerator_eq_log` places the nonenhanced original
argument in `[2, 4]` on the admitted part of the rectangle. The associated
`nonEnhanced_ordinary_kernel_ge` applies the existing directed logarithm
enclosure and upper denominator corners to the actual ordinary numerator
with residual `57 / 64 - (5 / 2) * t - u`. Both declarations passed strict
compilation and independent kernel replay. The H248 arithmetic license and
the finite numerical endpoint remain separate obligations.

The sixth-pair analytic integral now uses the manuscript cap and the installed
H248 lookup in `P5U6ManuscriptAdoptedIntegral`. Throughout the sixth rectangle
the first cap `v(t)` dominates the other enhanced candidates. Thus the
original residual is the minimum of `1/2 - t/2 - u` and
`57/64 - (5/2)*t - u`. The cutoff is exactly
`u + (5/2)*t ≤ 57/64 - 2*a_s`. The lookup argument lies in `[2, 5]` on
the retained domain. The strict rectangle gives the same integral as the
half-open arithmetic rectangle. [Lean source](../../../ImbalancedChen/P5U6ManuscriptAdoptedIntegral.lean)

The module proves integrability, the nested quadrature with the actual
inner cutoff, and the exact decomposition into the ordinary term and all
401 H248 atoms, including knots. It passed strict compilation and an
independent `leanchecker` replay with Lean 4.33.0-rc1 and pinned Mathlib.
Six exported theorem axiom checks report only `propext`, `Classical.choice`
and `Quot.sound`. Existing compiled dependencies were reused.

An external exact-rational trial used two 128-by-128 grids split at
`mu = 25/128`. It retained 16,384 enhanced and 15,967 nonenhanced boxes.
Using an ordinary lower chord with harmonic moments and the minimum H248
floor over each closed query interval, its candidate Q80 numerator is
`3650155040099287265349857`, strictly above `30193/10000 * 2^80`.
The table file SHA-256 for that run is
`a91c371b8c69398619ebee8b17598c163fbf8b6267fa0470ed6930e2097a98ed`.
The Lean certificate below uses shorter directed series and rounds the
combined cell credit down once.
Replacing only `savedL6` by `30193/10000` in the S1 budget on this page
leaves `1.946203535637107...` after the two reserves, conditional on the
remaining suppliers meeting their endpoints. The actual H248 license,
physical density, and corresponding signed Y6 mean remain open.

### F084 S1 sixth-root certificate

`manuscriptAdoptedIntegral_ge_30193_div_10000` proves
`30193 / 10000 ≤ manuscriptAdoptedIntegral` with the original sixth
rectangle, cap switch, residual cutoff and installed H248 floor. The proof
keeps the harmonic weight `1/(ut)` by integrating the ordinary chord with
its exact logarithmic moments. The Q80 interval query uses the existing
proved table lookup, including both neighbors of a knot. The half-open
cells are disjoint and invalid cells contribute zero. The exact sum of
the 32 block numerators is `3650154368229470186643792` in Q80 units.
[Lean endpoint](../../../ImbalancedChen/P5U6ManuscriptAdoptedNumerical.lean)

`tendsto_manuscriptPrimeHarmonic` proves the reciprocal-prime limit on
this same gate, keeping all arithmetic knot tests. The finite identity
`manuscriptPrimeHarmonic_eq_totient_sum` gives the corresponding sum
with reciprocal totient weights. `manuscriptPrimePairs_quotient_count_le_Upsilon6`
embeds the same cutoff-selected pairs into the actual sixth positive count
with the same deletion mask. The certified floor supplies an eventual
strict lower bound for the unpaired harmonic sum. The connection from the
harmonic sum to the sifted quotient counts still requires the original
lower-sieve license and its same-coefficient signed prime-distribution
estimate. [Prime-harmonic transport](../../../ImbalancedChen/P5U6ManuscriptHarmonic.lean)

`s1BaselineWithSixth_floor` checks the signed saved-endpoint budget after
inserting the weaker sixth floor and paying both reserves. It is exactly
`5338343873005115758217118463356263710275424013 /
2742952509978644604793778369418231808000000000`. The original saved
F084 floor, its physical Y6 estimate, and the complete F089 baseline
remain open. [Exact scalar check](../../../ImbalancedChen/P5OriginalS1SixthBudget.lean)

The targeted strict build uses the pinned toolchain and existing imported
objects. All 32 blocks verify their column sums with kernel reduction.
The six proof and assembly modules and two representative numeric blocks
also receive independent kernel replay. The four final export types were
checked explicitly, with only the standard foundational axioms in their
transitive proof dependencies. [Verification receipt](f084-s1-sixth-receipt.json)

### F084 physical sixth count and scalar H248 license

`exists_manuscriptPhysicalDensity_ge_raw` fixes one small-sieve precision
and one large-target threshold for all original sixth pairs. The actual
residual lies in `[2*a, 1/2]`, and the rough exponent `a/R` lies in the
same interval. The fixed-exponent density theorem is the singleton
instance of the uniform estimate. The projection from the full raw
first-exit density to the same attached physical coefficient costs at
most `eta * singularSeries N / log N` per pair.

The signed finite minorant uses the original residual-gated carrier and
its actual mask. A rough-factor reserve `q ≤ N^(R(1-precision))` puts every
active full modulus under the original physical level. The proof pays
the active prime corrections using the existing total bound. It derives
the unpaired S1 count estimate from the already verified harmonic
endpoint, allocating one quarter of the tolerance each to the prime
prefix normalization, the combined raw-density and projection losses,
the signed prime discrepancy, and the prime corrections.
[Physical count proof](../../../ImbalancedChen/P5U6ManuscriptPhysical.lean)

The existing 22-anchor Buchstab contraction supplies right-endpoint
bounds for cells 50 through 199. The new scalar comparison proves that
these bounds cover the adopted lookup throughout `[2,5]`. At `s=2` the
right cell has index 50, and the adopted knot is the minimum of that cell
and its left neighbor. The comparison also covers the last knot at 5 and
feeds the original sixth row coefficient. The 22 actual Wu anchor bounds
remain inputs to this comparison.
[Scalar contraction](../../../ImbalancedChen/P2OriginalU5H248SuffixContraction.lean)

`eventually_manuscript_Upsilon6_ge_S1` takes `ManuscriptU6Suppliers`.
This specifies three estimates for the same eventual row policy.

1. The actual raw first-exit density reaches the adopted row coefficient
   with arbitrary tolerance.
2. The actual active rough factors have the support reserve for the
   chosen attachment precision.
3. The same attached coefficients have the required one-sided signed
   prime-discrepancy estimate.

The carrier, projection reserve, finite count comparison, prime-counting
normalization and numerical endpoint are discharged inside the theorem.
The three suppliers and the actual sixth count conclusion remain open,
as do the frozen F084 stronger endpoint and the F089 and S1 terminals.
[Verification receipt](f084-s1-physical-receipt.json)

### F084 entrance into the actual enhanced seed family

The manuscript uses the short seed inside the first lower Buchstab child
for the two-prefix terms. The stored integer recurrence for the archived
table supplies directed numerical values. Its enhanced seed and action
bounds concern marked prime-count families with retained ceilings and
squares. The small explicit seed for the separate original Wu source
gives a lower bound in its own family.

`manuscriptRows_strict_walls` uses target coprimality to rule out equality
on the first lower prime band, the cap switch, and the residual cutoff.
For the mixed wall the relevant integer is the literal product
`p^2*q^5`. The original pair therefore has `a < u`, physical level in
`(1/2,153/256)`, and residual `R > 2*a`. The lower graph node keeps the
larger prime selected and the smaller marked exponent as its ceiling.
The exact factor cutoff at the root is `a`.

For the first lower Buchstab child at argument `v ∈ [R/a-1,11/5]`,
the appended exponent is `z = R/(v+1)`. The graph transition preserves
the total level and selected slot, preserves both sets of squares, and
has child ratio at least the parent's ratio. The finite prime-carrier
binding identifies `z` with the actual third prime's logarithm. Its
comparison cutoff satisfies `(R-z)/(11/5) ≤ z < a` on that carrier.
[Actual root and child](../../../ImbalancedChen/P5U6ManuscriptAdmission.lean)

The seed and finite action estimates on the enhanced marked averages,
the 22 actual anchors, the coefficient support, and the signed PP
estimate remain open. The first-start third-gain archive is about
`0.0001102231`. Its weight-three credit alone falls short of the
estimated sixth-root table replacement loss. The original table route
is used for this step. [Verification receipt](f084-s1-admission-receipt.json)

The same obligation applies to all other root slots. One cannot infer the
actual C11 lower bound from the stored rational `savedRoot_value`.

If a root coefficient is replaced by a genuinely proved weaker endpoint,
charge its signed discrepancy before choosing the S1 candidate. The original
root charge is

`Q = 3*(savedL1-L1)+(savedL2-L2)+(savedL5-L5)+(savedL6-L6)
+(U3-savedU3)+(U4-savedU4)+2*(U7-savedU7)
+(U8-savedU8)+(U9-savedU9)+(U1011-savedU1011)`.

The counted endpoint decreases by `Q/4`. With I3(h_s)>=1/10 and restoration,
the available signed root-charge budget above c1 is approximately
`0.00761375939312731`; with 19/200 it is only `0.00261375939312731`.
The full exact comparisons are in `s1_budget_audit.json`.

## Exact start identity and historical-record caveat

`original_grouped_ordinary_factor_endpoint` proves that the saved grouped
credit `3 * savedL1 + savedL2 + ordinaryStartChange - removedH248` is at most
the actual unbuffered ordinary start expression. Its right side is exactly
the expression in `lowerGainOrdinaryGrouped_zero`. The two queries are
`51875 / 7784` and `31125 / 8512`, with directed Q112 numerator floors
`9713975975193128659183554636162169` and
`5073123414186945056775457275062240`. The proof rewrites the literal query
through the certified original `All40CheckedTable` reader and checks both
integers in the kernel. It preserves the grouped weighting and the subtraction
of the original H248 charge. The strict build, exact type output and independent
kernel replay use Lean 4.33.0-rc1 and the pinned Mathlib. The three transitive
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The frozen reference values are

`L1 = (4/a_s) fbar(nu/a_s)`,

`L2 = 4*((1/h_s+1)*fbar((1+h_s)/(2*h_s))-fbar(249/50)) + Hrem`.

Thus `L2+Bord-Hrem = (4/h_s)*fbar(nu/h_s)` exactly as a mathematical formula.
The existing raw and physical baseline suppliers use this ordinary expression
through `lowerGainOrdinaryGrouped_zero`. The other root terms and the final
signed count still require their own actual suppliers.

The historical record-0572 independently assembled coefficient is not the
current `directAtK0`. Their exact difference is

`Rest/4 + 1/2^81`.

The script checks this residual explicitly; it does not normalize it away
or assume that historical raw_c already includes the later restoration.

## Reproduction and acceptance level

Run `python c-s1-budget/audit.py` from the shared scratch workspace. All
decisions use Python Fraction; decimal values are display only. The script
reconstructs `savedRoot` and `directAtK0` exactly and checks both against the
literal Lean arithmetic values. Its first bridge assertion identified the
1/2^81 difference above and was corrected to preserve that exact residual.

This is a read-only source and rational audit. It establishes a cheaper
candidate numerical threshold and a precise debit ledger. It adds **0**
kernel-certified numerical cells, **0** S1 terminal closures and **0** frozen
formula closures. All physical mean, distribution, policy identity and
independent-error obligations remain explicit.

## S1 third-gain fibre and exact corner replay

The frozen `num:third-lower-gain` integrand uses the genuine normalized upper
factor. On an affine fibre the residual argument has the form \(d/z+b-1\).
`lowerGainThree_affineFiber_integral` evaluates the difference of the two
weighted factors by the four numerator values \(L(d/z+b)\), using the original
coupled sieve equation `hasDerivAt_L`. The old branch has \(b=0\).
`lowerGainThree_affineFiber_lower_of_corners` applies the existing
`upper_antitone_gt_one` separately to the two residuals, which handles fibres
that cross the initial-strip boundary. `lowerGainThreeCornerFloor_le` then
uses `original_compact_numerator_encloses` with the four directed Q112
endpoints. In the subtracted term the left query is rounded up and the right
query down.

`lowerGainIdealThreeKernel_eq_of_history` identifies the normalized kernel on
the retained history. `lowerGainThreeCornerFloor_le_ideal` bounds its actual
third-coordinate integral for a slice, including the factor \(4/(xy)\).
`lowerGainThree_constantCore_W_le_ideal` and
`lowerGainThree_constantCore_tent_le_ideal` prove that the producer's endpoint
conditions imply an affine cap lower bound over the whole slab. For a mask,
the increasing plane uses the lower outer corner and the decreasing plane
uses the upper outer corner. Both compare against the same original cap.

From the project root, run `python3 -B docs/dev/20261202-s1-c-budget/replay_third_corner.py`.
The exact rational replay uses the frozen constant-core cap selection, a
900 history mesh at \(h_s=19/125\), and the literal 16,384-mesh Q112 recurrence
and interpolation for numerator queries in \([2,12]\). The two logarithmic
factors use the existing `logLower 8`. It checks the strict
history gate and both affine cap endpoints for every retained slab, and pays
the factor of one half on the diagonal. It uses 9,439 outer boxes and 15,127
distinct positive slabs. The total numerator is
`139150962662226430676214350228257305671816573007` over \(2^{160}\), with
`32 * numerator > 3 * 2^160` checked on integers.

At mesh 400 the archive's tighter common-corner method suffices with 2,667
positive slabs in the range \([2,12]\), using the independent Q128 stream.
It needs the translated upper-factor difference comparison across \(s=3\).
The separate-corner method trades more arithmetic rows for direct reuse of
the actual upper-factor antitonicity. The full original M1600, affine core,
and ordering strip remain part of the frozen high-precision path.

The four changed Lean modules compiled with `warningAsError=true` and
`autoImplicit=false` in the pinned Lean 4.33.0-rc1 environment using the
accepted dependencies of `5b7c4be`. Each passed a separate `leanchecker`
replay. The four existing downstream modules ending at
`P5OriginalLowerSourceFullBaseline` also recompiled strictly, and the latter
passed its own replay. The exported theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

### Ordered integration and finite row assembly

`lowerGainThree_slab_integral_ge` transports the original kernel to the
product measure using the existing `finPrismEquiv` and applies Fubini to the
certified third-coordinate slice. The two outer coordinates have mass
`log(xr / xl) * log(yr / yl)` on a rectangle. The strict diagonal region has
mass `log(xr / xl)^2 / 2`. The diagonal proof reuses the original closed
triangle formula after removing its null edges. Open slab boundaries make
interval separation sufficient for ordinary disjointness.

`LowerGainThreeRow.Valid.credit_le` uses the rational cutoff and history
conditions, the original cap-plane endpoints, the Q112 slice floor and
`logLower 8` to bound the actual integral of an admitted row.
`LowerGainThreeRow.sum_credit_le` puts any finite collection of such
coordinate-separated rows into `lowerGainFullThreeIntegral S`. The same
positive box, third-layer cap and factor 4 occur in the physical baseline.

All four changed Lean modules and the physical-baseline consumer passed
strict compilation and separate kernel replays. The nine checked interfaces
use only `propext`, `Classical.choice`, and `Quot.sound`. The external replay
also checks separation of its outer boxes and retains the same exact total.
Lean checked the geometry of one rectangular and one diagonal replay row,
including their disjointness at the shared endpoint `43 / 900`. Their Q112
numerical credits were outside that check.

### First checked Q112 credits

`lowerGainFullThreeIntegral_second_block00_credit` integrates four actual
constant-core slabs at the second start. The original producer supplies the
outer boxes and affine cap branches. Clipping their left endpoints at the
query cap `36863 / 16384` keeps the four queries of each slab within the
original checked node prefix through index 36864.

`checked_reader_prefix_eq_original` establishes exact equality with that
prefix of the original recurrence. The archived `Block00FullCheck` supplies
all 4,096 update equations. Lean checks the sixteen directed Q112 queries,
the geometry and pairwise separation, and the downwards-rounded Q160 credits.
The four integer credits sum to `844585944022542707187448083345283669099194`,
giving the original integral a certified lower bound of about
`0.00000057788915349`. These four slabs are clipped pieces of the candidate
regions, so a larger sum must check separation with its other pieces.

The four changed modules and `Block00FullCheck` passed strict compilation or
the archived proof's build settings and separate Lean kernel replays. The new
partial integral bound and the integer credit summation theorem depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

At this checkpoint the 900-mesh replay was still external. The endpoint
below now checks the sufficient finite geometry, separation, Q112 evaluation
and aggregate for `I3(h_s) ≥ 3/32`. Frozen F089 and the S1 terminal remain open.

### Grouping the full candidate

`LowerGainThreeRow.sum_checked_credit_le_on_history_grid` proves that rows in
distinct original 900-mesh boxes are coordinate separated. The full candidate
fits into 4,836 such boxes. The largest group has 126 rows, and the external
replay checked 89,238 within-group pairs. Rounding each row downward at Q160
gives the candidate numerator
`139150962662226430676214350228257305671816572967`, which still passes the
strict integer comparison to `3 / 32` externally.

The original `Block04FullCheck` now uses the qualified initializer and a
single rewrite for the repeated slot 0. Its 4,096-step check passed strict
compilation and a separate kernel replay. Its stored data and page arithmetic
are unchanged. `Block31FullCheck` now uses the existing 64-page aggregator
from `CheckerCore`. All 40 original data modules and all 40 block checks
compiled with the pinned toolchain. Their `All40CheckedTable` assembly
passed an independent kernel replay. `storedReader_eq_original` binds the
table to the original recurrence on the complete checked query range and
also passed strict compilation and replay.

`LowerGainThreeCertificate.Page` stores checked groups and an exact integer
subtotal. `lower_bound_of_pages` uses each page proof once and compares their
ordered sum with the original integral. Its only transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`. Two reproducible commands
from the repository root regenerate the complete finite input and its Lean
source:

```sh
python3 -B docs/dev/20261202-s1-c-budget/replay_third_corner.py --emit-data .lake/f089-rows.json
python3 -B docs/dev/20261202-s1-c-budget/emit_third_certificate.py .lake/f089-rows.json .lake/f089-cert-src
```

The unrestricted emitter produces 213 candidate pages. A local cold build
of the analytic dependency graph reported
missing `MathlibNt.Wu2008DoubleSieve.ReboxingSorted` and
`ImbalancedChen.F073Auto.Final`. The warm analytic dependency graph has
source and object bindings in the existing receipt. The compiled S1 endpoint
is assembled from the sufficient set of pages below.

The two checked prefix pages add 42 clipped slabs from history boxes
`(128, 123)` and `(131, 122)`. Their integer credits sum to
`23508711994761552129243523882015490811845385`, giving the actual integral
the lower bound `0.000016085313484625864…`. The page subtotal, group order,
168 directed Q112 queries, geometry checks, and integral theorem compiled
strictly and the final module passed independent kernel replay. The complete
candidate can overlap these clipped slabs and must use its own row checks.

### Certified S1 second-start third gain

`three_div_32_le_lowerGainFullThreeIntegral_second` proves `3 / 32 ≤
lowerGainFullThreeIntegral S` for every original `CompactStart` with
`S.start = .second`. The 210 selected pages contain 14,749 slabs in 4,833
ordered history boxes. Each page uses the original checked Q112 table for
the four directed queries per slab. The endpoint uses the ordered family
of checked pages, so the same integral, history gates, cap rules and
measure normalization apply. [Lean endpoint](../../../ImbalancedChen/Certificates/F089Third/Endpoint.lean)

The checked Q160 credit numerator is
`138796351862205580058440116625566547909877376276`. The final proof compares
it with `3 / 32` after dividing by `2^160`. Pages 145, 164 and 182 are
omitted from the endpoint because the original analytic environment could
not reduce their larger checks within the tested resources. The selected
proof uses only the 210 successfully compiled pages. Reproduce the selected
source in a fresh output directory with:

```sh
python3 -B docs/dev/20261202-s1-c-budget/replay_third_corner.py --emit-data .lake/f089-rows.json
python3 -B docs/dev/20261202-s1-c-budget/emit_third_certificate.py .lake/f089-rows.json .lake/f089-s1-verified-src --exclude-page 145 --exclude-page 164 --exclude-page 182
```

The 210 pages compiled strictly against the pinned analytic dependencies.
The final verification restored their archived objects, matched all 210
source hashes, strictly compiled the endpoint and replayed it independently.
The exact theorem type and the transitive axioms `propext`, `Classical.choice`
and `Quot.sound` were checked in the same successful run. [Verification receipt](f089-third-s1-verification.json)

The bound supplies the actual third integral in the S1 start-density
inequality. The full six-integral numerical endpoints, the remaining actual
root suppliers, the complete signed cost coverage and the same-coefficient
signed PP estimates are still needed for frozen F089 and the final count.

### Original finite-seed numerical floor and Buchstab envelope

The scalar input `sv:seed-base-certificate` now has an unconditional Lean
proof for the original repaired functional `actualJ2omega` at
`K_seed = 681/100`. The theorem `manuscript_seed_base_certificate` proves
the frozen bound `11672890052052913 / 576460752303423488`. The bound implies
both the safe base `20249/1000000` and the initial defect `1/50` strictly.
The coefficient signs, the fifth-region rough replacement, the division
by five, and the two unit surfaces in the switched bounds are explicit
in the Lean definitions. The seven switched constants reduce to
`70893/125000` at the frozen parameters.

The directed Q80 proof uses 879 midpoint cells for the thirteen real
integrals and 104 closed cells for curvature bounds. It proves the stronger
directed endpoint `24501378887088915657604 / 2^80` before comparing it to
the manuscript rational. The proof uses the actual interval integrals,
exact logarithmic fibre identities, and kernel-checked finite arithmetic.

The original pointwise envelope is available in the two-argument form
`actual_buchstab_le_original_envelope` for `v >= u >= 1`. Its application
`actual_omega_cap_on_original_triples` covers the original seven switched
three-prime domains at every `alpha >= 2`, with the next-to-last prime as
the cutoff. [Frozen manuscript](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L923)

The remaining cut is the collection of ordinary and switched termwise
count estimates on the same admitted marked family, including unit
counts, the four weighted feedback steps, and the H248 lease for the
sixth pair. The F084 physical count, full F089 baseline, and S1
`hLower` remain open. [Verification receipt](f084-seed-base-receipt.json)

### Frozen short-seed feedback and the four scalar updates

`actualFeedback_exact_seven_logs` identifies the original W2 feedback
with the three singleton integrals and four supported pair integrals
in `sv:seed-feedback-integral`. The two anchor terms vanish at the short
seed. The four pair terms retain their fixed and moving profiles. Their
support is precisely the original `E_i`, with only `D5+` used in the
fifth term and the full `D6` rectangle retained. Splitting the two moving
profiles and the fifth term into affine fibres gives eleven integrations.
The common factor remains `1/5`. [Frozen manuscript](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L965)

`manuscript_seed_feedback_certificate` proves the original lower
endpoint `75057365825327405/576460752303423488` for `lambda`, which is
strictly above `13/100`. Its directed Q80 calculation uses 421 midpoint
cells and 88 curvature cells for the eleven pieces. The recorded lower
integer for the feedback at `J0 = 1/50` is
`3152810594401038633781` at scale `2^80`.

`manuscriptSeedRound_paid` instantiates the previously proved seed
base and the new integral feedback at each of the four directed seed
values. The fourth directed value `23273777353/10^12` strictly exceeds
`2327/100000`.

The same-level geometry preserves the upper child cutoff and inherited
ceiling in all four pair terms and all three nested singleton terms. The
square inequalities continue to hold after removing the same selected
old subproduct from the level and the marked prefix.

The physical seed still needs the termwise ordinary and
switched count estimates on the same admitted marked families, with
the unit counts and signed remainder retained. Once those estimates
are proved, the four physical feedback rounds can supply the H248 lower
child of the sixth-prime consumer. F084, the complete F089 baseline and
S1 `hLower` remain open. [Verification receipt](f084-seed-feedback-receipt.json)

### The marked twenty-one-term comparison at the original residual level

`twentyOne_source_comparison_on_labels` proves the actual weighted count
inequality at the common level `Q`. Write `B` for a label's prefix product
and `R = Q/B`. The source is sifted at `R^(1/(11/5))` and the residual
counts use the `B*N` mask. The right side retains the signs
`+Gamma1 - Gamma2 - Gamma3 - Gamma4 + sum(Gamma5,...,Gamma21)` and the
original ordered words and thresholds. The rearrangement by fibres of
`B` preserves the sum of the individual label weights in every term
and in `Theta_Q`.

For fixed positive `eta` and `epsilon`, one threshold works for every
eligible even `N`, every `Q <= N`, and all finite nonnegative label
weights. The support requires `B > 0`, `R > 1`, each prime factor of `B`
at least `N^eta`, and `R^(1/(227/50)) >= N^eta`. The selected square
collisions and the three negative bad-prime windows each use at most
`(epsilon/2) * Theta_Q` at the same `Q`.

`unit_prefix_subset_quotient` retains every source point of residual
quotient one, including the two unit surfaces for Gamma20 and Gamma21.
`mem_quotientCarrier_iff_of_coprime` proves that the masked switched
carrier agrees with literal roughness when the residual quotient is
coprime to `B*N`. The frozen formula uses literal `P^-(n/d) >= y`.
The next proof below supplies the uniform cost for the exceptional
outputs sharing prime factors with `B*N`. [Frozen manuscript](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L633)

The ordinary and switched termwise count estimates on the admitted
families, the four physical feedback rounds, and the actual H248 lower
child also remain open. The masked estimate supplies one prerequisite
of the physical F084 count. The complete F089 baseline and S1 `hLower`
remain open. [Verification receipt](f084-twenty-one-receipt.json)

### Literal rough quotients for the fixed seed's twenty-one terms

`twentyOne_literal_comparison_on_labels` proves the signed comparison
using literal roughness at the fixed seed tuple
`(11/5, 227/50, 353/100, 29/10, 61/25)` and the half-open bands from the
handwritten band-count verification. The labels, physical level `Q/B`,
three negative terms, full fifth pair region in the half-open convention,
and all 22 ordered word occurrences for terms 7–21 are retained. The
definition of the literal count includes cofactor one. The independent
interface check exercises that endpoint. `literalCount_eq_markedQuotients`
identifies each count with the number of elements of the actual
`{(N-p)/B | p < N, p prime, B divides N-p}` satisfying the exact
`Q_d(y;n)` predicate. [Frozen source](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L633)

The comparison reuses the accepted masked inequality. At each prefix
product `B`, equality can fail only on outputs with a repeated prime
of `B` in `(N-p)/B` or on prime outputs dividing `N`. The former is
bounded by the existing repeated-divisibility floor sum. The latter
uses `N.primeFactors.card <= log N / log 2` and the original cutoff
to derive `B * N^eta <= N`. The full exceptional count is at most
`(1/eta + log N/log 2) * N/(B*N^eta)`. Its fibre bound keeps every
ordered prime tuple, with at most `(1/eta)^r` labels per output for a
word of length `r`. The signed transport pays at most
`32 * max(1,1/eta)^6` times the exceptional count. The original masked
inequality and this transport each receive half of the same
`epsilon * Theta_Q` allowance. The result is uniform in `Q` and the
finite nonnegative label weights after the threshold is chosen.

This proves the raw literal count comparison at the fixed seed. The
transfer to all two-step parameter tuples, reconciliation of strict
endpoints where the prose domains differ from the half-open bands,
and the comparison after all squareful quotients are removed are
handled by the comparison below. The termwise analytic estimates on the
admitted family, four physical feedback rounds, H248 supply, F084,
the full F089 baseline and S1 `hLower` remain open. [Verification receipt](f084-literal-twenty-one-receipt.json)

### Frozen twenty-one-term inequality on the actual marked family

`twentyOne_manuscript_comparison_on_labels` proves `sv:twenty-one-weight`
at the general ordered two-step parameters. The main theorem preserves
the common total level `Q`, the marked weights and `Theta_Q`. Its
support hypotheses record the fixed positive prime and cutoff exponents.
For admitted states with prime exponents at least `delta` and residual
exponent `L` at least `ell`, take `eta = min(delta, ell/5)`. The source
bound `s0 <= 5` then gives `N^eta <= (Q/B)^(1/s0)`. The enhanced source
level has `Q <= N` and `L > 0` gives `Q/B > 1`. [Frozen source](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L501)

The formula uses the unmasked count on its left. The right uses the
literal indicators on the actual marked quotients with squarefree and
prefix-coprime filtering. The three negative windows retain their
half-open endpoints and signs. The two ordinary pairs use the complete
open `D5` and the open `D6`, and terms 7 and 8 use the open `D7` and `D8`.
Terms 9 through 21 use the closed ordered boxes in `sv:switch-domains`.
Each tuple is counted once per term, including at an endpoint of adjacent
bands. The two unit surfaces are retained whenever the selected product
satisfies the arithmetic filters. The audit checks all fifteen switched
box descriptors, the signed assembly, the general type, the fixed seed
specialization and the precise literal indicator with its filters.

The proof reuses the finite four-band inequality and the previously
verified transport from the masked to the literal local sum. On a
particular marked divisor `B`, `trimExceptions` adds prime-square
exceptions on quotients up to `N/B` and prime divisors equal to one of
the five physical endpoints. It keeps the previous old-mask and
prefix-intersection exceptions. The bound for this set is
`(1/eta + log N/log 2 + 7) * N/(B*N^eta)` for all sufficiently large `N`.
The proof pays the ordered label multiplicity before summing the marked
weights. This error, the selected-square correction and the three
negative-window corrections are absorbed into `epsilon * Theta_Q` after
one threshold uniform over the parameters, `Q` and the marked family.
[Verification receipt](f084-manuscript-twenty-one-receipt.json)

This closes the frozen combinatorial inequality used at the seed. Its
next analytic inputs are the signed ordinary estimates beginning with
`sv:negative-singleton-base`, the pair estimates in `sv:pair-base`, and
the switched-product estimates on the same admitted marked families.
The four physical feedback rounds, H248 supply for the actual sixth
pair, F084, the full F089 baseline and S1 `hLower` remain open.

### The three negative singleton main terms on the same marked family

`three_negative_singletons_with_signed_remainder` gives a lower bound
for the actual sum of the three cleaned singleton counts in the
twenty-one-term inequality. For a window with upper exponent `c=1/t`,
its coefficient is the manuscript integral
`∫_(1/s0)^(1/t) log(s0*(1-u)-1)/(u*(1-u)) du`. At the seed the verified
specialization uses `s0 = 227/50`, `t = 11/5, 29/10, 61/25`. The sum of
the three coefficients is multiplied by the original `Theta_Q`. A
single large-target threshold works for all admissible windows and
all the weights on the actual labelled family.
[Frozen source](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L746)

For each inserted prime `p`, `native_log_lower` uses the actual native
lower Rosser coefficient at `Q/(B*p)` and the original cutoff
`(Q/B)^(1/s0)`. Its coordinate is exactly `s0*(1-log p/log(Q/B))`.
The imported compact density limit supplies the `log(s-1)` branch
throughout `[2,4]`. The exact change of singular-series and totient
weights gives `1/(p-2)`. The same-level logarithm supplies the factor
`1/(1-u)`. The existing uniform prime quadrature for half-open windows
and the change of variable `v=1/u-1` give the original integral.

The estimates for shared factors and squareful marked quotients pass
from the native masked count to the exact `manuscriptSingle` carrier.
These losses and the ordinary main-term approximation are paid from
`epsilon * Theta_Q`. The signed AP remainder remains in the lower bound,
with the same coefficient and the actual modulus `B*p*k < Q` on every
active term. A one-sided lower estimate for its sum on the admitted
enhanced family is still needed to obtain the full physical lower
bound for the three negative singleton terms. The positive ordinary
and switched estimates, four physical feedback rounds, and actual H248
supply also remain open. [Verification receipt](f084-negative-singleton-receipt.json)

### The same singleton coefficient on short and remaining moduli

`weighted_remainder_eq_grouped` regroups the exact signed error in the
three-window lower bound by the physical modulus $m=(Bp)k$. Its
coefficient at $m$ sums each parent weight times the literal lower
Rosser coefficient at $Q/(Bp)$. The parent label and window index remain
in this sum. Zero Rosser terms contribute zero, and each active modulus
is positive, strictly below $Q$, and coprime to $N$ for a coprime
parent. [Coefficient and regrouping](../../../ImbalancedChen/P2EnhancedSingletonSignedAP.lean)

`activeAtom_full_and_selected` transports the manuscript square tests
to the decreasing factor vector of this exact modulus. The window
condition bounds $p^2$ by $Q/B$, and the child gate bounds the square
of the original sifting cutoff by $Q/(Bp)$. These fit the inserted
prime and its native residual tail. Given the old tests at a covering
level $D\ge Q$, the merged squarefree vector satisfies the full tests
at $D$. It retains the same selected list and the complement satisfies
the square tests at $D/A$, with its product multiplied by exactly
$pk$. Here $A$ is the old selected product. All coefficient arguments
stay at the physical level. This applies to the singleton atoms of
`sv:negative-singleton-base` and the tests `coef:full-squares` and
`coef:selected-squares`. [Square support](../../../ImbalancedChen/P2EnhancedSingletonSignedSupport.lean)

For fixed-rank parent labels identified by their ordered prime slots,
`groupedCoeff_abs_le_marked` derives a uniform bound on the actual
coefficient. Every modulus $m\le N$ has at most $H=\lfloor1/\eta\rfloor$
distinct prime divisors at least $N^\eta$. The old slots and inserted
prime all lie in this set, the window has three choices, and the tail
is determined by $m,B,p$. A weight bound $W$ therefore gives the
coefficient bound $3WH^{r+1}$ at rank $r$. Richert (4.18) uses the same
literal prime count and integral centre as the native remainder. Its
unconditional estimate bounds the short sum in absolute value by
$CN/(\log N)^U$ for arbitrary $U>0$.
`three_negative_singletons_with_long_remainder` pays that error in the
original three-count inequality and retains the complementary signed
sum with its exact coefficients and original $\Theta_Q$.
[Short estimate and lower bound](../../../ImbalancedChen/P2EnhancedSingletonSignedShort.lean)

The remaining signed sum above the classical cutoff still needs
the whole-atom, endpoint-dependent factorization and the restricted
medium distribution estimate. The one-sided full-range bound, physical
F084/H248 supply, F089 baseline and S1 `hLower` remain open. [Verification receipt](f084-singleton-signed-receipt.json)

### Exact small and rough factors of the long singleton remainder

`long_remainder_eq_rough_small` rewrites the complementary sum from
`three_negative_singletons_with_long_remainder` on the original labels.
For a parent $B$ and its inserted prime $p$, the native divisor splits
uniquely as a small factor $e$ and a rough factor $r$. The cutoff $w$
belongs to the rough range. Since all primes in $Bp$ are at least $w$,
the small prime universe below $w$ uses only the target mask $N$. The
rough coefficient still uses the mask $(Bp)N$ and level $Q/(Bp)$. The
small coefficient uses the residual level $Q/(Bpr)$, with the lower
weight at even rough rank and the upper weight at odd rough rank. Both
the strict long-modulus cutoff and the AP error use the complete modulus
$(Bpr)e$. [Exact coefficient identity](../../../ImbalancedChen/P2EnhancedSingletonSignedFactor.lean)

With small factor $1$, every active rough coefficient is the original
native coefficient. This reuses the full and selected square tests on
the actual prime vector of $Bpr$. `active_rough_endpoint_support` then
counts the marked, inserted and residual rough slots together. For an
upper endpoint map of log width $\tau$, the budget $(R+1)\tau$ pays both
the full and selected-complement tests, where $R$ bounds the full rough
rank. The latter test uses the product of the original selected slots'
upper endpoints. [Endpoint support](../../../ImbalancedChen/P2EnhancedSingletonRoughEndpoints.lean)

The original upper modules import the shared support and prefix
declarations under their established names. The direct F084 dependency
path uses the shared module and the original lower coefficient. The
application of the new long-sum
identity to the prior three-count inequality is checked in Lean with
$w=N^\eta$. [Interface checks](F084SingletonRoughSmallAudit.lean)

The fixed finite boxes, their single endpoint assignment, the common
small beta approximation with its error budget, and the restricted
medium estimate remain necessary for the full signed bound. F084/H248,
F089 and S1 `hLower` remain open. [Verification receipt](f084-singleton-rough-small-receipt.json)

### Fixed selected-subset groups and the marked coefficient on one cell

`singletonCellGroups` computes the three groups from one ordered
endpoint word and its selected subsequence. The permutation theorem
retains every slot occurrence, including equal endpoint labels. If
$D/(Ab_0)\ge1$, the selected slots remain in group two and the rest
use capacities $A,D/(Ab_0)$. Otherwise the algorithm uses the full word
with capacities $A,D/A$ and puts the unit in group three. From the
full and selected square tests and the original selected-product
interval, `singletonCellGroups_monomials` proves all three bounds of
`coef:three-monomials` on these very groups. In the second monomial,
the factor $N^{7/32}$ is retained using $N\le x^\alpha$.
[Fixed assignment and monomials](../../../ImbalancedChen/P2EnhancedSingletonCellGroups.lean)

`marked_singleton_cell_native_tensor` applies to the Cartesian fine
cell with fixed marked and residual words. The marked coordinate tuples
keep their multiplicities. The residual word alone supplies the
denominator $M_{\rm res}$ from its distinct label counts. Each group
uses its own literal label-factorial product $M_j$, so the signed
external scalar is $cM_1M_2M_3/M_{\rm res}$. The three normalized prime
coefficients have absolute value at most one on all integers.
Squarefreeness still applies to the complete product.
[Exact normalized convolution](../../../ImbalancedChen/P2EnhancedSingletonCellTensor.lean)

The residual rank in a fixed word determines the original native
small-weight parity, and the small test still uses the moving level
$Q/m$ for complete rough modulus $m$. It evaluates the prime AP error
on $me$ above the same classical cutoff. The finite covering of the
actual long sum by these cells, payment for uncovered gate strips,
independent small beta approximation, and the restricted medium
estimate remain open. [Verification receipt](f084-singleton-fixed-cell-receipt.json)

### Exact affine gates and the signed mesh split

For $Q=N^\ell$, the parent mass $S$ is the sum of the old prime log
coordinates. The inserted log coordinate $u$ belongs to
$[(\ell-S)/s_0,(\ell-S)/t)$. A rough coordinate belongs to
$[\rho,(\ell-S)/s_0)$. The original native lower coefficient tests
$S+u+\sum_j v_j<\ell$ and
$S+u+\sum_{j<i}v_j+3v_i<\ell$ at odd zero-based residual indices.
`arithmetic_iff_region` proves this dictionary with the original
descending order, prime masks, and enumeration cap. On the fine
prime alphabet, the cap and complete squarefree restriction determine
the remaining arithmetic tests on a certified whole cell. There
the rough coefficient has its literal sign $(-1)^r$ for residual
rank $r$. [Arithmetic gates and sign](../../../ImbalancedChen/P2EnhancedSingletonAffineGate.lean)

The unique half-open mesh cell of each actual nonzero term is computed
on $[0,1)$, using the original strict modulus bound with $\ell\le1$.
`mesh_iff_prime_labels` identifies this mesh with the alphabet used by
the fixed-cell convolution. When a cell fails a whole-cell test, an
actual nonconstant row $L$ has a strip of width $\|L\|\tau$ around its
own gate, with $\tau$ the mesh width. The strip argument preserves both
closed lower endpoints and strict upper endpoints.
`signed_rows_inner_plus_crossing` gives the exact inner-cell plus
crossing-row split of finite original admissible rows at fixed ranks.
Both sums use the same physical modulus, parent weight, and native
moving small-prime kernel. [Signed mesh split](../../../ImbalancedChen/P2EnhancedSingletonGateMesh.lean)

The compiler audit checks the sign identity on a complete fine cell
using the same prime alphabet as the tensor. An analytic bound on the
crossing sum, assembly over the original parent policies and residual
ranks, the independent small beta approximation, and the restricted
medium estimate remain open. [Verification receipt](f084-singleton-gate-mesh-receipt.json)

### The signed uncut centre on the original crossing rows

For a fixed window and rough rank, write `m = (B*p)*d` for the rough
part of the physical modulus `m*e`, with the original marks, inserted
prime, and decreasing rough word. For every positive reserve the same
crossing rows as in the signed mesh split have arbitrarily small
`∑ 1/φ(m)`. The mesh can be fixed before the target threshold. This
uses the original gate norms, the target-deleted prime box, and a
one-to-one recording of the labelled rows by their prime slots. The
marked primes and the inserted window lie on or above the common
cutoff `w = N^ρ`. [Actual crossing totient mass](../../../ImbalancedChen/P2EnhancedSingletonGateMass.lean)

The original insertion gate and native cubes give `Q/m ≥ w^2` at
even rough ranks and `Q/m ≥ w` at odd ranks. The last cube controls
positive even rank. The penultimate cube and decreasing order control
odd ranks at least three. The insertion window controls ranks zero and
one. The existing compact lower and endpoint-inclusive upper Rosser
bounds therefore estimate the full signed small density at the actual
moving level `Q/m`. For parent weights of absolute value at most one,
`exists_singleton_crossing_uncut_centre_le` bounds the absolute
crossing centre by any prescribed positive multiple of
`li(N) * singularSeries N / log N`. It keeps the original rough
coefficient and uses the parity of the actual `d.primeFactors.card`.
[Exact level and signed centre](../../../ImbalancedChen/P2EnhancedSingletonGateCentre.lean)

For the literal cutoff `X < m*e`, the native error is exactly the
signed long AP count plus the signed centre on `m*e ≤ X`, minus the
full small-prime centre. Only the last term receives the new estimate.
The remaining signed terms, aggregate parent-family and rank
assembly, and the restricted medium estimate are still needed for
the full crossing payment. The complete F084 formula, F089 baseline
and S1 `hLower` remain open.
[Verification receipt](f084-singleton-gate-centre-receipt.json)

### The classical cutoff on the same native rough rows

The fibre bound now controls the sum of absolute original atom weights
at each complete modulus. Applying the existing Richert estimate to
those fibres gives a short-modulus (O_U(N/\log^U N)) bound even
after selecting an arbitrary subset of the native rough rows. The
cutoff and threshold precede that selection. The original short
grouped estimate and the three-singleton lower bound retain their
statements. [Classical short range](../../../ImbalancedChen/P2EnhancedSingletonSignedShort.lean)

For a retained row with marks `B`, window label, inserted prime `p`
and rough divisor `d`, each small factor `e` returns to the original
atom with tail `d*e`. The small/rough separation makes this map
injective, while the pointwise native Rosser identity preserves its
signed coefficient. The short condition stays on the complete
modulus `((B*p)*d)*e`. [Pointwise factor](../../../ImbalancedChen/P2EnhancedSingletonSignedFactor.lean)

`short_native_rough_rows_log_saving` compares the actual long error
on the retained rows to the full signed prime AP count minus its
uncut centre. Their difference is bounded by the classical short
error. On the crossing rows this can be used with the previous
uncut-centre estimate. The short centre needs no separate estimate
in this representation since it is combined with its corresponding
short count. The remaining arithmetic estimate is a lower bound
for the full signed prime AP count on the same crossing rows, or
a shared distribution estimate supplying that consequence. This
does not complete the restricted medium estimate, F084, the F089
baseline or S1 `hLower`. [Cutoff comparison](../../../ImbalancedChen/P2EnhancedSingletonCrossingShort.lean)
[Verification receipt](f084-singleton-crossing-short-receipt.json)

### The full crossing count on its actual Rosser boundary terms

The same count from the short-cutoff comparison now has a positive
count expansion. For each complete rough modulus `m`, prime `q`
in the small mask, and accepted boundary tail `s` above `q`, the new
progression modulus is exactly `m*(q*∏s)`. Its sifting mask keeps
just the original target-deleted primes strictly below `q`. The
upper small sign adds the positive boundary counts to the sifted
base, and the lower small sign subtracts them.
[Signed count expansion](../../../ImbalancedChen/P2EnhancedSingletonBoundaryCount.lean)

The same boundary indices occur in the exact uncut centre, weighted
by the smaller-cutoff Euler product divided by `φ(q*∏s)`. Under the
original parity-dependent native margin, each boundary modulus lies
strictly below `Q`. It is coprime to the fixed residue whenever the
rough modulus is, and all primes in its retained mask are coprime to
the boundary modulus. The quotient bijection leaves the literal
condition that `N-m*k` is prime and `k` avoids precisely that mask.
The parity split, moving level and strict cutoff have their original
values throughout. [Verification receipt](f084-singleton-boundary-count-receipt.json)

The remaining crossing estimate is a uniform upper bound for these
positive counts at their smaller-cutoff Euler scale. The terminal
signed inequality needs this estimate for the upper boundary counts
and the lower boundary loss. Ordinary one-condition prime AP
bounds do not supply the simultaneous sifting of the quotient.
The restricted medium estimate, F084, F089 and S1 `hLower` remain open.

### Finite Selberg bound on the same two quotient conditions

On the literal quotient interval, each sieve prime has one forbidden
class from the receiver `N-M*k`. A prime in the inherited quotient mask
also has the forbidden class `k=0`. The two classes are distinct because
the mask excludes primes dividing `N`. For each squarefree sieve
divisor the Chinese remainder theorem gives the exact product of the
local class counts. The integer interval remainder is at most that
same product. [CRT and finite remainder](../../../ImbalancedChen/P2EnhancedSingletonTwoFormCRT.lean)

The actual finite Selberg sieve uses these local classes on the same
quotient interval. With `z` the strict prime cap, `L` the inclusive
coefficient level and `G(L)` the genuine truncated normalizer, the
original positive sifted count is at most
`(⌊N/M⌋+1)/G(L) + L^8 + z`. The term `z` covers small prime
receivers. The finite error uses the proved unit bound on the base
Selberg weights. The joint Euler product splits exactly into the
progression Euler product and the factors `1-1/(p-1)` for the primes
in the original mask that are below `z`.
[Finite inequality and Euler identity](../../../ImbalancedChen/P2EnhancedSingletonTwoFormSelberg.lean)

The finite log-moment identity proves that `G(L)` retains at least
half the full inverse Euler product whenever
`2 * ∑ p, ν(p) * log p ≤ log L`. The original two-condition count
therefore has an explicit upper bound with both Euler factors and
the same `L^8 + z` error. The next analytic step is to select
power-scale cutoffs satisfying the displayed moment, compare both
Euler factors to the full smaller-cutoff scale, and absorb the finite
error uniformly over the original boundary moduli.
[Truncated normalizer and Euler upper bound](../../../ImbalancedChen/P2EnhancedSingletonTwoFormNormalizer.lean)

The restricted medium estimate and the complete F084, F089 and S1
terminal remain open.
[Verification receipt](f084-singleton-two-form-selberg-receipt.json)

### Uniform Euler bound and the full signed crossing count

For each fixed `θ < 1`, choose `δ = (1-θ)/128`,
`z = ⌈N^δ⌉`, and `L = z^8`. The prime log moment follows from the
prime factors of `z!` and the two-root bound. The progression Euler
product is bounded by the full prime Euler product times `M/φ(M)`.
Monotonicity and the existing power-ratio limit control the second
Euler factor uniformly for every inherited cutoff `y ≤ N`. The finite
error `L^8+z` is absorbed at the same scale for every `M ≤ N^θ`.
The resulting upper bound is a constant times
`N * V_N(y) / (φ(M) * log N)`, with a common threshold for `M`, `y`
and the covering cap.
[Uniform two-condition estimate](../../../ImbalancedChen/P2EnhancedSingletonTwoFormScale.lean)

The original Rosser expansion applies this estimate to the sifted base
and each positive boundary count at its exact modulus `m*(q*∏s)`.
The matching Euler density identity bounds the combined positive
boundary weights by `V_N(w)+|D|`, where `D` is the original uncut
signed density. The complete signed count of each rough row is thus
bounded in absolute value by a constant times
`N * 𝔖(N) / (φ(m) * log² N)`. Summing with the actual crossing-row
totient mass gives `eps * li(N) * 𝔖(N) / log N` for arbitrary `eps > 0`.
The proof uses the original parent weights, moving level, physical
moduli and small-sign parity. [Crossing count](../../../ImbalancedChen/P2EnhancedSingletonCrossingCount.lean)

The full signed crossing count is available for combination with the
uncut centre and the masked short discrepancy. The transport to the
original parent, window and rank sums and the restricted medium
estimate remain open, as do F084/H248, the F089 baseline and S1 `hLower`.
[Verification receipt](f084-singleton-crossing-count-receipt.json)

### Long-modulus crossing error on the original grouped singleton sum

`long_remainder_eq_sum_roughAtoms` regroups the literal long physical
modulus sum into the original marked parents, three windows, inserted
primes and nonzero rough divisors. The small sum still tests `X < m*e`
on the complete modulus and uses the original sign and level `Q/m`.
Only rough terms with zero coefficient are omitted.
[Exact regrouping](../../../ImbalancedChen/P2EnhancedSingletonCrossingLong.lean#L242)

In each window and residual rank, the decreasing prime-factor word of
the actual squarefree rough divisor supplies the mesh coordinates. The
signed count, uncut centre and masked short discrepancy are evaluated
on the same crossing atoms. The short discrepancy is `O(N/log³ N)`
and each of the three bounds receives one third of the chosen error.
[Fixed window and rank](../../../ImbalancedChen/P2EnhancedSingletonCrossingLong.lean#L79)

For `w=N^ρ`, every active row has at most `⌊1/ρ⌋` rough primes. A
single Pan cutoff and common thresholds therefore cover all three
windows and every occurring rank. The full long grouped sum equals the
whole-cell sum plus the crossing sum, with the latter bounded in
absolute value by `eps * li(N) * 𝔖(N) / log N`. The mesh threshold
precedes the target and the actual marked family.
[All-window, all-rank theorem](../../../ImbalancedChen/P2EnhancedSingletonCrossingLong.lean#L270)

The direct open part is the whole-cell contribution on the same
physical coefficient. It still needs the actual parent cell weights,
independent small Rosser approximation, and the restricted medium
estimate. The final lower-count application must pay the full short
part at the same cutoff. F084/H248, the F089 baseline and S1 `hLower`
remain open. [Verification receipt](f084-singleton-crossing-long-receipt.json)

### Original three-count lower bound with only the whole-cell error

The full grouped short error and the masked short correction on native
crossing rows are bounded by the same sum of absolute original marked
atoms, at one Pan cutoff `X`. The partition uses `m ≤ X` for the full
short contribution and `X < m` for the long part of the same physical
modulus sum. The existing separate short and crossing interfaces are
projections of this shared estimate.
[Shared short estimate](../../../ImbalancedChen/P2EnhancedSingletonCrossingShort.lean#L65)

`three_negative_singletons_with_whole_cell_remainder` applies the
existing original three-count lower bound and replaces its complete
signed error by the exact whole-cell sum, with a total allowance
`epsError * li(N) * 𝔖(N) / log N`. The full short contribution and long
crossing contribution each receive half of that allowance. The original
three integrals, normalization, count, and nonnegative parent weights
are preserved. Their integral loss `epsMain` is chosen independently.
[Original count consumer](../../../ImbalancedChen/P2EnhancedSingletonWholeCellLower.lean#L24)

The remaining local estimate is a lower bound on that signed whole-cell
sum. It must use the original parent weights and physical coefficient,
including the small Rosser approximation and restricted medium input.
The complete F084/H248, the F089 baseline and S1 `hLower` remain open.
[Verification receipt](f084-singleton-whole-cell-lower-receipt.json)

### Original whole cells on the marked prime carriers

For each original window, rough rank and whole cell,
`singleton_whole_cell_eq_marked_prime_boxes` rewrites the exact long
cell term as a sum over the original marked labels in that cell, the
inserted prime interval and the decreasing residual word. Each parent
retains its own weight, even when two labels have the same product.
The squarefree restriction acts on the complete rough product. The
small kernel retains its sign, moving level `Q/m` and strict cutoff
on the complete modulus `m*e`.
[Exact weighted identity](../../../ImbalancedChen/P2EnhancedSingletonWholeCellCarrier.lean#L127)

The residual product has a unique decreasing prime-factor word. The
whole-cell test also forces the residual labels to be strictly
decreasing. If the old slots give a complete fine parent box and their
original weight is constant on that box, the exact cell term equals
the existing three-group tensor with scalar
`c * (-1)^r * M₁ * M₂ * M₃ / Mres`. The squarefree and small-kernel tests
stay on the complete product. The old-slot image condition follows for
the Cartesian marked family whenever each fine old interval is
contained in its original marked prime window.
[Tensor connection](../../../ImbalancedChen/P2EnhancedSingletonWholeCellCarrier.lean#L310)
[Parent interval inclusion](../../../ImbalancedChen/P2EnhancedSingletonWholeCellCarrier.lean#L395)

The tensor connection is usable after certifying the actual parent
policy boxes and their weights. The common small beta approximation
and restricted medium estimate remain open on this same coefficient.
F084/H248, the F089 baseline and S1 `hLower` remain open.
[Verification receipt](f084-singleton-whole-cell-carrier-receipt.json)

### The original marked convolution with restricted old slots

The original `convolutionCoeff W d` on squarefree parent products is
exactly the sum over its ordered marked tuples with unit weight per
occurrence. This uses the existing product-fibre identity, so equal
parent products keep their original multiplicities. In a whole cell,
an old slot uses the intersection of its fine prime interval with its
original window `W`. Inserted and residual slots keep their full fine
intervals. This gives the whole-cell sum on a single product box of
those restricted slots. The complete squarefree test absorbs the
squarefree-parent filter in that representation.
[Original parent fibre identity and whole-cell box](../../../ImbalancedChen/P2EnhancedSingletonMarkedWindowTensor.lean)

The original three-group allocation then gives the exact signed tensor
on this product box. The original fine-label factorials divide the
restricted group counts. Each restricted count is bounded by the
corresponding unrestricted count and hence the normalized coefficient
has absolute value at most one. A nonzero coefficient has positive
modulus, is coprime to the actual target and obeys the product of the
literal fine endpoint ceilings. The residual factorial equals one
because a whole cell forces all residual labels to be strictly ordered.
The native moving-level small kernel and the strict complete-modulus
cutoff are the same in the whole cell and in the tensor.
[Exact tensor](../../../ImbalancedChen/P2EnhancedSingletonMarkedWindowTensor.lean#L348)

This specializes to the original Cartesian marked convolution with its
squarefree parent products. The physical window and cap hypotheses
remain explicit. The common small Rosser beta approximation and the
restricted medium estimate are still needed on this coefficient.
F084/H248, the F089 baseline and S1 `hLower` remain open.
[Verification receipt](f084-singleton-marked-window-tensor-receipt.json)

### Common small Rosser weights on the original child count

The even-retaining policy at the native child level `R` has exactly the
original lower rough coefficient, with the same zeros and strict
admission tests. Its full unpresieved density is the original lower
Rosser density. These identities allow the proved even first-exit
projection and uniform lower attachment reserve to be applied to the
actual child sieve.
[Native policy and density](../../../ImbalancedChen/P2EnhancedSingletonCommonBeta.lean#L33)

Choose one precision `epsilon` before the target and the marked masks.
The common small cutoff is `w=N^(epsilon²)` and the common small level
is `B=N^epsilon`. Every later child in the prescribed cutoff exponent
interval uses that pair. At a native active rough divisor `d`, the
physical coefficient on `e*d` uses the original rough weight and
selects the common minus or plus weight according to the original
parity of `d`. The coefficients have absolute value at most one, and
each nonzero child modulus is strictly below `R*B`.
[Fixed small factor and support](../../../ImbalancedChen/P2EnhancedSingletonCommonBeta.lean#L61)

The same attached coefficient is a pointwise minorant. After multiplying
its density by `li(N)/φ(d)` and adding its own signed AP remainder, it
bounds the original child sieve count from below. Here `d` denotes the
inserted full prefix, the local mask is `d*N`, and the explicit density
allowance before this normalization is
`reserve * 𝔖(d*N) / log N`. The existing native child theorem still
uses its original coefficient and conclusion.
[Actual child count](../../../ImbalancedChen/P2EnhancedSingletonCommonBeta.lean#L155)

The next application is to sum this lower bound over the three original
windows and attach the same independent small factor to the whole-cell
groups within the strict support reserves. The signed medium estimate
for that physical coefficient, F084/H248, the F089 baseline and S1
`hLower` remain open.
[Verification receipt](f084-singleton-common-beta-receipt.json)
