# F086 v1 — n48 exact reference integral and witness-independent aggregate verifier

Baseline ee46424534b6e142a6f62f4eeefcae16b6df0db3. DESIGN ONLY: no Lean edits, builds, or acceptance promotion. Preserve frozen F086, 1,190,700 original cells, all sixteen ordinary alternatives, original enhanced H248 and original switched K. The historical row witness is still RELEASE_LOCATED/BYTES_UNVERIFIED. This is an alternative way to certify the SAME numerical inequality without trusting or reconstructing its exact per-row floors. It does not remove the original actual count licence or the original paired-mask terminal. The fallback and shared spectrum remain mathematically open; do not apply no-medium long estimates to arbitrary unlicensed medium charts.

## 1. Pinned numerical input and exact target

Paper b09e5791235ea2249ebc100db9d728251b276efa:
- verification/data/sharp-248-four-min-48.json 4df82c2505be54b6d198c0608eecb678a186eb14.
- proof-library/source/sharp-248-four-min48-independent-review-20261008.tex 222f3f6beb76446a880496db43cb1258fa3ace53.
- verification/data/independent-sharp-248-four-min48-replay-20261008.json ec504df4ee1557ecc89df5ee68308aa70ecb800c.
- proof-library/source/four-prefix-safe-minimum.tex gives original geometry/selected eligibility (W cap and gate: do not silently weaken).
- verification/full-numerical-source-manifest.json 1dd86c8a72faea1ef390f6df873dacb53401c99a lists original generator and independent engine; scripts are not present as separate paths in frozen git tree.

a=417/5000, h=19/125, d=59/250, K=67619/10000, C=70893/125000. The original lower saving S48=5008990161747276788863/2^76, original endpoint B48=408427750921032759710349/2^79. By exact addition, the reference upper used by the original certificate is C0=B48+S48=448499672215010974021253/2^79. Use these exact integers, not the floating point diagnostics. The independent recorded lower saving is 344215937776596284257597246363985/2^112, exceeding S48 by 754885551419853973533972817/2^112 (approximately 1.4538566880647673e-7). This is a historical independent numerical report, NOT a proof receipt, not a guarantee that a new verifier attains that margin. Original witness SHA and archive verification remain necessary IF asserting original witness identity; they are not logically necessary for a separately certified inequality on the identical cells and endpoints.

## 2. Exact positive ordered-simplex moment: no quadrature of a tied row

For positive l<u, put A=log(u/l). Let a block contain m=r+s+1 equal-bin coordinates, and z be the coordinate with r above it and s below it. Under t_i=log(p_i/l), the ordered product logarithmic measure becomes ordinary Lebesgue measure. The block mass is A^m/m!. Its inverse-z moment is
  J(l,A,r,s)=1/(l r! s!) * integral_0^A exp(-t) (A-t)^r t^s dt.
For each n>=0, the elementary beta polynomial integral
  integral_0^A (A-t)^r t^(s+n) dt
  = r! (s+n)! A^(r+s+n+1)/(r+s+n+1)!
follows by induction in r using integration by parts, with base r=0 given by the primitive of t^(s+n). Thus define
  T_n(l,A,r,s) = ((s+n)!/(s! n! (m+n)!)) A^(m+n)/l.
The exact alternating expansion J=sum_n (-1)^n T_n follows by integrating exp(-t) series uniformly on compact [0,A], but no infinite-sum interchange is actually needed: for every even n0, the Taylor polynomial of degree n0-1 is a lower bound for exp(-t) for t>=0, and degree n0 is upper. This follows from the signed Taylor integral remainder, or directly via induction of derivatives using initial value at zero. Multiply by nonnegative (A-t)^r t^s, integrate, and substitute beta formula. Hence
  sum_(j=0..47) (-1)^j T_j <= J <= sum_(j=0..48) (-1)^j T_j.
This works for both the n48 row and the full reference domain. All T_j are monotone in A>=0, so for rational A-<=A<=A+, lower partial sum uses A- in positive terms and A+ in negative terms; upper sum uses A+ in positive and A- in negative. Round only OUTWARD to Q112 or using exact rational. This is an explicit finite proof, not a floating-point special-function evaluation. The formula also covers singleton z (r=s=0). Non-z blocks have mass A^m/m!, exact with outward A enclosure.

Log supplier: ImbalancedChen/Certificates/RationalLogCertificate.lean blob 354507bee23c4f7a8f3e463b6d3fda0f52db77c6, logSeriesLower, logSeriesUpper, RationalLogCertificate.check_sound uses existing Mathlib odd-series remainder 2*y^(2n+1)/(1-y²) without the extra divisor. Use this weaker bound in the rational check. Atanh y=(q-1)/(q+1), q>=1. This is source inspection, not object receipt. Reuse matching accepted provider if found.

## 3. Independently executed exact rational reference enclosure

Set Q112=5192296858534827628530496329220096. For the full unmasked union the reference integral is exactly
  R = K*C*(J(a,log(h/a),2,1) + log(d/h)*J(a,log(h/a),1,1)).
The full low domain has z third of four descending coordinates (r=2,s=1), high domain has independent high x and z second of three low coordinates (r=1,s=1). This avoids summing the reference integrals of all 1,190,700 rows. The following rational interval calculation was independently performed in Python Fraction; all endpoints below are integers divided by Q112. No floating point is used in the checks.

| Quantity | Lower numerator | Upper numerator |
|---|---:|---:|
| log(h/a) | 3116583826067195799447487891444947 | 3116583826067195799447487891444948 |
| log(d/h) | 2284357670752717483361904078927484 | 2284357670752717483361904078927485 |
| J(a,A,2,1) | 266734778045371135388904683775243 | 266734778045371135388904683775244 |
| J(a,A,1,1) | 1677134897232703880754966022745765 | 1677134897232703880754966022745769 |
| R | 3852582848860384027371093147746106 | 3852582848860384027371093147746119 |

The weaker logSeriesUpper with 48 terms produces the same displayed rounded endpoints. Reference upper R+ satisfies exactly
  C0-R+ = 33681340137657/Q112 > 0.
Thus the original reference upper is valid conditional on the elementary semantic lemmas below; the actual Q112 calculation passed. It is independent of H248, omega interval lookup and row witness. The remaining use of C as a uniform omega bound still requires the actual semantic supplier; R itself is merely the reference integral of KC/z.

| ID | Direct inputs | Single output and derivation |
|---|---|---|
| D14.R01 | original constants and n48 JSON exact fractions | C0=B48+S48 by integer arithmetic |
| D14.R02 | positive l<u, substitution t=log(p/l) | ordered logarithmic measure becomes ordered Lebesgue simplex |
| D14.R03 | simplex volume in dimension m, symmetry and diagonal null | mass A^m/m! |
| D14.R04 | R02, fixed z coordinate, Fubini and R03 | inverse-z moment J(l,A,r,s) above |
| D14.R05 | A>=0, integer v>=0 | integral_0^A t^v dt=A^(v+1)/(v+1) |
| D14.R06 | R05, r>0, integration by parts | I(r,v)=r/(v+1) I(r-1,v+1), boundary zero |
| D14.R07 | R05-06, induction on r | beta polynomial integral exact factorial formula |
| D14.R08 | t>=0, even n0>0, Taylor signed integral remainder for exp(-t) | degree n0-1 <=exp(-t)<=degree n0 (prove via derivative induction if Taylor interface unsuitable) |
| D14.R09 | R04,R07,R08, positive polynomial weight | alternating finite sums lower/upper J, coefficient T_n exactly as above |
| D14.R10 | rational log interval A-,A+, 0<=A- | monotonic T_j; sign-directed endpoint substitution gives rational bounds on both finite sums |
| D14.R11 | rational q>=1, 48 terms, RationalLogCertificate.check_sound | actual real log interval, weaker tail as in existing Lean module |
| D14.R12 | R11, q=h/a | exact first interval in table, verify two rational inequalities |
| D14.R13 | R11, q=d/h | exact second interval in table, verify two rational inequalities |
| D14.R14 | R09-10,R12,r=2,s=1, l=a | exact third interval in table |
| D14.R15 | R09-10,R12,r=1,s=1, l=a | exact fourth interval in table |
| D14.R16 | actual full low domain, R04,r=2,s=1 | low reference integral = K*C*J(a,A,2,1) |
| D14.R17 | actual high x independent of ordered low triple, R04 | high reference integral = K*C*log(d/h)*J(a,A,1,1) |
| D14.R18 | R14-17, nonnegative intervals and constants | exact fifth interval by directed products/addition |
| D14.R19 | R01,R18 | R+<=C0 by exact integer comparison (strict margin above) |
| D14.R20 | R19 and valid original full row partition | sum of exact row references <=C0 by finite integral additivity; no per-row reference upper summation needed |

R12-15/R18/R19 rational screen already run; not accepted Lean proof. To reproduce using exact fractions: y=(q-1)/(q+1); lower=2*sum(y^(2j+1)/(2j+1),j=0..47); upper=lower+2*y^97/(1-y²); apply floor(Q112*lower)/Q112 and ceil(Q112*upper)/Q112. For J use T_j with the signed choices in R10 and round once outward. R18 multiplies these rounded intervals by exact K*C, then rounds outward. No need to download historical witness to prove R19.

## 4. Witness-independent aggregate replay, same 1,190,700 rows

Instead of reproducing exact historical saved floor q_B for every row, independently select one admissible bound on every identical canonical weak-index row, compute a lower saving q'_B/Q112 and prove its sum >=S48. No original endpoint or cell geometry changes. The original independent replay's documented margin makes this worth testing, but it has NOT been executed this round. Preserve original row method semantics if reading the original witness; otherwise choose by explicit deterministic maximum of independently verified lower savings. This is selection among proved bounds, not a larger analytic class.

Row verifier:
- Enumerate weakly increasing low tuples via j_r=i_r+r (equiv strict tuples), and high index times weak low triples. Exactly 249900 and 940800 rows. Actual decreasing coordinate order must be restored. Verify every row once.
- Low mesh endpoints a+i(h-a)/48; high endpoints h+i(d-h)/48. For each row compute mass and inverse-z moment with R03/R09/R10, products across disjoint equal-bin blocks. Half-open cells cover exact arithmetic domain; integration uses closures up to null boundaries only.
- For each of fifteen selected alternatives, cap=min of two affine pieces; to prove each strict gate on closed box prove BOTH affine pieces exceed every affine gate at all 16 corners. Do not test a nonaffine inequality merely at vertices. For W use actual source W wholeBoxEligibleTest including (1+x)/2 and x<25/128 where required (stronger than v(x) and identical on appropriate branch); if using original v(x) gate instead, split at its affine kink or explicitly establish branch ownership, then prove all inequalities. Do not silently treat vertex positivity of B-v(x) as sufficient because that difference is convex. If no ordinary option certified, switched remains. Same H248 and ordinary enhanced kernel semantics mandatory; numeric row gate does not prove actual count.
- Residual L(t)=cap-S is positive and concave for ordinary min-affine caps, hence min at vertices, max bounded by min of maxima of affine pieces. For W affine use vertices. Bound L/w by interval arithmetic using w>0; retain closed lookup H248(max(2,L/w)), including every overlapping cell/knot. Need H248 pointwise soundness separately. Tight ratio extrema for min-affine can use min of upper affine ratios; never assume its maximum occurs at a corner.
- For strict rectangles, 1/L=max of positive affine reciprocal functions, hence separately convex (indeed convex). Use successive chords, weights nonnegative. For one interval [l,u], mass A=log(u/l), integrated upper barycentric weight B_hi=1-l*A/(u-l), B_lo=u*A/(u-l)-1; both nonnegative by integral of (t-l)/(u-l) or (u-t)/(u-l) against dt/t. For 16 vertices, weighted sum of 4(1-H_min)/L(vertex) times product barycentric masses gives integrated upper. No assumption of symmetric nonconstant kernel. For tied rows use constant reciprocal upper times exact ordered mass.
- Switched: u=(1-S)/z positive, monotone decreasing in each coordinate on full box (derivative in z equals -(1-x-y-w)/z²<0). Exact endpoint interval via corners and u>=77/38>2, u<=1/a. Use original rigorous omega range enclosure at mesh 8192 or refined fixed mesh; bind actual P5ZU1011AutomaticBuchstabNodes/Intervals/Cells, Part5OriginalOmegaGridCore, or exact accepted supplier. Need confirm precise recurrence, domain and error bounds, not just existence of arrays. Multiply omega upper by exact inverse-z moment upper and K. Original C remains separately proved uniform bound.
- Reference lower R_B^- from KC times lower inverse-z moment. Each candidate upper T_B^+ yields certified saving max(0,R_B^- - T_B^+) because true minimum <= reference and <=T_B^+. Take largest among valid options and floor(Q112*gain). If using no candidate, zero saving remains valid given global omega cap. Accumulate exact integer sum. Check >= Q112*S48=5008990161747276788863*2^36. Can use independent fixed chunks of 256/512 rows, and combine exact integer sums with coverage; no per-row Lean theorem writing or native_decide. Python produces certificate data only, Lean verifies a generic row soundness theorem and exact finite checked sums, with ordinary kernel-checkable rational arithmetic and proof of total.
- Stop if aggregate falls short. Increasing log precision alone will not repair a coarse omega enclosure or overly conservative H lookup; check source and exact method. A more precise enclosure of SAME integrals is permitted; changing K, H248, grid, endpoint or arithmetic target is not. Do not assert historical margin is reproduced.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| D14.A01 | fixed a,h,d,n=48, weak tuple bijection | exact canonical row enumeration and counts |
| D14.A02 | A01, original domains, null faces | exact disjoint measure partition; endpoint distinctions for arithmetic kept elsewhere |
| D14.A03 | R03,R09-11, per-bin endpoints and tie block positions | directed row mass and inverse-z moment, exact rational data |
| D14.A04 | source selected cap and strict gate list, sixteen vertices | all strict selected gates on full closed box by testing both affine pieces and convex combinations |
| D14.A05 | source W gate, fixed branch or stronger affine test | whole-box W licence; no vertex test on arbitrary convex difference |
| D14.A06 | A04/A05, cap-S | positive residual lower and safe upper by concavity/min-affine interval bound |
| D14.A07 | A06,w>0, actual H248 closed lookup semantics | uniform H lower over row, same adopted table; physical count not inferred |
| D14.A08 | A06, positive affine reciprocals, max preserves convexity | separate convexity for 1/L on strict rectangle |
| D14.A09 | l<u, log interval R11 | exact integrals of two barycentric weights B_hi,B_lo above, nonnegative |
| D14.A10 | A08-A09, repeated one-dimensional chord inequalities and Fubini | strict rectangle directed ordinary cost upper using 16 vertex masses and uniform H lower |
| D14.A11 | A06-A07,A03, tied row | ordinary cost <=4(1-H_min)/L_min times ordered mass upper; require 0<=H_min<=1 |
| D14.A12 | original domain, positive numerator and z | exact switched argument interval by coordinate monotonicity and rational endpoint evaluation |
| D14.A13 | A12, genuine original omega enclosure and uniform C upper | switched cost <=K*omegaUpper*rowMomentUpper, actual semantic supplier open |
| D14.A14 | A03, KC>=0, original minimum <= reference and every admitted upper cost | directed saving lower max(0,R_B^- - T_B^+) by subtraction |
| D14.A15 | A14, all admitted branch bounds | choose best certified lower saving, floor Q112 times value; one saving per row, never add candidates |
| D14.A16 | A01,A15, finite check and exact chunk coverage | sum q'_B/Q112 lower bounds total saving; no witness identity required |
| D14.A17 | A16, integer target above | aggregate >=S48; NOT RUN, hard stop until actual proof data generated and checked |
| D14.A18 | R20,A02,A16-A17 | integral of same enhanced minimum <=C0-S48=B48 |
| D14.A19 | A18, actual fixed-grid compiler/near-cap approximation, same original policy | transport to actual F086 density/count receiver as earlier D16, not automatic |
| D14.A20 | original actual H248 licence, shared A/B signed PP/positive product and actual mask semantics, A19 | full original F086 numerical and count endpoint only after all suppliers closed |

Reuse-first scan of branch: RationalLogCertificate, P5ZU1011OriginalSixteenRationalIntegralCertificates/TightRationalIntegralCertificates, P5ZU1011AutomaticBuchstabNodes/Intervals/Cells, Part5OriginalOmegaGridCore, P5ZU1011OriginalSixteenBoxCertificates. Names located, exact statements/receipts still to match before construction. Do not duplicate accepted declarations. In particular R02-R10 may already have measure/series lemmas in Mathlib or existing modules; inspect actual exact types. The alternative aggregate verifier does NOT verify original witness stream hash and does NOT assert original historical row floors passed. It proves the same inequality if completed; record separate provenance.

## 5. Status and remaining gate

This round supplies a concrete exact rational reference bound, and an explicit common tied-moment verification primitive. It removes the missing archive as a logically necessary input for the numerical inequality if the alternate aggregate replay passes, but the original archive remains unverified. No new Lean module, no compiled theorem, no new axioms. Actual row replay A17, H248 actual feedback, full same-rho positive product fallback and shared M spectral proof, actual joint count and full mask connection remain open. Previous integrated v2 label DESIGN_COMPLETE is not a licence to implement while these mathematical suppliers are still unspecified/unproved; original user gate requires actual derivation-level design. F086 DESIGN_OPEN, construction LOCKED.
