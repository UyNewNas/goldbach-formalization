# F086 V47 — original n48 directed row ledger and tied-cell consumption

Baseline V46 108a43a466dbfc26c3c8fcfde3ffa4ebd7f175fe. DESIGN ONLY. E=false, ALL16, H248, n48, K0=67619/10000 and locked B48=408427750921032759710349/2^79 unchanged. No Lean implementation/build, no new axiom, no priority subdivision, no paired deletion or slope saving imported into F086. Source: frozen numerical-appendix.tex lines 425–444, 692–730, paper b09e5791235ea2249ebc100db9d728251b276efa; formula lock short docs/FORMULA_LOCK_1106.md F084–F086; historical audit/20261130/06-paired-parent-round8.md and round8_parent_scan.py at paper audit pin 0b77063575b7e8fad97659906952e25ba5420c33. Raw 43434339-byte record-0638.json not retrieved this turn; historical exact row stream and sum reused, not represented as a new full replay.

## 1. Exact original row ownership, no paired/priority credit

Let a=417/5000,h=19/125,d=59/250. Small band bins I_j=[a+(h-a)j/48,a+(h-a)(j+1)/48), 0<=j<48; large J_j analogously [h,d). Use literal original owner endpoint convention: the open mathematical domain a<w<z<y<x<h (U10) or a<w<z<y<h<x<d (U11), with original equality endpoint rules for arithmetic tuples. If exact h belongs to neither open band, use actual manuscript literal term rule and pay fixed-coordinate walls through V45, not invent another row. For U10 each weakly decreasing index quadruple (ix,iy,iz,iw) owns its intersection with the strict-order chamber; U11 x index independent, remaining triple weakly decreasing. Every eligible strict tuple has unique owner, including equal bin indices (not equal primes). Counts C(51,4)=249900 and 48*C(50,3)=940800. Historical row scan checked canonical ascending combinations_with_replacement followed by reverse within ordered slots; 1190700 unique complete seven-column rows [term,ix,iy,iz,iw,method,gainNumerator]. Row stream SHA256 16e119b67306906b7b0d033c7df5c6e739238c22aa2742a21c196d98870ebf17; source file SHA256 93bd7215e120cf7f3611249ab65830234d9ea570307d2514ab0b60fd8f612e6e. Historical total sum g/2^80 =5008990161747276788863/2^76. The round8 audit checked 80637 affected switched parents' floors, NOT all other rows. 40000 priority parent gains, E0/E1 deletion and affine slope belong to other formula/budget stages, excluded here. E=false applies to whole source, not actual deleted mask.

## 2. Exact tied-bin masses (general reusable integral proof)

Write dmu4=dx dy dz dw/(xyzw), M_C=int_C dmu4, Z_C=int_C dmu4/z. Partition tied coordinate indices into consecutive blocks on the same interval [l,h0]. For an ordinary log block of k slots, the weight is symmetric and order chambers have equal masses by permutation, diagonals null; mass J(l,h0)^k/k!, J=log(h0/l). Multiply across independent distinct bands. For the block containing distinguished z, let r coordinates be above z and s below z IN THAT BLOCK. Fix z=t: larger log slots contribute log(h0/t)^r/r!, smaller log slots log(t/l)^s/s!, each independent ordered chamber. Then its Z-factor is exactly
 1/(r!s!)*int_l^h0 log(h0/t)^r log(t/l)^s dt/t^2.
All other blocks multiply their ordinary log factors. In U11 large x separate even when its integer index equals another index; interval identity, not integer index identity, defines tied group. This proves the correct asymmetric ordered mass; never divide an asymmetric integrand's full rectangle by a factorial.

General finite exact primitive for Z-block: substitute v=log(h0/t), J=log(h0/l), dt/t^2=-exp(v)dv/h0. Let P(v)=v^r(J-v)^s, degree k=r+s<=3. An antiderivative is exp(v)*sum_(j=0)^k (-1)^j P^(j)(v), verified by telescoping differentiation. Hence Z-block equals
 [ (sum (-1)^j P^(j)(J))/l - (sum (-1)^j P^(j)(0))/h0 ]/(r!s!).
Compute signed polynomial by rational interval arithmetic; use lower endpoints when gain subtracts a cost and upper when bounding cost; cancellation can require high precision. All denominators positive. This is sufficient to implement exact tied mass supplier without numerical integration on each simplex. For fixed nonuniform near-cap subpieces, use actual ordered-region intersection; do not apply independent-block formula to additional coupled cuts.

## 3. New exact global common baseline check (performed this turn)

Let J=log(h/a), T=log(d/h). Integrate first over x,y,w at fixed z. Then
 Z10=int_a^h log(h/z)^2*log(z/a) dz/(2 z^2)
     =(J^2-4J+6)/(2a)-(J+3)/h;
 Z11=T*int_a^h log(h/z)*log(z/a) dz/z^2
     =T*((1/a+1/h)*J-2*(1/a-1/h)).
Set C_omega=70893/125000, common upper baseline A=K0*C_omega*(Z10+Z11). From S<=d+3h, z<=h, rough argument >=77/38>2, so omega<=C_omega by original envelope. Actual K<=K0 gives same safe baseline. Unit residual has negligible absolute mass by V39. No priority credit or removal.

This round independently computed directed rational log intervals with 96 positive atanh terms. For x=h/a or d/h, zeta=(x-1)/(x+1) in (0,1), l=2 sum_(j=0)^95 zeta^(2j+1)/(2j+1), u=l+2*zeta^193/(193*(1-zeta^2)); l<=log x<=u by geometric remainder. Evaluate Z10 with lower J^2 and upper negative terms for lower, vice versa upper. Z11 has both factors positive (checked by rational inequalities), multiply respective lower/upper. In exact Q80=2^80 units obtained
 896999344430021948034663 <= Q80*A <= 896999344430021948034664.
The candidate rational baseline budget implied by locked B48 plus historical sum is A_up=896999344430021948042506/Q80, strictly larger than computed upper (slack 7842 integer Q80 units). This is a newly verified sufficient baseline, NOT a claim to have read the exact saved baseline field. Historical gain G=80143842587956428621808/Q80, i.e. 5008990161747276788863/2^76. Exact integer check:
 896999344430021948042506 - 80143842587956428621808
 = 816855501842065519420698
 = 2*408427750921032759710349.
Thus A_up-G=B48 exactly. No new gain claimed, only independently verified global baseline arithmetic. B48 approx .6756870343810306. The full mathematical implication still requires original gain directions for every row.

## 4. Per-row sufficient proof: gain from one actual count supplier

For each actual row C, define exact common baseline A_C=K0*C_omega*Z_C. Read literal saved method and gain g_C>=0 from actual record-0638 (not yet retrieved this turn). Require ONE actual certified count supplier on the entire row (or a finite disjoint directed subdivision whose entire sum is bounded). If method0 (switched), require omega_C>=sup omega((1-S)/z) on C with actual original interval certificate. Then true switched count in H_N units <=K0*omega_C*Z_C, by RA15/RC07. Sufficient gain check:
 g_C/Q80 <= K0*(C_omega-omega_C)*Z_C.
A safe stored g=0 can use baseline itself, without needing omega_C<=C_omega from an interval algorithm. If method ordinary tag j=1..16, check actual original mask/W dictionary and whole-box strict full/selected/W gates; freeze branch BEFORE arithmetic count. Let L(v)=lambda(v)-S(v), s(v)=max(2,L(v)/w). From exact affine cap pieces (min tent or W), bound L_min>0 and L_max, and s-range [s_min,s_max]. H_low = minimum of literal H248 envelope over full reachable closed scalar range, including min at knots, clamp at 2 on positive-measure branch and zero outside table if applicable. A safe sufficient constant row upper:
 U_C=4*(1-H_low)*M_C/L_min.
A valid tighter source enclosure may instead use exact integral of 4(1-H248(s(v)))/L(v) or disjoint certified subpieces, but not assume the crude constant covers the original saved gain without checking. Verify gain direction g_C/Q80<=A_C-U_C using lower bound for A_C and upper U_C. Since OW16/H248 actual arithmetic supplier only proved at fixed physical cap/cutoff on compact refined pieces, bridge moving ideal lambda(v) by fixed rational near-cap refinements with original margins, literal H lookup and arbitrary precision before N->infty. For root ordinary upper count lowering cutoff to min(w,L/2) is directionally safe and argument clamp s>=2. Pay any unresolved geometric/knot strips with actual positive switched supplier using V45 and absolute O(delta H_N); structural clamp s=2 retained. For proof of limiting row bound by integral, choose finite partition based on exact affine and knot walls then use V41 positive measure and V45 cutoff transport; no assertion of pointwise prime count in each tuple. Limit N->infty first then precision->0. Use one valid actual option per subcell, and sum once. If all available options fail or source mismatch, row remains OPEN, not automatic fallback retaining saved gain.

Source code read this turn at formalization pin 108a43a466dbfc26c3c8fcfde3ffa4ebd7f175fe:
- P5ZU1011OriginalSixteenPolicyBank.lean blob 3e67c9db892ceec534fead2bbd60e8116b5718a4, literal 15 nonempty selected masks and distinct W.
- P5ZU1011OriginalSixteenStaticCellWinner.lean blob 0d38476cd2a25b3f5bb4f5ac5318f578dc09f8de, tag fixed at rational corner with whole-box eligibility, BUT cornerAtom frozen at a single corner.
- P5ZU1011OriginalSixteenStaticNativeCompiler.lean blob 7058189ccf1ff279fc9794e59507c0a69e547878, actual ordinary/fallback partition and raw native estimator, explicitly no H248/PP licence.
- P5ZU1011OriginalSixteenNearCapBoxProfiles.lean blob fc82222ff5366acb27562951519cfe920950ffc8, physicalResidual/cutoffExponent and near-cap margins.
- P5ZU1011OriginalSixteenSnappedTable.lean, off-strip stability of actual H248 lookup and clamp, finite fine mesh payment.
Important gap: static corner winner is not automatically the ORIGINAL stored n48 row method; frozen corner atom is not automatically a valid lower defect throughout a fixed n48 box. Uniform fine-mesh snap error as mesh->0 is not a proof at fixed mesh 48. A Lipschitz bound of a frozen kernel does not control actual H248 jumps. Either verify original row tag and closed-cell minimum/whole-row interval directly, or establish actual directed equivalent bound with refinement and compare against the original stored gain. Never claim equality to historical tag from a generic argmin definition. Do not spend new favorable gains from alternative method without explicit directed proof that locked B48 holds.

## 5. Final finite row summation

Let actual positive count A_N=Y10(N)+Y11(N) with E=false and original source labels. For each fixed row, after geometric approximation and actual count suppliers, require limsup A_{C,N}/H_N <= A_C - g_C/Q80. By exact disjoint coverage and finite R=1190700, limsup sum<=sum limsup; for every precision choose common eventual threshold max over finite row thresholds, or use a common error budget epsilon/R, including zero-mass cells with absolute o(H_N). Then
 limsup A_N/H_N <= sum A_C - G = A-G <= A_up-G=B48.
This is the exact F086 consumer derivation, conditional on all actual row suppliers and shared F041/F043/F023/F037/H248. No assumption of rowwise relative error at zero mass. No subtraction of actual deleted counts, no affine slope, no priority. Finite row cover and global baseline provide a valid final design only when actual original directed row gain certificate is available; historical row sum alone not enough.

## 6. Atomic ledger

NR01 original two bands and owner convention -> disjoint ordered cover; historical complete row stream checked.
NR02 symmetric log blocks -> ordinary M_C exact.
NR03 distinguished z conditional integration -> tied Z_C exact.
NR04 finite polynomial primitive -> rational/log evaluation of tied Z_C.
NR05 whole-domain Z10/Z11 closed forms -> exact common baseline.
NR06 exact 96-term rational enclosure -> A<=A_up (CHECKED CURRENT TURN).
NR07 historical G + integer ledger -> A_up-G=B48 (CHECKED CURRENT TURN).
NR08 original method0 + actual omega and directed saved gain -> row switched bound (historical 80637 rows checked, remaining original rows OPEN; actual arithmetic supplier conditional).
NR09 original method1..16 + actual whole-cell gates/defect minimum/near-cap refinement -> row ordinary bound (OPEN original raw rows/certificate and analytic suppliers).
NR10 static winner/actual row tag bridge and frozen-vs-true H248 safety -> OPEN (do not infer from current source).
NR11 finite row error and sum -> final F086 consumer (CONDITIONAL).
NR12 complete original row binding + actual signed/positive count licences + H248 -> F086 DESIGN closure (OPEN).

This round makes new exact baseline and final arithmetic progress, but cannot mark all original 1190700 row gains verified. Retained historic audit only validates the complete row keys/sum and the 80637 affected switched floors, not all ordinary/remaining switched floors. Current raw original record-0638 and exact source interval fields not available. No repeated bulk calculation and no Lean construction. F086 DESIGN_OPEN / construction LOCKED.
