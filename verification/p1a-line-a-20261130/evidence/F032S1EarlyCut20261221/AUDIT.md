# F032-S1: four-credit pruning on the original actual policy

**Result:** exact scalar sufficient budget and an independent restricted charge proof. F032-S1 remains OPEN pending actual same-policy suppliers/acceptance. No new numerical integral work, source rebuild, Lean run or change to the full F032 lock.

## Budget: two different conservative choices

Use $K_1=3380883/500000$, $U_0^+=680932614173843/10^{14}$, and the two distinct original $u$ charges, each $145007961227048312210593427530128000784681/11807308407697609823574244952794825721118720000$. Existing independent G15+G16 lower bound remains exactly $1297555928017000219960802/2^{96}$. The retained early IDs are $1,2,3,4,5,6,7,9,11,12$; omit credits G8/G10/G13/G14. Exact Python uses the immutable rational endpoints in finite-data/finite-construction-data.json SHA-256 c40e4fa7cac0560229b6bebff7ade3a0a8cf3d2d8f2cf706d53b6cb6b0d3841b. Then:

1. With the full original G2 endpoint, margin after both $u$ charges is $88192878338596009027743974842241866356483470623/57652873084460985466671117933568484966400000000000000>0$ (approximately $1.52972\cdot10^{-6}$).
2. **Optional, separate weakening of G2**, keeping the same four zero-credit choices: if the actual G2 transfer supplies only $10051/10^6$, the residual margin is $51431346199144577931438991400997863642883470623/57652873084460985466671117933568484966400000000000000>0$ (approximately $8.921\times10^{-7}$). The weaker scalar is the historical independent replay's safe finite buffered endpoint (independent-fifth-subdivision-replay-audit.json SHA-256 d0be14498f7d32ef6f0308e9ecd1584c9b5e15d8dbd2045d87732e6b397a3554). The report verifies all 292633 parents and 18728512 children in its stated scope; it is not by itself a proof on the final common physical strategy. No replay of these 18.7M terms was performed here.

All input data credits are conditions on the actual analytic suppliers; this is not an unconditional upper-density conclusion. At each proof choose the sum of all new approximation tolerances strictly below the applicable exact margin. Companion script SHA-256 123ef73107285bc043da14e6af784327383482ab71c4df077f05b6b8e920a3ec and actual exit-0 stdout SHA-256 ff4224fc05d86e5dbe2e914b278c40bc07b5ab2057e5a275f680271001b645ca are archived next to this note.

## Exact four-piece restriction, without changing the raw strategy

Historical selector source at goldbach-formalization commit 9239115d44d4034d5d95ad2101dd9ffba7069631. In [P2OriginalLaterSixthKernel L19–24](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P2OriginalLaterSixthKernel.lean#L19-L24) (blob 7799d3ed7038afd0bc9fc2ca5fd50c8480a5ed1b) and [P4AOriginalSixthLaterLiteral L1267–88](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P4AOriginalSixthLaterLiteral.lean#L1267-L1288) (blob 00430bac212b2d4aa73007bd7390b67a2450d4c9) the precise mapping (all Piece/epoch IDs zero-based) is:

| Published slot | Piece IDs | Epochs | S1 treatment |
| -- | -- | -- | -- |
| G8 | 0,1 | 0 | no credit |
| G9 | 2,3 | 1 | credit |
| G10 | 4,5 | 2 | no credit |
| G11 | 6 | 3 | credit |
| G12 | 7 | 4 | credit |
| G13 | 8–14,19,20 | 5,6,1,2 | no credit, including both corrections |
| G14 | 15–18 | 7 | no credit |

G7 is its separate exact preceding eleven-row payment and G4 the earlier saved-sixth payment. At no point delete their actual actions, the actual 8-stage later policy, or its terminal cap. Keep the same historical sixth input for the seventh and for both previously verified eighth slots.

**Direct separation, no vertex enumeration.** The only same-epoch retained pair is 2/3, with actions 2/3. In the literal source, rowsCell2 line 184 and rowsCell3 line 248 impose the opposite strict tests given by **row 43 (zero-based)**:

$$
-25/64+2t_1+\tfrac32t_6>0 \qquad\text{and}\qquad
25/64-2t_1-\tfrac32t_6>0.
$$

In both actions mapped=true, but [P2OriginalSixthElevenLogSemantics.chart L128–129](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P2OriginalSixthElevenLogSemantics.lean#L128-L129) preserves the first and sixth coordinates. [P2OriginalLaterSixthSourceIntegral L24–27](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P2OriginalLaterSixthSourceIntegral.lean#L24-L27) (blob fa9171ea4e3f1cccbbcfb59a36b497326d199057) defines each owned domain as a subset of the exact literal strict Source. So sharing the same point contradicts the opposite signs; equality is in neither owned interior. This is a genuine proof of the only retained same-epoch separation, not a small sample. All remaining credited epochs have one piece; no spatial disjointness is needed *across* exact successive epochs. In particular the two G13 corrections 19 and 20 do not enter the restricted test and no longer need their same-epoch compensated-pair proof for **pricing** this S1 branch.

**Short proof for the retained subfamily without hiding any signed cost.** Let $R=\{2,3,6,7\}$, and let $A_{j,N}$ be the actual normalized difference of the raw policies at stage indices $j+2$ and $j+3$, $0\le j<8$. Use the original pre-$N$ limits and cutoffs. Form exactly the existing trimmed tests but sum only over $i\in R$ having epoch $j$. Where any test is live there is only one by the preceding strict separation and the trim-inside-owned property. Every retained piece is ordinary (not correction); the existing one-piece reciprocal and true rounded maximum comparison apply to that single piece: the actual previous cap is $\le a_i$, and the actual next maximum is $\ge b_i-O(\mathrm{width})$. Positive original cutoff bounds both denominators away from zero. Thus the original profile lower bound incurs the same $O(\mathrm{width})$ and ordinary uniform error as for one live original charge. Where there is no retained test, apply [P4AOriginalOrderedLaterChanged.whole_admitted_negative L99–130](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P4AOriginalOrderedLaterChanged.lean#L99-L130) (blob 09aafba32268a1c38a7417280bb8617d95b3f360): on actual admitted tuples the residual is $\ge-\eta$. Outside admitted tuples the actual summand is exactly zero, not substituted by a bound. The old fixed cutoff cube mass is $O(1)$ by F027.measure, so all negative residual costs where the test is absent are $O(\eta)$ uniformly. In successive limits, with all finite parameters chosen before $N$, for any prescribed $\epsilon>0$:

$$
A_{j,N}\ge \sum_{\substack{i\in R\\\mathrm{epoch}(i)=j}}\int_{\mathrm{owned}(i)}\! K_i-\epsilon/8,
\qquad
\sum_{j=0}^7A_{j,N}\ge g_9+g_{11}+g_{12}-\epsilon .
$$

The exact original telescope yields the covered output stage 2→10. Epochs 0,2,5,6,7 therefore generally have no **credited test** but never acquire an asserted finite-$N$ zero or exact nonnegative signed difference. Retained slots have only the four ordinary source-integral lower certificates. If the full original exists_each_epoch theorem were already usable, the same algebra follows by its application and nonnegativity of each piece density, but that path includes the old G13 paired proof transitively and does **not** reduce its unpaid dependency graph. The cost-saving interface restricts the original single-epoch test proof to these four pieces and uses the same global negative remainder bound.

## Remaining true interfaces

- Lower early fees G1/G2/G3 are one low same-target payment, not just archive floors. P1OriginalFourthCofinalGain.exists_cofinal_union_fourth_gain gives the right cofinal API candidate for G1, with geometry plus the same archive. P5OriginalFullFifthFloorIntegral.original_fifth_endpoint_sub_reserve and P5OriginalArchiveCommonRawMean.eventually_actual_common_rawDifference_error are the original G2 reserve and carrier alignment candidates. The historical floors split at actual common3→policy4→policy5 and P4AOriginalEarlySumComparison.same_target is then required to move the pair to the final finite dispatch. G3/whole-tail owner work is tracked separately. None of these is promoted simply because a matching source exists.
- G4 and G7 remain essential and already have precise named actual owner/payment interfaces (P4AOriginalOrderedSavedGain.exists_original_G4, P4AOriginalElevenOrderedPayment.exists_original_G7_ordered_payment). The narrowed later window still requires the genuine four charts' owned/source, actual cap eligibility, and the all-stage sign side condition; do not remove source data needed for maintenance of the unchanged final P6, actual G15/G16 parents, whole_admitted_negative, or F037 licence downstream. The removable scope is unclaimed price integrals, their pricing-only disjointness, and G13 correction pair accounting. Nothing has been rebuilt.
- G5/G6 are the final **upper-half** action after the retained low eighth state. [P4AOriginalFiniteFallbackJointGain.gains L30–36](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P4AOriginalFiniteFallbackJointGain.lean#L30-L36) (blob fad727a357ca6965b7a481702614ed4b919fc2b8) pays their joint difference on its own before/final. [RawLedger.before_eq_lowEighth / exact_all22_telescope L58–74](https://github.com/UyNewNas/goldbach-formalization/blob/9239115d44d4034d5d95ad2101dd9ffba7069631/ImbalancedChen/P4AOriginalFiniteAll22RawLedger.lean#L58-L74) (blob 88a37861a9d5bdfaec4cdb34196cc0fe5f91afe2) is the existing exact common-policy adapter. Retain its cutoff $w\le h$ and common $m,e,q,\omega$ choices; do not identify them with low parent6. No new eighth work.

No new accepted end-to-end supplier, zero new closed formulas, no Lean computation or command dispatch. This reduces the required **pricing** cut, while keeping the actual full original strategy, its possible signed losses, and the original V4 result unmodified.
