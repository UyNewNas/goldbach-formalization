# F043 — literal far-low tail and smallest actionable nodes

2026-12-09. S1 b=3/4. Baseline 93bdd450d17dcc3ea933498a11e962b562169643. Frozen coefficient-appendix.tex at b09e5791235ea2249ebc100db9d728251b276efa, coef:prime-product-insertion, coef:large-conductors. Original F041/F043 -> hUpper, actual coefficients, history, owner and cell masks, physical cap, Brun predicates, R=H_N=floor(sqrt N/log^2097177 N), D=D_N=floor(N^(191/384)), W=floor(N^(9/10)), T=log(N)^(2^46+23) for P=17 unchanged. S2 preserved. Node labels below are local execution IDs, NOT new F-formula IDs.

## This round: strict compile, not independent kernel acceptance

The exact lowBeta coefficient is beta if norm beta<=T, zero otherwise. The strict-compiled highDiscrepancy_sub_paid_eq_low theorem expands original highDiscrepancy minus exact product, near product, high far beta into the literal two-row far sum with this coefficient, on the identical actual carriers, and uses highDiscrepancy_eq_productKernel, highNearProduct_eq_restricted, highFarBetaProduct_eq_restricted. The strict-compiled modeHighFarLowBetaAbove_eq_literal transports it through the original modeScalar, ownerBank, high-cell complement, actualSmallRosserSupport, tag-labelled universe, signedSmall, physical/slot gates and D cutoff. No new logarithmic estimate. This is the necessary representation of the remaining existing analytic obligation, not a new terminal hypothesis.

| Module | Commit | Blob | strict task | elapsed s |
|---|---|---|---|---:|
| P3BActualFarLowBetaLiteral | b9c4ac2886ce0f34cb7369b1d175f2980a974684 | d94d61d925795555db9d42c59f319e2dca1795de | abb86d2b6ff94af28dde73c44a6afbc0 | 4.495 |
| P3BActualFarLowBetaModeLiteral | 512912418521802fa6a4e464776ccf88565357dd | cc48502647ad2f0eecee032e2cfd46163e200504 | 6daf6c448388467fba4a3cf79326a8d0 | 5.172 |

Lean 4.33.0-rc1, strict -DElab.async=false -DwarningAsError=true, no inherited dependency rebuild. Local initial simp issues resolved, mode initial heartbeat/weighted equality issue resolved by explicit congrArg instead of expensive congr. Successful exit code 0 both. Exact reconstructed source SHA256 matched the compiler receipts, and GitHub source readback matched the reconstructed text. Source SHA256 respectively e0be1f38f4596e7bd50a2623684e0b4559814e6427580abe1611374a5e307d63 and ce275c64f94f9a125fd076e1f1cf7bb93d2fac20a2678f8be4ee1327ff0def2b. Object SHA256 respectively 72f935e03a63b65def9f39800d76b11b285edb90ce588f9bbc7e79ac83ebd8b5 and c550c1547aeac37e0aa14c3feb25c573b918b00789dd61f823b4fa1cd553141c. Workspace /workspace/b-f043-low-beta-literal-20261209-r1. Independent leanchecker, axiom audit, extraction/restore and object archive not done: compiler connector returned Session terminated on follow-up. No new Release upload. Do not mark these modules independently accepted before verification.

Candidate P3BActualFarLowBetaCongruences.lean, task 63414c2db5444b4eb82a6f66293f1165 exit 1, 4.734s: final outer conductor filter mismatched during exact sum reorder. A proposed correction separates the sum over filtered F from sum_filter conversion; submission timed out and then session terminated, so do not assume corrected source landed, job launched or compiled. No source committed for this candidate. Recover workspace if possible, otherwise reconstruct only the failed needed identity from accepted primitive kernel and strict-compiled literal bridges.

## Minimal next nodes (ordered, not independent progress percentages)

Each line has a concrete check; only algebraic/finite verification nodes are presently known to be readily completable. The analytic gap is not claimed to have a solution.

| Local ID | Exact work / acceptance criterion | Dependency | State |
|---|---|---|---|
| B43-L01 | lowBeta_norm_le at T>=0, equality at threshold included | old beta | STRICT PASS |
| B43-L02 | beta_sub_high_eq_low, pointwise exact complement | L01 and highBetaAtom | STRICT PASS |
| B43-L03 | highFarBetaProduct_eq_restricted, image multiplicities preserved | actualProductCoefficient | STRICT PASS |
| B43-L04 | exact/near/far partition for every n,m, including equality and W=0 | previous exact and near proofs, L02-L03 | STRICT PASS |
| B43-L05 | highDiscrepancy_sub_paid_eq_low, literal kernel sum | L04 | STRICT PASS |
| B43-L06 | modeHighFarLowBetaAbove_eq_literal, all actual signs/weights/gates | L05 | STRICT PASS |
| B43-L07 | leanchecker on both modules and print axioms of four local and one mode declarations; hash/archive/restore receipts | L01-L06 | BLOCKED_COMPILER |
| B43-L08 | exact masked kernel on q>0, R>=1, unit/nonunit cases | primitiveProductKernel_eq_moebius, highProductKernel_eq_primitive_sum | candidate within failed module |
| B43-L09 | sum reorder to physical-level unit-masked congruence sums, no abs or weight change | L08,L05 | first strict attempt failed, fix unverified |
| B43-L10 | identify one shared total unit-masked mass B_q at each actual atom, independent of e|f|q | L09 | OPEN |
| B43-L11 | subtract B_q/phi(e) in the inner e-sum: sum_{e|f}mu(f/e)=0 since f>R>=1; all totients positive | L10 | exact mathematical identity, Lean OPEN |
| B43-L12 | prove literal original mode equals resulting signed sum of centered congruence discrepancies, including R>=1 eventual and positive active physical q | L06,L09,L11, existing support | OPEN |
| B43-L13 | audit matching F041/other existing estimates for the actual far-low coefficient, product-cut geometry, modulus e and physical-q unit mask; identify exact unpaid analytic subdomain, no invented stronger assumptions | L12, accepted actual classical source boundary | OPEN |
| B43-L14 | derive actual log-saving signed estimate on the uncovered subdomain, retain original signed physical weights; account for every shell and actual owner | L13 | CORE MATHEMATICAL GAP |
| B43-L15 | if a local estimate is actually proved, aggregate at original P=17 (or stronger budget if required by original owner/mode losses) with the original width quantifier order | L14 | BLOCKED |
| B43-L16 | invoke checked_wide_brun_upper_from_lowBeta_tail using actual supplier, not the tail premise; verify other original premises and final kernel | L15 and F041/matching density | BLOCKED |

The existing high-beta payment and exact/near payment remain independently verified and must not be repeated. The independent F041 same-family classical applicability and matching actual hDensity remain open, not hidden inside L14. Do not add branches just to get green lemmas; if no credible manuscript-derived split of L14 is available, keep it as one honest mathematical blocker.

### Exact proposed centered target (source-level derivation, not Lean accepted)

For one actual owner let b_m=lowBeta(d,T,m), S the original alpha/beta carriers with |nm-N|>W, and for physical q coprime to N define
B_q = sum_{(n,m) in S, (nm,q)=1} alpha_n b_m,
C_{q,e} = sum_{(n,m) in S, (nm,q)=1, nm=N mod e} alpha_n b_m,
Delta_{q,e}=C_{q,e}-B_q/phi(e).
Since e|f|q, phi(e)>0, and f>R>=1 implies f>1, the signed inner primitive sum of main means is B_q sum_{e|f}mu(f/e)=0. Thus the literal remaining local sum, with zero for (N,q)>1, should equal
(1/phi(q)) sum_{f|q,f>R} sum_{e|f} mu(f/e) phi(e) Delta_{q,e}.
The derivation preserves the original q-level coprime mask even though e can be strictly smaller than q. Do not substitute (nm,e)=1 or take absolute values termwise before proving a sufficient weighted cancellation bound. L09-L12 formalize this exact identity; L14 must prove actual savings, not assume them.

## Terminal delta

Before and after: actual non-Brun double-high far-low-beta tail norm <= C N/log^17 N still unproved. Literal arithmetic representation now strictly compiled and preserved, but not kernel-audited; no new certified finite coverage, no new independently accepted payment, no complete F or S1 root closure. Remaining proof cost unknown. Reuse-first: existing exact/near/high-beta/kernel/owner proofs reused unchanged; two successful small targeted builds; no dependency rebuild or duplicate framework. Main skill read; two referenced supporting documents returned not found. Restore compiler first, finish L07 and L09, then L10-L12. No scope expansion.
