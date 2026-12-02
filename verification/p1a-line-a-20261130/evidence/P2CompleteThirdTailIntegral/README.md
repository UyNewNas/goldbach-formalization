# F033: complete third-tail integral

Base: 14b4dba87aa18572d2a2f47cb8d9a2cdaf2facac. Formula lock: short at e139be53476233d7e0c41ca452fbce04f9b2045c, docs/FORMULA_LOCK_1106.md, F033. Frozen manuscript paper/release-20261106/en/numerical-appendix.tex, upper density, num:complete-tail (lines 199–230).

Actual D(s) = actualSieveGap s / (2 exp gamma) uses the existing continuous Suzuki factors. At s=2, the source boundary limit is zero by the concrete source contract, so the initial A/s and series branches join continuously. The actual weighted integral DDE now differentiates at s=3 as well as s>3. The locked derivative equality and inequality hold on the full domain s>=3; the quadratic decay with reference D(10) holds on s>=10.

For delta=1/100 and rho=19/96, the actual ideal-cap geometry gives residual >= rho-delta, and the delayed argument >=451/24>=10. The pointwise bound is 400*D(10)/(rho-delta)^2/(xy), and exact ordered triangle integration divides by two. The complete Lebesgue tail integral, including arbitrarily small positive z, is <= 200*D(10)*delta/(rho-delta)^2*(log(rho/delta)^2+2 log(rho/delta)+2). All strict/weak endpoint differences are null faces. The existing original dyadic D10 certificate and rational log certificate yield the original Tnew enclosure and the readable F031 cost bound 12313775/10^14. No hypothesis supplying the final integral or D10 numerical value is used.

Principal declarations in ImbalancedChen.P2CompleteThirdTailIntegral:
- normalized_gap_hasDerivAt_F033
- normalized_gap_deriv_le_F033
- normalized_gap_decay_F033
- original_manuscript_tail_integral_le_exact_D10
- original_manuscript_tail_integral_le_readable_cost
- strictTailMass_tendsto_zero

Nine strict source builds and nine independent leanchecker replays pass. All 319 owned kernel declarations of the nine rebuilt modules pass the permitted foundational axiom audit. The six root project declaration closures have counts 5, 7, 10, 143, 239, 160 respectively; nonproject boundaries are recorded separately. Existing source theorem statements are retained, with Lean API and elaboration repairs in P2CompleteThirdTailIntegral. Other imported objects reuse the recorded compatible cache. This is not a fresh whole-branch build or a final hUpper/hLower/main-theorem closure audit.

Status: F033 SOURCE_CLOSED for the exact locked formula and complete actual ideal tail in the recorded compatible import context. One newly closed whole locked formula; no newly certified archive rows. F031 complete U0 aggregation, F032 All22, F037 physical density and main theorem root integration remain open.
