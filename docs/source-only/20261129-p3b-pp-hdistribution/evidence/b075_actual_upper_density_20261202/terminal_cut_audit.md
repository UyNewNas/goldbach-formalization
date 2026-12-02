# Phase I b=3/4: mainline B terminal cut and constant interface audit

## Status and scope

**SOURCE_REVIEWED.** This is a read-only inspection of actual declaration types and proof bodies, plus their frozen manuscript derivation. No Lean source was edited, no compiler job was run, and no root or F formula was closed by this audit.

Active formalization head: `UyNewNas/goldbach-formalization@f63b9a65f0367cf8cd999dab720a8f8ba22c5611`, branch `codex/line-b-m001-actual-s1-20261201`. The parent verified `short@e139be53476233d7e0c41ca452fbce04f9b2045c` and `dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc` in this turn. The current C branch was read at `mainline-c-20261130@b1416824c70a98aeb0eb0f0f41e9da7c4cac73ed`; its README still explicitly leaves actual hLower/hUpper open. This is not an exhaustive declaration audit of that C branch.

The updated policy files `b075-minimum-terminal-closure.md` and `terminal-closure-and-defensive-proof-control.md` at skill version 0.1.4 were read in full. The original F lock is preserved. All Phase I claims below are separate derived targets.

The three bounded search directions were (1) the actual compact upper consumer and its proof callers, (2) existing final/count transfers, and (3) actual lower/prime-product supplier obligations. Default-branch GitHub search was used only to locate known filenames; every declaration cited below was then fetched at the locked B head. Search negatives on the default branch are not evidence of absence on other branches.

## 1. Exact active root and existing final transfer

The active Phase I goal is eventual existence for every sufficiently large even N with the original counting convention: N=p+r*q, p and q prime, r=1 or prime, and r<=q^(3/4). A positive count margin on the original `singularNormalization` suffices. Neither 0.016 nor the frozen 0.0165 endpoint is mandatory for this first-stage existence goal.

The existing actual finite identity is

    D12_eq_RealDb_add_RealB (b : Real) (N : Nat)
    RealDb_cast_eq_D12_sub_RealB (b : Real) (N : Nat)

in `ImbalancedChen/CurrentMainTheorem.lean`, blob `feb9f65c5e0268b93eec458cd0faa5151181aa2d`.

That file already has the fully parameterized theorem

    eventually_real_transfer_of_bounds
      {b : Real} {H : Nat -> Real} {c k delta : Real}
      (hH : eventually Even N -> 0 < H N)
      (hLower : forall epsilon>0, eventually Even N ->
        (c-epsilon)*H N <= D12 N)
      (hUpper : forall epsilon>0, eventually Even N ->
        RealB b N <= (k+epsilon)*H N)
      (hdelta : delta < c-k)
      : eventually Even N -> delta*H N <= RealDb b N.

Its proof chooses one epsilon=(c-k-delta)/4, intersects the actual eventual bounds, and consumes `finite_real_transfer`. There is no fixed `currentK`, `currentC`, or extreme exponent in this supplier. Phase I can instantiate b=3/4, H=singularNormalization, c=c', k=K'*log(4/3), after those actual bounds and a strict positive margin have been supplied. A new final transfer framework is unnecessary.

For existence directly, `ImbalancedChen/AsymptoticTransfer.lean`, blob `bc12cbc4b2f920acc21b18228f9b58922a992957`, already supplies

    eventually_exists_imbalanced_of_bounds
      {num den : Nat} {H : Nat -> Real} {c k delta : Real}
      hH hLower hUpper (hdelta : delta<c-k) (hdelta_pos : 0<delta).

It gives an actual additive prime witness with `ImbalancedReceiver num den (N-p)`. At num=3, den=4, `B_eq_RealB` and `Db_eq_RealDb` connect the rational and real counts. This is reuse of the actual count, not a surrogate receiver or an abstract count identity.

The more specialized `current_theorem_1_1_of_manuscript_bounds` and `CurrentNumericalTransfer` corollaries hard-code currentC/currentK. They should not be used to claim the revised c'/K' endpoint by changing their meaning. Their original statements and status remain preserved.

## 2. Actual upper terminal and the K' issue

The current compact consumer is

    P3BActualRetainedModeUpperTerminal.
    eventually_RealB_le_currentK_log_of_compact_retained_modes

(source blob `c0df8618619b9d336ab47a275caf67473158a0f1`). It uses the same actual coefficient

    retain(P) = actualExtendedThirdCompactUpperPolicy
                  (e delta) (h delta) (m delta) P false
    roughPrimeCap(N) = ceil(N^thirdPrefixRho)
    rho = attachedUpperCoefficient
            1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N.

Its two substantive inputs remain:

1. `hDensity`, uniformly for every delta>0, for this same rho, with right side `(currentK+delta)*(singularSeries N/log N)`.
2. `hModes`, for every delta and arbitrary positive width ceiling, one positive width and one uniform D before N, the chart/order/occupied pair and every xi with norm<=1+log N; the literal `finiteProductSignedError` of `modeBlockMass` is bounded by D*N/log(N)^17.

The proof obtains actual cap and nonzero coarse support internally, then consumes the projected-order terminal. It does not assume physical walls or proper-power budgets as new independent inputs.

**K' cannot be passed to the argument named K in the projected-order theorem.** That K occurs in `(q:Real)<=K*N^theta` and is a support-cap multiplier. The density and final count constant of that theorem are still hard-coded `currentK`.

All inspected asymptotic upper wrappers fix currentK=8452171/1250000. A weaker density bound at K'=6.7619 therefore does not satisfy their hDensity hypothesis for every arbitrarily small delta. There is no legal inference from the numerical ordering K'>currentK to the stronger currentK bound.

### Lowest existing constant-free supplier

`P3BSmoothOuterUpper.RealB_cast_le_actual_smooth_outer_density_add_PP`, blob `e53132a332091106b06ac4b7d9a773200ddeb5cd`, is already K-free. It proves the finite actual bound

    RealB b N <= actualSmoothMass * physicalDensitySum(same attached Q,rho)
                 + actualSignedSmoothPP(same Q,rho)
                 + ceil(N^(nu*r)) + manuscriptHalfProductCutoff(kappa,N)+1.

It establishes the actual majorant, exact same-rho coprime cancellation, and the original finite cutoff terms. This source must be reused.

### Smallest parameterization along the current paid consumer path

To let a verified K' density feed the existing compact retained-mode path without duplicating a terminal framework, the five constant-bearing canonical proofs on that path are:

| Order | Module and declaration | Relevant change |
|---|---|---|
| 1 | `P3BSmoothOuterBudget.eventually_RealB_le_actual_smooth_budget_of_analytic_inputs` | Replace density/currentK occurrences by a fixed density constant Kden>0; preserve actual finite bound and all error payments |
| 2 | `P3BUpperWallTerminal.eventually_RealB_le_currentK_log_of_actual_smooth_upperWall_suppliers` | The budget denominator becomes Kden+log(1/b)+5; preserve the same precision/width choices and wall assembly |
| 3 | `P3BWallPaidTerminal.eventually_RealB_le_currentK_log_of_actual_smooth_logCube` | Pass Kden through; existing log-cube absorption and full-wall supplier are unchanged |
| 4 | `P3BProjectedUpperTerminal.eventually_RealB_le_currentK_log_of_actual_projectedOrders` | Pass Kden through; keep its separate support-cap K distinct |
| 5 | `P3BActualRetainedModeUpperTerminal.eventually_RealB_le_currentK_log_of_compact_retained_modes` | Same actual policy, rho, cap and hModes, with hDensity at Kden and the corresponding hUpper conclusion |

Only the first two proofs use positivity of the density constant in arithmetic. The later proofs forward that constant. One can retain the original currentK-named declarations as specializations of the generalized canonical proofs. The original `P3BSmoothOuterTerminal` is not on this actual proof path and need not be generalized merely for symmetry. No change to the K-free finite leaf, wall estimates, Fourier reduction, proper-power estimates or hModes predicate is needed.

This interface is a Phase I necessary consumer adaptation if the candidate K' is selected and certified. It is not a proof of the new density or hModes. It should not displace the hard actual spectral work, nor be counted as closing F041 or hUpper.

## 3. Does b=3/4 remove the analytic requirements?

No such removal follows from the inspected actual types or frozen proof.

The frozen manuscript is `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`:

- `introduction.tex`, blob `ff099f8ce9e1d8cbb6a87b92fe59a2622a400252`, contains `cor:headline` at b=3/4, the exact D12/Db/Bb counting definitions, the positive same-coefficient theorem, and the factor log(1/b) from the excluded-factor region.
- `argument.tex`, blob `90234d94460f1d7d59982635d7bf54c9b19250da`, says `prop:current-medium` supplies the medium branches of `eq:current-PP`; the other low-rank/long branches have separate estimates. The same signed PP theorem is consumed by actual upper trees, actual lower trees, marked/ordinary descendants, and positive switched families.

In the actual upper consumer, b enters the smooth physical factor region and its roughness gap. It does not change the attached divisor coefficient, its support exponent, the residue, or the required signed-mode estimate by itself. Thus replacing b by 3/4 does not prove medium branches empty, permit a below-half theorem at an above-half level, or eliminate the same-rho signed PP error.

**Classification:** actual signed distribution on the retained upper/lower/marked/switched families is `SHARED_ESSENTIAL` for the current manuscript route. The actual restricted-medium estimate on its occupied medium atoms is a required ancestor of that route. The full all-family/all-A F041 and F043 roots are stronger interfaces than one fixed hUpper application; their entire strength is not proved minimal merely by their numbering. No smaller sufficient family or reduced estimate has been demonstrated in this audit, so there is no justified analytic deferral from the b change alone.

In particular, the compact hUpper path only asks for log^-17 at its actual retained modes, then log^-5 projected orders, then log^-3 physical PP. This fixed precision chain was already present before the Phase I change. It must not be confused with closure of all-A F043. For C, different actual marked/singleton families and precision losses still require their own applicability; the hUpper estimate alone does not certify them.

## 4. Actual lower requirement and boundary

`CurrentMainTheorem.current_theorem_1_1_of_manuscript_bounds` has the actual hLower type

    forall epsilon>0, eventually Even N ->
      (currentC-epsilon)*singularNormalization N <= D12 N.

For Phase I the generic transfer consumes exactly the analogous statement with c'. It does not allow reusing currentC for a coefficient/upper budget changed to K'.

The actual paired-weight bridge in `ImbalancedChen/CurrentChenSummedBridge.lean`, blob `856c2ea470b4f76a230edc2168f4c4dbe6fcb1fb`, proves

    eventually_currentChenPairedPrimeSum_sub_normalized_error_le_four_D12
      (epsilon>0)
      : eventually N, forall E,
        currentChenPairedPrimeSum N E - epsilon*singularNormalization N
          <= 4*D12 N.

It handles the current 417/5000 rough cutoff, squareful loss and receiver-one correction uniformly in E. It supplies no lower mean for the actual paired weight. A Phase I lower budget must still establish the matching lower mean at the selected actual E and K', retaining all negative costs and independent allowances.

`ChenWeightErrorBudget.eventually_D12_lower_of_eleven_upsilon_lower` is generic in c but uses the older literal 100/1149 Upsilon weight. It cannot silently substitute for the current paired weight. The inspected current pointwise bridge and the frozen source are the correct identity anchors.

The frozen argument explicitly uses `eq:current-PP` for the actual signed lower coefficient in its sharp-prime endpoint lemma, and for marked/switched families. Hence real B-to-C distribution remains necessary even if optional positive numerical credits are omitted.

## 5. Classification and terminal delta

| Component | Phase I classification | Evidence boundary |
|---|---|---|
| Original finite D12=Db+Bb and generic final transfer | `INTEGRATE_OR_REUSE` | Exact existing source/type/proof inspected; no new compiler claim |
| Actual upper same-rho density at selected K' | `ESSENTIAL_PHASE_I` | Candidate K'=6.7619 is not an accepted mathematical supplier here |
| Actual retained signed modes / PP and their admissibility | `SHARED_ESSENTIAL` | Explicit hModes consumer and frozen upper/lower/marked/switched use |
| Actual medium spectral ancestor | `SHARED_ESSENTIAL` in the retained manuscript route | No smaller sufficient analytic replacement established |
| Constant interface K' into compact hUpper | `SOURCE_INSTANTIATION` / necessary consumer adaptation | Five current constant-bearing proofs identified; no change implemented here |
| Complete all-A F041/F043 as a minimal Phase I target | `UNKNOWN` as a minimality claim | Existing full roots remain OPEN; sufficient fixed-family weakening requires a separate proved derivation |
| Actual lower c' for the selected K'/weight | `ESSENTIAL_PHASE_I` | Generic transfer cannot replace missing actual mean estimates |
| G5-G22 / G19 exhaustive numerical precision | `DEFERRED_PHASE_II_CANDIDATE` | No one-sided omission or actual-policy density comparison proved here; geometric/coefficient obligations are not automatically deferred |

Terminal delta:

- Active root: Phase I b=3/4 existence with a strictly positive same-normalization margin; original F roots preserved separately.
- Real final consumer: `eventually_real_transfer_of_bounds`, or rational `eventually_exists_imbalanced_of_bounds` at 3/4.
- Immediate cut before: actual hLower(c'), actual hUpper(K'), strict positive margin; inside B, same-rho density plus actual retained-mode distribution and its analytic ancestors.
- Reused source: actual finite count identity, K-free smooth upper finite bound, paid wall/mode reductions, actual paired-weight finite/count bridge.
- New verified mathematical closure: 0. New numerical coverage: 0. New original F closures: 0. New Phase I root closures: 0.
- Resolved semantic blocker: K in the projected-order theorem is a support multiplier; the currentK constant cannot be replaced by K' through that argument. The existing generic final transfer already supports revised constants, so no new final framework is needed.
- Cut after: analytic and numerical suppliers unchanged; the exact minimal constant-bearing consumer path for a legitimate K' adaptation is now identified.
- Next indispensable mathematical action: prove the actual common-frequency spectral bound needed by occupied medium branches, retain the true external-input boundary, and return it to the same physical signed PP family. Separately adapt the identified canonical upper constant interface only as needed for an actually certified K'.

## Source blobs for the actual upper chain

| Module | Git blob at locked B head |
|---|---|
| P3BSmoothOuterUpper | e53132a332091106b06ac4b7d9a773200ddeb5cd |
| P3BSmoothOuterBudget | 59b0efc5805c3ddd0290287750262b00ddf88ff1 |
| P3BUpperWallTerminal | 6158a78d121d14d4b2dc8cd9cfc8ed1eb01d292c |
| P3BWallPaidTerminal | 652c36653b796d5c3fc4d0dc05b504ec46c38a6f |
| P3BProjectedUpperTerminal | 89cf264f6b41925361754bbcb8dbcf2887e023c9 |
| P3BActualRetainedModeUpperTerminal | c0df8618619b9d336ab47a275caf67473158a0f1 |
| P3BUpperShellPaid (unchanged wall supplier) | d841958f8966b6629e32d05363decb4f83a2ba01 |
| CurrentMainTheorem | feb9f65c5e0268b93eec458cd0faa5151181aa2d |
| AsymptoticTransfer | bc12cbc4b2f920acc21b18228f9b58922a992957 |
| CurrentChenSummedBridge | 856c2ea470b4f76a230edc2168f4c4dbe6fcb1fb |

