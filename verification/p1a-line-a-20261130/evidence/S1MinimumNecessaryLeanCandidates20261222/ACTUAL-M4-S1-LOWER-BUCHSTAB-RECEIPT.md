# Native M4 receipt: actual lower Buchstab feedback update

2026-12-22 Beijing. M4 ARM64 native Lean 4.33.0-rc1, pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Exact source 0d4463bd71bc817f4026aaf3631f2923acb237a1, Git blob 2e994afabdfe3db967cd632e55c96356ab3edd7d, SHA256 cc7e10655bc5a17aca316842c06f984e174b3dc240a0f2e2fcfce31e57477c8c. Existing 30 modules and exact accepted F079 cached; only new target compiled. Task 852f0dba8f7541358d30251c9b1b4cd5 succeeded exit 0.

Scope: the actual Buchstab count equality, fixed-total-Q cutoff direction, true labelled least-prime child family, disjoint physical cell-owner sum and signed previous-generation gain/debit implication are checked. The premise is one whole-family previous-generation upper per cell, with explicit geometry/ordinary lower anchor. This is not a proof of h248 or the actual finite-to-continuous weighted integral bound, nor the complete L5/L6 groups; their physical source binding and certified supplies are still separate. No numeric Lean replay.

## Actual output

```text
        1.55 real         0.91 user         0.69 sys
          2781380608  maximum resident set size
                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
              220608  page reclaims
                  12  page faults
                   0  swaps
                   0  block input operations
                   0  block output operations
                   0  messages sent
                   0  messages received
                   0  signals received
                   0  voluntary context switches
                5546  involuntary context switches
         22020567321  instructions retired
          6774345234  cycles elapsed
           453175640  peak memory footprint
replaying ImbalancedChen.P5S1ActualLowerBuchstab
ImbalancedChen.P5S1ActualLowerBuchstab.previous_upper_buchstab_lower.{u_1} {ι : Type u_1} (N : ℕ) (Q liN : ℝ)
  (T : Finset ι) (B : ι → ℕ) (sigma s : ι → ℝ) (Aminus Aplus : ℝ → ℝ) (H : ℕ → Fin 200 → ℝ) (m : ℕ)
  (owner : (_ : ι) × ℕ → Fin 200) (eAnchor : ℝ) (eOld : Fin 200 → ℝ) (hB : ∀ t ∈ T, 0 < B t)
  (hR : ∀ t ∈ T, 1 ≤ Q / ↑(B t)) (hs : ∀ t ∈ T, 0 < s t ∧ s t ≤ 6)
  (hCells :
    ∀ x ∈ ImbalancedChen.P5S1ActualLowerBuchstab.children N Q T B s,
      ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x ∈
        ImbalancedChen.P5S1ActualLowerBuchstab.closedCell (owner x))
  (hAnchor :
    Aminus 6 * ∑ t ∈ T, ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B t) (sigma t) - eAnchor ≤
      ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B sigma fun t =>
        ImbalancedChen.P5S1ActualLowerBuchstab.cutoff Q (B t) 6)
  (hPrev :
    ∀ (j : Fin 200),
      (∀ x ∈ {x ∈ ImbalancedChen.P5S1ActualLowerBuchstab.children N Q T B s | owner x = j},
          ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x ∈
            ImbalancedChen.P5S1ActualLowerBuchstab.closedCell j) →
        ∑ x ∈ ImbalancedChen.P5S1ActualLowerBuchstab.children N Q T B s with owner x = j,
            ImbalancedChen.P5S1ActualLowerBuchstab.childCount N B sigma x ≤
          ∑ x ∈ ImbalancedChen.P5S1ActualLowerBuchstab.children N Q T B s with owner x = j,
              (Aplus (ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x) - H m (owner x)) *
                ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B x.fst * x.snd) (sigma x.fst) +
            eOld j) :
  Aminus 6 * ∑ t ∈ T, ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B t) (sigma t) -
          ∑ x ∈ ImbalancedChen.P5S1ActualLowerBuchstab.children N Q T B s,
            Aplus (ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x) *
              ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B x.fst * x.snd) (sigma x.fst) +
        ∑ x ∈ ImbalancedChen.P5S1ActualLowerBuchstab.children N Q T B s,
          H m (owner x) * ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B x.fst * x.snd) (sigma x.fst) -
      (eAnchor + ∑ j, eOld j) ≤
    ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B sigma fun t =>
      ImbalancedChen.P5S1ActualLowerBuchstab.cutoff Q (B t) (s t)
'ImbalancedChen.P5S1ActualLowerBuchstab.previous_upper_buchstab_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
P5S1ActualLowerBuchstab.strict.log 777 729b187fce5748a378b240fbd8a0559243d904bee8b38ff3e37959a9df755e9a
P5S1ActualLowerBuchstab.stock.log 49 cbc3fb474f8a6c49e8f77dbbdf116f89d1daff35fb17d0cd5d2e0d80b6595951
P5S1ActualLowerBuchstab.axioms.log 2568 fee9aadec5b24580e25a9b137a99a4587405a9cedeb567b25429263e66102a52
P5S1ActualLowerBuchstab.olean 158104 f16c59c79b9b59616557bbc846c75e47a97d12344880143c590dde7a8283cbeb
VERIFIED_ACTUAL_LOWER_BUCHSTAB

```
