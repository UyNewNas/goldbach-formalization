# Actual M4 upper Buchstab count-level bridge

2026-12-22 Beijing. Native ARM64, Lean 4.33.0-rc1, same pinned Mathlib and warm project stage. Task cf15aba79d894e7fa654daac561c72d1 ran two independent targets. Upper Buchstab succeeded (strict, stock replay, statement and standard axioms; output below), the other F043 candidate failed and is explicitly not accepted. Upper source b861fcdd9c112686fa8a0866bd0e1683a757d40d, blob c73313c48aa8b7b3e430e13c508b6bd9732962fb, SHA256 d983c60169a40fd7e7e883fbc0d26aae75d5b83581e0df2beb3406a853087283. Pins 519d492ace087e5695b86024824e7ad7cbe0d8c2.

Exact whole-family upper induction implication at fixed Q, ordinary upper anchor and previous-generation whole-cell lower bound; all true children remain in exact split; childArgument<2 contributes only actual nonnegative count, w=2 retained, no clamping. Prior physical cell licence, actual ordinary estimates and h_m are explicit assumptions, with oriented finite-to-harmonic measure source evidence still separate. No whole h248 or L5/L6 completion claimed. Only one new module, no numerical work.

```text
        1.55 real         0.90 user         0.68 sys
          2780610560  maximum resident set size
                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
              220654  page reclaims
                   1  page faults
                   0  swaps
                   0  block input operations
                   0  block output operations
                   0  messages sent
                   0  messages received
                   0  signals received
                   0  voluntary context switches
                5168  involuntary context switches
         21930075643  instructions retired
          6707313610  cycles elapsed
           452700480  peak memory footprint
replaying ImbalancedChen.P5S1ActualUpperBuchstab
ImbalancedChen.P5S1ActualUpperBuchstab.previous_lower_buchstab_upper.{u_1} {ι : Type u_1} (N : ℕ) (Q liN : ℝ)
  (T : Finset ι) (B : ι → ℕ) (sigma s : ι → ℝ) (Aminus Aplus : ℝ → ℝ) (h : ℕ → Fin 200 → ℝ) (m : ℕ)
  (owner : (_ : ι) × ℕ → Fin 200) (eAnchor : ℝ) (eOld : Fin 200 → ℝ) (hB : ∀ t ∈ T, 0 < B t)
  (hSigma : ∀ t ∈ T, 0 ≤ sigma t) (hR : ∀ t ∈ T, 1 ≤ Q / ↑(B t)) (hs : ∀ t ∈ T, 0 < s t ∧ s t ≤ 6)
  (hCells :
    ∀ x ∈ ImbalancedChen.P5S1ActualUpperBuchstab.activeChildren N Q T B s,
      ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x ∈
        ImbalancedChen.P5S1ActualLowerBuchstab.closedCell (owner x))
  (hAnchor :
    (ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B sigma fun t =>
        ImbalancedChen.P5S1ActualLowerBuchstab.cutoff Q (B t) 6) ≤
      Aplus 6 * ∑ t ∈ T, ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B t) (sigma t) + eAnchor)
  (hPrev :
    ∀ (j : Fin 200),
      (∀ x ∈ {x ∈ ImbalancedChen.P5S1ActualUpperBuchstab.activeChildren N Q T B s | owner x = j},
          ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x ∈
            ImbalancedChen.P5S1ActualLowerBuchstab.closedCell j) →
        ∑ x ∈ ImbalancedChen.P5S1ActualUpperBuchstab.activeChildren N Q T B s with owner x = j,
              (Aminus (ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x) + h m (owner x)) *
                ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B x.fst * x.snd) (sigma x.fst) -
            eOld j ≤
          ∑ x ∈ ImbalancedChen.P5S1ActualUpperBuchstab.activeChildren N Q T B s with owner x = j,
            ImbalancedChen.P5S1ActualLowerBuchstab.childCount N B sigma x) :
  (ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B sigma fun t =>
      ImbalancedChen.P5S1ActualLowerBuchstab.cutoff Q (B t) (s t)) ≤
    Aplus 6 * ∑ t ∈ T, ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B t) (sigma t) -
          ∑ x ∈ ImbalancedChen.P5S1ActualUpperBuchstab.activeChildren N Q T B s,
            Aminus (ImbalancedChen.P5S1ActualLowerBuchstab.childArgument Q B x) *
              ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B x.fst * x.snd) (sigma x.fst) -
        ∑ x ∈ ImbalancedChen.P5S1ActualUpperBuchstab.activeChildren N Q T B s,
          h m (owner x) * ImbalancedChen.P5S1ActualLowerBuchstab.thetaAtom N Q liN (B x.fst * x.snd) (sigma x.fst) +
      (eAnchor + ∑ j, eOld j)
'ImbalancedChen.P5S1ActualUpperBuchstab.previous_lower_buchstab_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
P5S1ActualUpperBuchstab.strict.log 777 409f97550d94346ba1cb4deaae910fd94f32e349e6a19b591d77570ba971d992
P5S1ActualUpperBuchstab.stock.log 49 2465b9fb4f5d16f7c46a37bf12bb0fa1b49b958899868718c68fb3a5e4fd71ac
P5S1ActualUpperBuchstab.axioms.log 2646 4405ca10ac18339c6a0d1a158dd38af43ef62bc5c6636b84822cb5f645323822
P5S1ActualUpperBuchstab.olean 163896 aece6ad9ca755b2969010da61b06c79518997b2e945b2437549fdac4e456ea80
VERIFIED P5S1ActualUpperBuchstab

```
