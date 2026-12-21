# Native M4 receipt — D12 and actual marked weak-cutoff bridge

2026-12-22 Beijing. Actual native ARM64 Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Cold task d63f09366b924637b64c3da9b4a6c9c3 compiled all 30 existing dependency modules and D12; its wrapper failed on multiline axioms parsing and the first F079 candidate had two linter diagnostics and an unresolved Nat.cast_sum. Warm task d7d99d89f8c84e428e2fd01b0702eba4 exit 0 corrected the parsing and rebuilt only F079. No recompile of D12 or numerical certificates.
D12 source 737442be5e4b24ae6c7f3cabcea05bd736d3aa63; F079 exact correction bba71cedc3984ab946b222b09de4a5c2f9c3c89d. Both strict and stock leanchecker succeeded; six inspected theorem statements report only the three standard axioms below.
Scope: D12 requires eight supplied real group bounds and numerical ledger; F079 proves actual marked Buchstab splitting and weak cutoff transfer with explicit ordinary and positive-strip bounds. These receipts verify the specified mathematical bridges, not full S1, nor pure Lean numeric closure. F079 physical carrier and group-specific analytic suppliers remain to be bound. All finite numerical endpoints are externally certified in exact Python, not regenerated in Lean.

## Actual combined output
```text
P5S1UnpairedEventualAssembly.strict.log 777 7f7ac1164258ce90c18a48a99670eaf00f9d909cab241013b0588a93f9a3e15a
        1.90 real         1.32 user         0.60 sys
          2791882752  maximum resident set size
                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
              222134  page reclaims
                   0  page faults
                   0  swaps
                   0  block input operations
                   0  block output operations
                   0  messages sent
                   0  messages received
                   0  signals received
                   0  voluntary context switches
                4427  involuntary context switches
         29799252087  instructions retired
          8229040459  cycles elapsed
           459483384  peak memory footprint

P5S1UnpairedEventualAssembly.stock.log 54 4baddece4db95d526030028540b5bc0f481b849c2ba8422dd147bd8b965eed94
replaying ImbalancedChen.P5S1UnpairedEventualAssembly

P5S1UnpairedEventualAssembly.axioms.log 1628 cf9a23df18acabbefe0f7a1f63f0ae3f4d0232b3fde596a4ed898eb0530b5e7f
ImbalancedChen.S1Unpaired.eventually_D12_lower_from_actual_unpaired_groups
  {c start u34 l5 l6 u7 u8 u9 u1011 rDensity rRealization : ℝ} (hDensity : 0 ≤ rDensity)
  (hRealization : 0 ≤ rRealization)
  (hCertifiedLedger :
    4 * (c + rDensity + rRealization) ≤ ImbalancedChen.S1Unpaired.signedEndpoint start u34 l5 l6 u7 u8 u9 u1011)
  (hstart :
    ImbalancedChen.S1Unpaired.LowerActual start fun N =>
      3 * ImbalancedChen.currentChenUpsilon1 N + ImbalancedChen.currentChenUpsilon2 N)
  (h34 :
    ImbalancedChen.S1Unpaired.UpperActual u34 fun N =>
      ImbalancedChen.currentChenUpsilon3 N + ImbalancedChen.currentChenUpsilon4 N)
  (h5 : ImbalancedChen.S1Unpaired.LowerActual l5 ImbalancedChen.currentChenUpsilon5)
  (h6 :
    ImbalancedChen.S1Unpaired.LowerActual l6 fun N =>
      ImbalancedChen.currentChenUpsilon6 N ImbalancedChen.S1Unpaired.emptyDeletion)
  (h7 : ImbalancedChen.S1Unpaired.UpperActual u7 ImbalancedChen.currentChenUpsilon7)
  (h8 : ImbalancedChen.S1Unpaired.UpperActual u8 ImbalancedChen.currentChenUpsilon8)
  (h9 : ImbalancedChen.S1Unpaired.UpperActual u9 ImbalancedChen.currentChenUpsilon9)
  (h1011 :
    ImbalancedChen.S1Unpaired.UpperActual u1011 fun N =>
      ImbalancedChen.currentChenUpsilon10 N +
        ImbalancedChen.currentChenUpsilon11 N ImbalancedChen.S1Unpaired.emptyDeletion)
  (ε : ℝ) :
  0 < ε →
    ∀ᶠ (N : ℕ) in Filter.atTop, Even N → (c - ε) * ImbalancedChen.singularNormalization N ≤ ↑(ImbalancedChen.D12 N)
'ImbalancedChen.S1Unpaired.eventually_D12_lower_from_actual_unpaired_groups' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

P5S1UnpairedEventualAssembly.olean 408256 195c48bcd26c8c1d99fce7fb0e3f921e7a8ee47c10a339fc1a540b5d5116acd4
        1.51 real         1.12 user         0.72 sys
          2767945728  maximum resident set size
                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
              219132  page reclaims
                   1  page faults
                   0  swaps
                   0  block input operations
                   0  block output operations
                   0  messages sent
                   0  messages received
                   0  signals received
                   0  voluntary context switches
               15011  involuntary context switches
         23409455294  instructions retired
          7552924607  cycles elapsed
           459988912  peak memory footprint
replaying ImbalancedChen.P5S1ActualMarkedCutoff
ImbalancedChen.P5S1ActualMarkedCutoff.card_sifted_eq_add_strip {N b : ℕ} {lo hi : ℝ} (h : lo ≤ hi) :
  (ImbalancedChen.chenSiftedQuotientPrimeSource N b lo).card =
    (ImbalancedChen.chenSiftedQuotientPrimeSource N b hi).card +
      (ImbalancedChen.P5S1ActualMarkedCutoff.leastPrimeStrip N b lo hi).card
'ImbalancedChen.P5S1ActualMarkedCutoff.card_sifted_eq_add_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ImbalancedChen.P5S1ActualMarkedCutoff.mul_mem_quotient_iff {N b r k : ℕ} (hb : 0 < b) (hr : 0 < r) :
  r * k ∈ ImbalancedChen.chenQuotientPrimeSource N b ↔ k ∈ ImbalancedChen.chenQuotientPrimeSource N (b * r)
'ImbalancedChen.P5S1ActualMarkedCutoff.mul_mem_quotient_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
ImbalancedChen.P5S1ActualMarkedCutoff.card_strip_eq_sum_children (N b : ℕ) (lo hi : ℝ) (hb : 0 < b) :
  (ImbalancedChen.P5S1ActualMarkedCutoff.leastPrimeStrip N b lo hi).card =
    ∑ r ∈ ImbalancedChen.P5S1ActualMarkedCutoff.primeBand N lo hi,
      (ImbalancedChen.chenSiftedQuotientPrimeSource N (b * r) ↑r).card
'ImbalancedChen.P5S1ActualMarkedCutoff.card_strip_eq_sum_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ImbalancedChen.P5S1ActualMarkedCutoff.marked_exact_buchstab_split.{u_1} {ι : Type u_1} (N : ℕ) (T : Finset ι)
  (B : ι → ℕ) (σ lo hi : ι → ℝ) (hb : ∀ t ∈ T, 0 < B t) (h : ∀ t ∈ T, lo t ≤ hi t) :
  ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B σ lo =
    ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B σ hi +
      ∑ t ∈ T,
        σ t *
          ∑ r ∈ ImbalancedChen.P5S1ActualMarkedCutoff.primeBand N (lo t) (hi t),
            ↑(ImbalancedChen.chenSiftedQuotientPrimeSource N (B t * r) ↑r).card
'ImbalancedChen.P5S1ActualMarkedCutoff.marked_exact_buchstab_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ImbalancedChen.P5S1ActualMarkedCutoff.marked_weak_cutoff_of_strict.{u_1} {ι : Type u_1} (N : ℕ) (T : Finset ι)
  (B : ι → ℕ) (σ lo lowerStrict target : ι → ℝ) (lowerBudget upperBudget stripFee : ℝ) (hσ : ∀ t ∈ T, 0 ≤ σ t)
  (hlo : ∀ t ∈ T, lo t ≤ target t) (hlower : ∀ t ∈ T, lowerStrict t ≤ target t)
  (hOrdinaryLower : lowerBudget ≤ ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B σ lowerStrict)
  (hOrdinaryUpper : ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B σ lo ≤ upperBudget)
  (hPositiveStrip : ImbalancedChen.P5S1ActualMarkedCutoff.markedStrip N T B σ lowerStrict target ≤ stripFee) :
  lowerBudget - stripFee ≤ ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B σ target ∧
    ImbalancedChen.P5S1ActualMarkedCutoff.markedCount N T B σ target ≤ upperBudget
'ImbalancedChen.P5S1ActualMarkedCutoff.marked_weak_cutoff_of_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
F079_fix.strict.log 777 2b934115b8489239c90307eb8b3bc3cd46d4efcd0d9b8309c76f13c3522fc511
F079_fix.stock.log 48 3dd4d2afb3b9f32c510b0419621cb74fb72ad5c33eb4be6fd595a88201adb1c4
F079_fix.axioms.log 2889 5c50c0ccc58b284a0210c781c746f52d7ab9d0b93cd448e6fc5c1f8ec124b5b6
P5S1ActualMarkedCutoff.olean 246016 6b2a646d1f9e738d7363190a831f59662e448ffded56f1666ddedccdacde4c69
VERIFIED_D12_AND_F079_WARM_FIX

```
