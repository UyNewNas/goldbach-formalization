# Native M4 receipt: actual two-start lower transport

2026-12-22 Beijing. Native ARM64 Lean 4.33.0-rc1 with pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1; 30 existing project modules reused, none rebuilt. First target-only task d30ba4bacca2448696db761263ec6351 had one real cast elaboration error (1.93 s). Exact fix 89e3e8da83f286ce25e05fa21372f80e59416937, source Git blob c1cd65a84aa566c5612f834845329a5d628e272e, SHA256 2afc1a175ab483bab3af1bad28d9457541bf5d95904ead7b60e081792cc86f07. Verified target-only task a01c83d638b947278f986c313da55551 succeeded, exit 0. No new numeric proof work.

Acceptance scope: five actual logical declarations compiled and independently stock-replayed with standard axioms only. The exact real receiver, primitive versus total AP correction and F075 rough cutoff direction are checked, with explicit physical source hypotheses and established PNT. The signed primitive PP input on the same actual rho and finite density bound/minorants/support are not yet instantiated here. This is the grouped lower consumer, not a completed proof of those analytic suppliers or S1.

## Actual output

```text
        1.87 real         1.56 user         0.75 sys
          2842165248  maximum resident set size
                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
              229954  page reclaims
                   0  page faults
                   0  swaps
                   0  block input operations
                   0  block output operations
                   0  messages sent
                   0  messages received
                   0  signals received
                   0  voluntary context switches
               21421  involuntary context switches
         30269628184  instructions retired
          9607789394  cycles elapsed
           493185464  peak memory footprint
replaying ImbalancedChen.S1ActualStartsWarm30
ImbalancedChen.S1WarmStarts.actual_AP_eq_primitive_plus_total_mean_sub (N q : ℕ) :
  ImbalancedChen.chenPrimeAPCount N N q - ImbalancedChen.chenCentrePrimeAPCount N N q =
    ImbalancedChen.finitePrimitiveDiscrepancy (ImbalancedChen.chenPrimePrefix N) (fun x => 1) N q +
        ↑(ImbalancedChen.chenPrimePrefix N).card / ↑q.totient -
      (ImbalancedChen.chenPrimeDivisorCount N q / ↑q.totient + ImbalancedChen.chenCentrePrimeAPCount N N q)
'ImbalancedChen.S1WarmStarts.actual_AP_eq_primitive_plus_total_mean_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ImbalancedChen.S1WarmStarts.sum_poly_eq_primitive_and_mean (W : ImbalancedChen.S1WarmStarts.PhysicalWeight) (N : ℕ) :
  ∑ n ∈ ImbalancedChen.chenPrimeReceiverSource N, W.poly n =
    ↑(ImbalancedChen.chenPrimePrefix N).card * W.density + W.pp N - W.correction N
'ImbalancedChen.S1WarmStarts.sum_poly_eq_primitive_and_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
ImbalancedChen.S1WarmStarts.receiver_rough_iff_original_deleted_prime_test {N n : ℕ} (z : ℝ)
  (hn : n ∈ ImbalancedChen.chenPrimeReceiverSource N) :
  ImbalancedChen.ChenPrimeRough z n ↔ ∀ (q : ℕ), Nat.Prime q ∧ ¬q ∣ N ∧ ↑q < z → ¬↑q ∣ ↑n
'ImbalancedChen.S1WarmStarts.receiver_rough_iff_original_deleted_prime_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ImbalancedChen.S1WarmStarts.eventually_correction_paid (eta : ℝ) (heta : 0 < eta) :
  ∀ᶠ (N : ℕ) in Filter.atTop,
    ∀ (W : ImbalancedChen.S1WarmStarts.PhysicalWeight) (Q : ℕ),
      ↑Q ≤ ↑N ^ (299 / 500) →
        W.active ⊆ Finset.Icc 1 Q →
          (∀ q ∈ W.active, |W.rho q| ≤ 1) → W.correction N ≤ eta * ImbalancedChen.singularNormalization N
'ImbalancedChen.S1WarmStarts.eventually_correction_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
ImbalancedChen.S1WarmStarts.eventually_grouped_start_lower {g : ℝ} (hg : 0 < g)
  (hPNT : ImbalancedChen.S1WarmStarts.PrimePrefixPNT) (hSource : ImbalancedChen.S1WarmStarts.ActualStartPhysicalInput g)
  (e : ℝ) :
  0 < e →
    ∀ᶠ (N : ℕ) in Filter.atTop,
      Even N →
        (g - e) * ImbalancedChen.singularNormalization N ≤
          3 * ImbalancedChen.currentChenUpsilon1 N + ImbalancedChen.currentChenUpsilon2 N
'ImbalancedChen.S1WarmStarts.eventually_grouped_start_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
S1ActualStartsWarm30-fix.strict.log 777 8e3822385eb5ccc22b6a7d477084f1892dba9a1ce2fdf232d847a3450f5e21a4
S1ActualStartsWarm30-fix.stock.log 46 14d87818c575673b48b41139b9745c4ee7397893979df8868dc7b8d4dd44f6fb
S1ActualStartsWarm30-fix.axioms.log 2437 20c81cea629d71139a839d46f32666e7647e05f6848cedec98026776c20a4fd7
S1ActualStartsWarm30.olean 728544 b6db494be1d26956f80bf29a2c03d9ad4b042bae0160469a005cf1403b819c9f
VERIFIED_S1_ACTUAL_STARTS_WARM30

```
