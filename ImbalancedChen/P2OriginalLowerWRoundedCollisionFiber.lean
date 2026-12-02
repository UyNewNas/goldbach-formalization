import ImbalancedChen.P2OriginalLowerWRoundedSignedTensor
import ImbalancedChen.P2OriginalLowerWRoundedTensorSupport
import ImbalancedChen.RoughSquareException

/-!
The exact complete-modulus fibres of the original rounded W tensor.
Source: coefficient-appendix.tex, `coef:tensor-identity` and
`coef:collision`, manuscript b09e5791235ea2249ebc100db9d728251b276efa.

The actual three group carriers and their signed weights are preserved.
Grouping the tensor by its complete positive integer costs at most the
square of the ordinary divisor count. The original external scalar is
kept outside that coefficient and outside the collision sum.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedCollisionFiber

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label cell «universe»)
open P2LowerFiniteCellBetaCompiler (rho)
open P5OriginalStartsCommonBetaCount (commonCap commonPresieve commonBetaLevel)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open P2OriginalLowerWRoundedAttachedRegroup (cellActiveSmall)
open P2OriginalLowerWRoundedSignedTensor (signedCarrierGroupCoefficient
  signedAttachedThirdCoefficient original_rounded_W_signed_coefficients
  original_rounded_W_signed_tensor signed_group_collision_has_rough_square)
open Part3.ActualWFineWordAdapter (flatten)
open Part3.ActualWThreeCapacityRun (wp)
open P2OriginalLowerWRoundedTensorSupport (actual_rounded_W_tensor_product_bound)

abbrev Triple := ℕ × ℕ × ℕ

def completeProduct (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

/-- The original two rough product carriers and the actual beta-attached
third carrier, before imposing global squarefreeness. -/
def triples (retain : List ℕ → Bool) (N : ℕ) (epsilon z tau A B C : ℝ)
    (d : ℕ) : Finset Triple :=
  let g := roundedWBins N tau A B C d
  let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
  let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
  let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
  let S := cellActiveSmall retain N epsilon z tau d
  let R₃ := (T₃.image List.prod).filter
    (fun u => u ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
  let U₃ := (S.product R₃).image (fun p : ℕ × ℕ => p.1 * p.2)
  (T₁.image List.prod).product ((T₂.image List.prod).product U₃)

/-- The exact separated signed coefficient of one original triple.
All rough and active-small masks remain in their original factors. -/
def tripleCoefficient (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d : ℕ) (t : Triple) : ℝ :=
  let g := roundedWBins N tau A B C d
  let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
  let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
  let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
  let S := cellActiveSmall retain N epsilon z tau d
  let R₃ := (T₃.image List.prod).filter
    (fun u => u ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
  signedCarrierGroupCoefficient N (commonCap N) (commonPresieve epsilon N) z
      T₁ g.left.length t.1 *
    signedCarrierGroupCoefficient N (commonCap N) (commonPresieve epsilon N) z
      T₂ g.middle.length t.2.1 *
    signedAttachedThirdCoefficient S R₃ T₃ g.right.length t.2.2

/-- The same total-rank normalization scalar as the proved physical
regrouping. It is not assumed to be bounded by one. -/
def scalar (N : ℕ) (tau A B C : ℝ) (d : ℕ) : ℝ :=
  let g := roundedWBins N tau A B C d
  (1 / (actualPrimeFineWordMultiplicity ((label N tau d).map Int.toNat) : ℝ)) *
    (g.left.length.factorial : ℝ) * (g.middle.length.factorial : ℝ) *
    (g.right.length.factorial : ℝ)

def moduli (retain : List ℕ → Bool) (N : ℕ) (epsilon z tau A B C : ℝ)
    (d : ℕ) : Finset ℕ :=
  (triples retain N epsilon z tau A B C d).image completeProduct

def fiber (retain : List ℕ → Bool) (N : ℕ) (epsilon z tau A B C : ℝ)
    (d q : ℕ) : Finset Triple :=
  (triples retain N epsilon z tau A B C d).filter (fun t => completeProduct t = q)

def groupedCoefficient (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d q : ℕ) : ℝ :=
  ∑ t ∈ fiber retain N epsilon z tau A B C d q,
    tripleCoefficient retain N epsilon z tau A B C d t

/-- The exact complete-modulus endpoint furnished by the original fine
slots and the original common beta level. No independent support licence
is introduced. -/
def endpointCap (N : ℕ) (epsilon tau A B C : ℝ) (d : ℕ) : ℕ :=
  let g := roundedWBins N tau A B C d
  let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
  Nat.floor (commonBetaLevel epsilon N * wp key g.left * wp key g.middle * wp key g.right)

/-- All original triples, including the nonsquarefree collision triples,
obey the same endpoint bound. -/
theorem completeProduct_le_endpointCap (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    {t : Triple} (ht : t ∈ triples retain N epsilon z tau A B C d) :
    completeProduct t ≤ endpointCap N epsilon tau A B C d := by
  rcases Finset.mem_product.mp ht with ⟨h1, h23⟩
  rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
  exact Nat.le_floor (actual_rounded_W_tensor_product_bound retain N epsilon z tau A B C
    hd h1 h2 h3)

/-- The finite grouped carrier is supported in the actual complete
endpoint, before applying any squarefree restriction. -/
theorem modulus_le_endpointCap (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    {q : ℕ} (hq : q ∈ moduli retain N epsilon z tau A B C d) :
    q ≤ endpointCap N epsilon tau A B C d := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
  exact completeProduct_le_endpointCap retain N epsilon z tau A B C hd ht

/-- Reindex the actual signed tensor by its complete integer product,
retaining every product-fibre multiplicity. -/
theorem sum_triples_eq_grouped (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d : ℕ) (H : ℕ → ℝ) :
    (∑ t ∈ triples retain N epsilon z tau A B C d,
      tripleCoefficient retain N epsilon z tau A B C d t * H (completeProduct t)) =
      ∑ q ∈ moduli retain N epsilon z tau A B C d,
        groupedCoefficient retain N epsilon z tau A B C d q * H q := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := triples retain N epsilon z tau A B C d)
    (t := moduli retain N epsilon z tau A B C d)
    (fun t ht => Finset.mem_image_of_mem completeProduct ht)
    (fun t => tripleCoefficient retain N epsilon z tau A B C d t * H (completeProduct t))]
  apply Finset.sum_congr rfl
  intro q _
  unfold groupedCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(Finset.mem_filter.mp ht).2]

/-- The already-proved physical W cell is the grouped signed tensor
minus its exact grouped nonsquarefree correction, with the same scalar. -/
theorem original_rounded_W_grouped_signed_tensor
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (H : ℕ → ℝ) :
    (∑ s ∈ actualSmallRosserSupport N (commonCap N) (commonPresieve epsilon N),
      ∑ r ∈ cell N (commonCap N) (commonPresieve epsilon N) z tau d,
        rho retain N (commonCap N) (commonPresieve epsilon N) z tau
          (commonBetaLevel epsilon N) (s * r) * H (s * r)) =
      scalar N tau A B C d *
        (∑ q ∈ moduli retain N epsilon z tau A B C d,
          groupedCoefficient retain N epsilon z tau A B C d q * H q) -
      scalar N tau A B C d *
        (∑ q ∈ moduli retain N epsilon z tau A B C d,
          if Squarefree q then 0
          else groupedCoefficient retain N epsilon z tau A B C d q * H q) := by
  have hphysical := original_rounded_W_signed_tensor retain hN epsilon z tau A B C
    htau hd hperm H
  have hbad :
      (∑ q ∈ moduli retain N epsilon z tau A B C d,
        if Squarefree q then 0
        else groupedCoefficient retain N epsilon z tau A B C d q * H q) =
      ∑ q ∈ moduli retain N epsilon z tau A B C d,
        groupedCoefficient retain N epsilon z tau A B C d q *
          (if Squarefree q then 0 else H q) := by
    simp only [mul_ite, mul_zero]
  rw [hbad, ← sum_triples_eq_grouped retain N epsilon z tau A B C d H,
    ← sum_triples_eq_grouped retain N epsilon z tau A B C d
      (fun q => if Squarefree q then 0 else H q)]
  simpa only [triples, tripleCoefficient, scalar, completeProduct,
    Finset.product_eq_sprod, Finset.sum_product, Finset.mul_sum,
    mul_ite, mul_zero, mul_assoc] using hphysical

private theorem signed_factor_nonzero_pos {n : ℕ} {v : ℝ}
    (h : (ArithmeticFunction.moebius n : ℝ) * v ≠ 0) : 0 < n := by
  have hmu : ArithmeticFunction.moebius n ≠ 0 := by
    intro hz
    exact h (by simp only [hz, Int.cast_zero, zero_mul])
  exact Nat.pos_of_ne_zero (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu).ne_zero

private theorem tripleCoefficient_nonzero_positive (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d : ℕ) {t : Triple}
    (h : tripleCoefficient retain N epsilon z tau A B C d t ≠ 0) :
    0 < completeProduct t := by
  dsimp only [tripleCoefficient] at h
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
  exact Nat.mul_pos (Nat.mul_pos (signed_factor_nonzero_pos h1)
    (signed_factor_nonzero_pos h2)) (signed_factor_nonzero_pos h3)

private theorem grouped_nonzero_witness (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d q : ℕ)
    (h : groupedCoefficient retain N epsilon z tau A B C d q ≠ 0) :
    ∃ t ∈ fiber retain N epsilon z tau A B C d q,
      tripleCoefficient retain N epsilon z tau A B C d t ≠ 0 := by
  by_contra hnone
  apply h
  unfold groupedCoefficient
  apply Finset.sum_eq_zero
  intro t ht
  by_contra htne
  exact hnone ⟨t, ht, htne⟩

/-- A nonzero grouped coefficient has a positive complete modulus;
the ordinary divisor function is never evaluated at zero in payment. -/
theorem grouped_nonzero_positive (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d q : ℕ)
    (h : groupedCoefficient retain N epsilon z tau A B C d q ≠ 0) : 0 < q := by
  obtain ⟨t, ht, hn⟩ := grouped_nonzero_witness retain N epsilon z tau A B C d q h
  have hp := tripleCoefficient_nonzero_positive retain N epsilon z tau A B C d hn
  rwa [(Finset.mem_filter.mp ht).2] at hp

private theorem card_fiber_le_divisor_square (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d q : ℕ) (hq : 0 < q) :
    (fiber retain N epsilon z tau A B C d q).card ≤ q.divisors.card ^ 2 := by
  calc
    _ ≤ (q.divisors.product q.divisors).card := by
      apply Finset.card_le_card_of_injOn (fun t : Triple => (t.1, t.2.1))
      · intro t ht
        have htq := (Finset.mem_filter.mp ht).2
        change t.1 * t.2.1 * t.2.2 = q at htq
        apply Finset.mem_product.mpr
        constructor
        · apply Nat.mem_divisors.mpr
          refine ⟨?_, hq.ne'⟩
          rw [← htq]
          exact (dvd_mul_right t.1 t.2.1).trans (dvd_mul_right (t.1 * t.2.1) t.2.2)
        · apply Nat.mem_divisors.mpr
          refine ⟨?_, hq.ne'⟩
          rw [← htq]
          exact (dvd_mul_left t.2.1 t.1).trans (dvd_mul_right (t.1 * t.2.1) t.2.2)
      · intro t ht u hu heq
        have htq := (Finset.mem_filter.mp ht).2
        have huq := (Finset.mem_filter.mp hu).2
        change t.1 * t.2.1 * t.2.2 = q at htq
        change u.1 * u.2.1 * u.2.2 = q at huq
        change (t.1, t.2.1) = (u.1, u.2.1) at heq
        have hfirst : t.1 = u.1 := congrArg (fun p : ℕ × ℕ => p.1) heq
        have hsecond : t.2.1 = u.2.1 := congrArg (fun p : ℕ × ℕ => p.2) heq
        have hab : 0 < t.1 * t.2.1 := by
          apply Nat.pos_of_ne_zero
          intro hz
          rw [hz, zero_mul] at htq
          omega
        have hthird : t.2.2 = u.2.2 := by
          apply Nat.eq_of_mul_eq_mul_left hab
          calc
            t.1 * t.2.1 * t.2.2 = q := htq
            _ = u.1 * u.2.1 * u.2.2 := huq.symm
            _ = t.1 * t.2.1 * u.2.2 := by rw [hfirst, hsecond]
        exact Prod.ext hfirst (Prod.ext hsecond hthird)
    _ = q.divisors.card ^ 2 := by
      rw [Finset.product_eq_sprod, Finset.card_product, pow_two]

private theorem tripleCoefficient_abs_le_one
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (t : Triple) : |tripleCoefficient retain N epsilon z tau A B C d t| ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := original_rounded_W_signed_coefficients retain hN epsilon z tau A B C
    htau hd hperm
  dsimp only [tripleCoefficient]
  rw [abs_mul, abs_mul]
  have h12 := mul_le_mul (h1 t.1).1 (h2 t.2.1).1 (abs_nonneg _) zero_le_one
  have h123 := mul_le_mul h12 (h3 t.2.2).1 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 1 * 1)
  simpa only [one_mul] using h123

/-- Grouping the genuine three one-bounded signed factors costs at most
tau(q)^2. This counts complete factor triples, without a beta l1 loss. -/
theorem groupedCoefficient_abs_le_divisor_square
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (q : ℕ) :
    |groupedCoefficient retain N epsilon z tau A B C d q| ≤ (q.divisors.card : ℝ) ^ 2 := by
  by_cases hz : groupedCoefficient retain N epsilon z tau A B C d q = 0
  · rw [hz, abs_zero]
    positivity
  · have hq := grouped_nonzero_positive retain N epsilon z tau A B C d q hz
    have hcard := card_fiber_le_divisor_square retain N epsilon z tau A B C d q hq
    calc
      _ ≤ ∑ t ∈ fiber retain N epsilon z tau A B C d q,
          |tripleCoefficient retain N epsilon z tau A B C d t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ fiber retain N epsilon z tau A B C d q, (1 : ℝ) :=
        Finset.sum_le_sum (fun t _ =>
          tripleCoefficient_abs_le_one retain hN epsilon z tau A B C htau hd hperm t)
      _ = ((fiber retain N epsilon z tau A B C d q).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hcard

/-- Cancellation within a product fibre cannot create a new bad modulus:
every nonzero nonsquarefree grouped term has the original rough square. -/
theorem grouped_nonsquarefree_has_rough_square (retain : List ℕ → Bool) (N : ℕ)
    (epsilon z tau A B C : ℝ) (d q : ℕ)
    (hn : groupedCoefficient retain N epsilon z tau A B C d q ≠ 0)
    (hsf : ¬ Squarefree q) :
    0 < q ∧ ∃ p : ℕ, Nat.Prime p ∧ commonPresieve epsilon N ≤ (p : ℝ) ∧ p ^ 2 ∣ q := by
  obtain ⟨t, ht, htne⟩ := grouped_nonzero_witness retain N epsilon z tau A B C d q hn
  have htq := (Finset.mem_filter.mp ht).2
  change t.1 * t.2.1 * t.2.2 = q at htq
  dsimp only [tripleCoefficient] at htne
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp htne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
  have hbad : ¬ Squarefree (t.1 * t.2.1 * t.2.2) := by rwa [htq]
  obtain ⟨p, hp, hw, hp2⟩ := signed_group_collision_has_rough_square
    N (commonCap N) (commonPresieve epsilon N) z _ _ _ _ _ _ _ _ h1 h2 h3 hbad
  refine ⟨grouped_nonzero_positive retain N epsilon z tau A B C d q hn, p, hp, hw, ?_⟩
  rwa [htq] at hp2

/-- The actual nonzero collision support lies in the existing rough-square
exception set, at its exact complete-product endpoint. -/
theorem grouped_nonsquarefree_mem_roughSquareExceptions
    (retain : List ℕ → Bool) (N : ℕ) (epsilon z tau A B C : ℝ) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z) (q : ℕ)
    (hn : groupedCoefficient retain N epsilon z tau A B C d q ≠ 0)
    (hsf : ¬ Squarefree q) :
    q ∈ roughSquareExceptions (endpointCap N epsilon tau A B C d)
      (commonPresieve epsilon N) := by
  obtain ⟨hqpos, p, hp, hw, hp2⟩ :=
    grouped_nonsquarefree_has_rough_square retain N epsilon z tau A B C d q hn hsf
  obtain ⟨t, ht, _⟩ := grouped_nonzero_witness retain N epsilon z tau A B C d q hn
  have hcap := completeProduct_le_endpointCap retain N epsilon z tau A B C hd
    (Finset.mem_filter.mp ht).1
  rw [(Finset.mem_filter.mp ht).2] at hcap
  exact mem_roughSquareExceptions.mpr ⟨hqpos, hcap, p, hp, hw, hp2⟩

/-- The exact grouped correction is controlled by the existing rough-square
carrier with only the genuine three-factor fibre multiplicity tau(q)^2.
This estimate is ready for the original progression-and-density invoice. -/
theorem grouped_collision_abs_le_roughSquare_sum
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (H : ℕ → ℝ) :
    |∑ q ∈ moduli retain N epsilon z tau A B C d,
      if Squarefree q then 0
      else groupedCoefficient retain N epsilon z tau A B C d q * H q| ≤
    ∑ q ∈ roughSquareExceptions (endpointCap N epsilon tau A B C d)
      (commonPresieve epsilon N), (q.divisors.card : ℝ) ^ 2 * |H q| := by
  let Q := (moduli retain N epsilon z tau A B C d).filter
    (fun q => ¬ Squarefree q ∧ groupedCoefficient retain N epsilon z tau A B C d q ≠ 0)
  have heq :
      (∑ q ∈ moduli retain N epsilon z tau A B C d,
        if Squarefree q then 0
        else groupedCoefficient retain N epsilon z tau A B C d q * H q) =
      ∑ q ∈ Q, groupedCoefficient retain N epsilon z tau A B C d q * H q := by
    simp only [Q, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hs : Squarefree q
    · simp [hs]
    · by_cases hz : groupedCoefficient retain N epsilon z tau A B C d q = 0 <;>
        simp [hs, hz]
  have hsub : Q ⊆ roughSquareExceptions (endpointCap N epsilon tau A B C d)
      (commonPresieve epsilon N) := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    exact grouped_nonsquarefree_mem_roughSquareExceptions retain N epsilon z tau A B C
      hd q hq'.2 hq'.1
  rw [heq]
  calc
    _ ≤ ∑ q ∈ Q, |groupedCoefficient retain N epsilon z tau A B C d q * H q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Q, (q.divisors.card : ℝ) ^ 2 * |H q| := by
      apply Finset.sum_le_sum
      intro q _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (groupedCoefficient_abs_le_divisor_square retain hN epsilon z tau A B C
          htau hd hperm q) (abs_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- Complete collision estimate with the exact original physical cell on
the left and the full normalization scalar retained on the right. -/
theorem original_rounded_W_tensor_collision_bound
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (H : ℕ → ℝ) :
    |(∑ s ∈ actualSmallRosserSupport N (commonCap N) (commonPresieve epsilon N),
        ∑ r ∈ cell N (commonCap N) (commonPresieve epsilon N) z tau d,
          rho retain N (commonCap N) (commonPresieve epsilon N) z tau
            (commonBetaLevel epsilon N) (s * r) * H (s * r)) -
      scalar N tau A B C d *
        (∑ q ∈ moduli retain N epsilon z tau A B C d,
          groupedCoefficient retain N epsilon z tau A B C d q * H q)| ≤
      |scalar N tau A B C d| *
        (∑ q ∈ roughSquareExceptions (endpointCap N epsilon tau A B C d)
          (commonPresieve epsilon N), (q.divisors.card : ℝ) ^ 2 * |H q|) := by
  rw [original_rounded_W_grouped_signed_tensor retain hN epsilon z tau A B C
    htau hd hperm H]
  have hcancel (x y : ℝ) : x - y - x = -y := by ring
  rw [hcancel, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (grouped_collision_abs_le_roughSquare_sum retain hN epsilon z tau A B C
      htau hd hperm H) (abs_nonneg _)

end

end ImbalancedChen.P2OriginalLowerWRoundedCollisionFiber
