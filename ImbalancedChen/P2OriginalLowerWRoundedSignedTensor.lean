import ImbalancedChen.P2OriginalLowerWMediumCoefficients

/-!
The actual rounded W cell as a separated signed tensor, with its exact
global squarefree correction. Source: coefficient-appendix.tex,
`coef:tensor-identity` and `coef:collision`, frozen manuscript
b09e5791235ea2249ebc100db9d728251b276efa.

The three original carrier cutoffs, the active small-beta mask, and the
literal multiplicity scalar are retained. Moving each factor's Mobius
sign into its own coefficient separates the tensor. The physical sum
is this tensor minus the terms whose complete modulus is not squarefree.
Every active correction has a squared prime at the original rough cutoff.
An analytic bound for that correction and the original W selector
admission are separate obligations.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedSignedTensor

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label cell «universe» universe_squarefree universe_rough)
open P2LowerFiniteCellBetaCompiler (rho)
open P5OriginalStartsCommonBetaCount (commonCap commonPresieve commonBetaLevel)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open P2OriginalLowerWRoundedCarrierRegroup (carrierGroupCoefficient)
open P2OriginalLowerWRoundedAttachedRegroup (cellActiveSmall attachedThirdCoefficient
  carrier_group_coefficient_one_bound original_rounded_W_all_smalls_regroup)
open P2OriginalLowerWMediumCoefficients (carrier_group_nonzero_coprime_target
  attached_W_group_nonzero_coprime_target)
open Part3.ActualWFineWordAdapter (flatten)

/-- The first two weights keep the original rough-carrier mask and place
their own Mobius sign in that same one-variable coefficient. -/
def signedCarrierGroupCoefficient (N cap : ℕ) (w z : ℝ)
    (T : Finset (List ℕ)) (rank n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * carrierGroupCoefficient N cap w z T rank n

/-- The third weight keeps the original active small/rough product fibre.
Its sign includes the actual attached small factor. -/
def signedAttachedThirdCoefficient (active rough : Finset ℕ)
    (T : Finset (List ℕ)) (rank n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * attachedThirdCoefficient active rough T rank n

private theorem abs_moebius_mul_le_one (n : ℕ) (v : ℝ) (hv : |v| ≤ 1) :
    |(ArithmeticFunction.moebius n : ℝ) * v| ≤ 1 := by
  have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul hmu hv (abs_nonneg v) zero_le_one

private theorem moebius_three_of_squarefree {a b c : ℕ}
    (h : Squarefree (a * b * c)) :
    (ArithmeticFunction.moebius (a * b * c) : ℝ) =
      (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) *
        (ArithmeticFunction.moebius c : ℝ) := by
  have hab := Nat.coprime_of_squarefree_mul h.of_mul_left
  have habc := Nat.coprime_of_squarefree_mul h
  have hm : ArithmeticFunction.moebius (a * b * c) =
      ArithmeticFunction.moebius a * ArithmeticFunction.moebius b *
        ArithmeticFunction.moebius c := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime habc,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab]
  exact_mod_cast hm

/-- All three actual signed W factors remain one-bounded and target
coprime on nonzero support. The active beta mask is the one read from
the same rounded cell in the original physical coefficient. -/
theorem original_rounded_W_signed_coefficients
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat)) :
    let g := roundedWBins N tau A B C d
    let w := commonPresieve epsilon N
    let cap := commonCap N
    let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
    let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
    let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
    let S := cellActiveSmall retain N epsilon z tau d
    let R₃ := (T₃.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
    let Γ₁ := signedCarrierGroupCoefficient N cap w z T₁ g.left.length
    let Γ₂ := signedCarrierGroupCoefficient N cap w z T₂ g.middle.length
    let Γ₃ := signedAttachedThirdCoefficient S R₃ T₃ g.right.length
    (∀ n, |Γ₁ n| ≤ 1 ∧ (Γ₁ n ≠ 0 → n.Coprime N)) ∧
      (∀ n, |Γ₂ n| ≤ 1 ∧ (Γ₂ n ≠ 0 → n.Coprime N)) ∧
      (∀ n, |Γ₃ n| ≤ 1 ∧ (Γ₃ n ≠ 0 → n.Coprime N)) := by
  dsimp only
  have hthird := (original_rounded_W_all_smalls_regroup retain hN epsilon z tau A B C
    htau hd hperm (fun _ => 0)).1
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨abs_moebius_mul_le_one n _
      (carrier_group_coefficient_one_bound N (commonCap N) (commonPresieve epsilon N) z tau
        (roundedWBins N tau A B C d).left n), ?_⟩
    intro hn
    apply carrier_group_nonzero_coprime_target N (commonCap N) (commonPresieve epsilon N) z
      (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) (roundedWBins N tau A B C d).left)
      (roundedWBins N tau A B C d).left.length
    intro hz
    exact hn (by simp only [signedCarrierGroupCoefficient, hz, mul_zero])
  · intro n
    refine ⟨abs_moebius_mul_le_one n _
      (carrier_group_coefficient_one_bound N (commonCap N) (commonPresieve epsilon N) z tau
        (roundedWBins N tau A B C d).middle n), ?_⟩
    intro hn
    apply carrier_group_nonzero_coprime_target N (commonCap N) (commonPresieve epsilon N) z
      (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) (roundedWBins N tau A B C d).middle)
      (roundedWBins N tau A B C d).middle.length
    intro hz
    exact hn (by simp only [signedCarrierGroupCoefficient, hz, mul_zero])
  · intro n
    refine ⟨abs_moebius_mul_le_one n _ (hthird n), ?_⟩
    intro hn
    apply attached_W_group_nonzero_coprime_target retain N d epsilon z tau
      (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) (roundedWBins N tau A B C d).right)
      (roundedWBins N tau A B C d).right.length
    intro hz
    exact hn (by simp only [signedAttachedThirdCoefficient, hz, mul_zero])

/-- Exact separated tensor minus the nonsquarefree terms for the same
actual rounded W cell. All hypotheses are those of the existing physical
regrouping; no factorwise coprimality or analytic estimate is assumed. -/
theorem original_rounded_W_signed_tensor
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {d : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (H : ℕ → ℝ) :
    let g := roundedWBins N tau A B C d
    let word := (label N tau d).map Int.toNat
    let w := commonPresieve epsilon N
    let cap := commonCap N
    let F := cell N cap w z tau d
    let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
    let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
    let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
    let S := cellActiveSmall retain N epsilon z tau d
    let R₃ := (T₃.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
    let U₃ := (S.product R₃).image (fun p : ℕ × ℕ => p.1 * p.2)
    let Γ₁ := signedCarrierGroupCoefficient N cap w z T₁ g.left.length
    let Γ₂ := signedCarrierGroupCoefficient N cap w z T₂ g.middle.length
    let Γ₃ := signedAttachedThirdCoefficient S R₃ T₃ g.right.length
    let scalar : ℝ := (1 / (actualPrimeFineWordMultiplicity word : ℝ)) *
      (g.left.length.factorial : ℝ) * (g.middle.length.factorial : ℝ) * (g.right.length.factorial : ℝ)
    (∑ s ∈ actualSmallRosserSupport N cap w, ∑ r ∈ F,
      rho retain N cap w z tau (commonBetaLevel epsilon N) (s * r) * H (s * r)) =
      (∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ c ∈ U₃,
        scalar * Γ₁ a * Γ₂ b * Γ₃ c * H (a * b * c)) -
      (∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ c ∈ U₃,
        if Squarefree (a * b * c) then 0
        else scalar * Γ₁ a * Γ₂ b * Γ₃ c * H (a * b * c)) := by
  dsimp only
  have hregroup := (original_rounded_W_all_smalls_regroup retain hN epsilon z tau A B C
    htau hd hperm H).2
  rw [hregroup, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hsf : Squarefree (a * b * c)
  · rw [if_pos hsf, sub_zero, moebius_three_of_squarefree hsf]
    unfold signedCarrierGroupCoefficient signedAttachedThirdCoefficient
    ring
  · rw [if_neg hsf, sub_self, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp only [Int.cast_zero, zero_mul, mul_zero]

/-- Every active nonsquarefree term of these signed factors contains an
original rough prime square. Small primes attached only to the third
group cannot be the source of this collision. -/
theorem signed_group_collision_has_rough_square
    (N cap : ℕ) (w z : ℝ) (T₁ T₂ T₃ : Finset (List ℕ))
    (r₁ r₂ r₃ : ℕ) (active rough : Finset ℕ) {a b c : ℕ}
    (ha : signedCarrierGroupCoefficient N cap w z T₁ r₁ a ≠ 0)
    (hb : signedCarrierGroupCoefficient N cap w z T₂ r₂ b ≠ 0)
    (hc : signedAttachedThirdCoefficient active rough T₃ r₃ c ≠ 0)
    (hbad : ¬ Squarefree (a * b * c)) :
    ∃ p : ℕ, Nat.Prime p ∧ w ≤ (p : ℝ) ∧ p ^ 2 ∣ a * b * c := by
  have hda : a ∈ «universe» N cap w z := by
    by_contra h
    exact ha (by simp [signedCarrierGroupCoefficient, carrierGroupCoefficient, h])
  have hdb : b ∈ «universe» N cap w z := by
    by_contra h
    exact hb (by simp [signedCarrierGroupCoefficient, carrierGroupCoefficient, h])
  have hsa := universe_squarefree N cap w z hda
  have hsb := universe_squarefree N cap w z hdb
  have hra := universe_rough N cap w z hda
  have hrb := universe_rough N cap w z hdb
  have hmc : ArithmeticFunction.moebius c ≠ 0 := by
    intro hz
    exact hc (by simp only [signedAttachedThirdCoefficient, hz, Int.cast_zero, zero_mul])
  have hsc := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmc
  have hcut_a (p : ℕ) (hp : Nat.Prime p) (hpa : p ∣ a) : w ≤ (p : ℝ) :=
    hra.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpa, hra.1⟩)
  have hcut_b (p : ℕ) (hp : Nat.Prime p) (hpb : p ∣ b) : w ≤ (p : ℝ) :=
    hrb.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpb, hrb.1⟩)
  by_cases hab : a.Coprime b
  · have habc : ¬ (a * b).Coprime c := by
      intro h
      exact hbad ((Nat.squarefree_mul h).mpr ⟨(Nat.squarefree_mul hab).mpr ⟨hsa, hsb⟩, hsc⟩)
    obtain ⟨p, hp, hpab, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp habc
    refine ⟨p, hp, ?_, ?_⟩
    · rcases hp.dvd_mul.mp hpab with hpa | hpb
      · exact hcut_a p hp hpa
      · exact hcut_b p hp hpb
    · simpa only [pow_two] using mul_dvd_mul hpab hpc
  · obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
    refine ⟨p, hp, hcut_a p hp hpa, ?_⟩
    simpa only [pow_two] using
      (mul_dvd_mul hpa hpb).trans (dvd_mul_right (a * b) c)

end

end ImbalancedChen.P2OriginalLowerWRoundedSignedTensor
