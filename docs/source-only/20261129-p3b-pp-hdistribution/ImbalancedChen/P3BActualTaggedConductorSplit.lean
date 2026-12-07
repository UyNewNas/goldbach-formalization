import ImbalancedChen.P3BActualTaggedLowConductor

/-! Exact conductor partition of the existing unpaid tagged Medium error.
The high part is the explicit high-conductor character sum, on the same
physical moduli, owner bank, coefficient and both original cuts. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open private bdh_orthogonal from ImbalancedChen.P3BM001BDHCharacters

/-- The complementary nonprincipal characters at the original level.
No new discrepancy or analytic estimate is assumed. -/
def highDiscrepancy (R N : ℕ) (d : MediumAtom) (q : ℕ) : ℂ :=
  (∑ chi ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
      (fun chi => R < chi.conductor),
    chi (N : ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q chi *
      bdhAmplitude d.betaCarrier d.beta 1 q chi) / (q.totient : ℂ)

private theorem discrepancy_eq_nonprincipal_characters
    (N : ℕ) (d : MediumAtom) (q : ℕ) (hq : 0 < q)
    (hcop : N.Coprime q) (hResidue : d.residue = (N : ℤ)) :
    d.discrepancy q =
      (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        chi (N : ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q chi *
          bdhAmplitude d.betaCarrier d.beta 1 q chi) / (q.totient : ℂ) := by
  let C := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hphi : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hNunit : IsUnit (N : ZMod q) := (ZMod.isUnit_iff_coprime N q).mpr hcop
  have hKernel (x : ℕ) :
      finiteProductKernel q N x =
        (∑ chi ∈ C, chi (N : ZMod q) * star (chi (x : ZMod q))) /
          (q.totient : ℂ) := by
    let g (chi : DirichletCharacter ℂ q) :=
      star (chi (x : ZMod q)) * chi (N : ZMod q)
    have hcond :
        (x.Coprime q ∧ N.Coprime q ∧ Nat.ModEq q x N) ↔ Nat.ModEq q x N := by
      constructor
      · exact fun h => h.2.2
      · intro hx
        refine ⟨?_, hcop, hx⟩
        rw [Nat.coprime_iff_gcd_eq_one, hx.gcd_eq]
        exact hcop
    have hall : (∑ chi : DirichletCharacter ℂ q, g chi) =
        if Nat.ModEq q x N then (q.totient : ℂ) else 0 := by
      simpa only [g, hcond] using (bdh_orthogonal hq x N)
    have hone : g 1 = if x.Coprime q then (1 : ℂ) else 0 := by
      dsimp only [g]
      rw [MulChar.one_apply hNunit, mul_one]
      by_cases hx : x.Coprime q
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime x q).mpr hx),
          star_one, if_pos hx]
      · have hxunit : ¬ IsUnit (x : ZMod q) :=
          fun h => hx ((ZMod.isUnit_iff_coprime x q).mp h)
        rw [MulChar.map_nonunit _ hxunit, star_zero, if_neg hx]
    have herase : (∑ chi ∈ C, g chi) =
        (if Nat.ModEq q x N then (q.totient : ℂ) else 0) -
          (if x.Coprime q then (1 : ℂ) else 0) := by
      have h := sum_erase_add (univ : Finset (DirichletCharacter ℂ q)) g (mem_univ 1)
      rw [hall, hone] at h
      exact eq_sub_of_add_eq h
    have horient :
        (∑ chi ∈ C, chi (N : ZMod q) * star (chi (x : ZMod q))) =
          ∑ chi ∈ C, g chi := by
      apply sum_congr rfl
      intro chi _
      exact mul_comm _ _
    rw [horient, herase, sub_div]
    have hcount :
        (if Nat.ModEq q x N then (q.totient : ℂ) else 0) / (q.totient : ℂ) =
          if Nat.ModEq q x N then (1 : ℂ) else 0 := by
      split_ifs <;> simp [hphi]
    rw [hcount]
    rfl
  rw [P3BActualMediumKernel.discrepancy_eq_finiteProductKernel d N q hResidue]
  simp_rw [hKernel]
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  unfold bdhAmplitude
  simp only [mul_sum, sum_mul]
  calc
    _ = ∑ n ∈ d.alphaCarrier, ∑ chi ∈ C, ∑ m ∈ d.betaCarrier,
        d.alpha n * d.beta m *
          (chi (N : ZMod q) * star (chi ((n*m : ℕ) : ZMod q))) :=
      sum_congr rfl fun n _ => sum_comm
    _ = ∑ chi ∈ C, ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier,
        d.alpha n * d.beta m *
          (chi (N : ZMod q) * star (chi ((n*m : ℕ) : ZMod q))) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro chi _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro m _
      rw [if_pos (by simp : Nat.Coprime n 1),
        if_pos (by simp : Nat.Coprime m 1), Nat.cast_mul, map_mul, star_mul]
      ring

/-- The original residue-bound discrepancy, with its exact primitive mean,
is partitioned into the already estimated low part and explicit high part. -/
theorem discrepancy_eq_low_add_high
    (R N : ℕ) (d : MediumAtom) (q : ℕ) (hq : 0 < q)
    (hcop : N.Coprime q) (hResidue : d.residue = (N : ℤ)) :
    d.discrepancy q = lowDiscrepancy R N d q + highDiscrepancy R N d q := by
  rw [discrepancy_eq_nonprincipal_characters N d q hq hcop hResidue]
  unfold lowDiscrepancy highDiscrepancy
  rw [← add_div]
  congr 1
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not
      ((univ : Finset (DirichletCharacter ℂ q)).erase 1)
      (fun chi => chi.conductor ≤ R)
      (fun chi => chi (N : ZMod q) *
        bdhAmplitude d.alphaCarrier d.alpha 1 q chi *
        bdhAmplitude d.betaCarrier d.beta 1 q chi)).symm

open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale

/-- The high-conductor projection of the same unpaid cell. -/
def highCellError (R N cap : ℕ) (w z tau L ζ : ℝ) (tag : ℕ → List Bool)
    (key : Key) (d : MediumAtom) : ℂ :=
  ∑ a ∈ actualSmallRosserSupport N cap w,
    ∑ q ∈ «universe» N cap w z with label tag N tau q = key,
      signedSmall N cap w L (word key).length a *
        (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
          then highDiscrepancy R N d (a*q) else 0)

/-- The actual high-conductor remainder keeps the original owner bank,
physical eligibility exclusions and mode scalar. -/
def modeHighRemainder {K : ℕ} {b trim width ζ : ℝ} (R : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      highCellError R s.N cap w z tau L ζ tag key d

private theorem regularCellError_eq_low_add_high
    (R N cap : ℕ) (w z tau L ζ : ℝ) (tag : ℕ → List Bool)
    (key : Key) (d : MediumAtom) (hResidue : d.residue = (N : ℤ)) :
    regularCellError N cap w z tau L ζ tag key d =
      lowCellError R N cap w z tau L ζ tag key d +
        highCellError R N cap w z tau L ζ tag key d := by
  unfold regularCellError lowCellError highCellError
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hPhys : a*q ∈ P4AUpperTaggedBetaAttachment.support N cap w z := by
    change a*q ∈ smallRoughModuli
      (actualSmallRosserSupport N cap w) («universe» N cap w z)
    exact mem_image.mpr ⟨(a,q), mem_product.mpr ⟨ha, (mem_filter.mp hq).1⟩, rfl⟩
  have hp : 0 < a*q := Nat.pos_of_ne_zero
    (P4AUpperTaggedBetaAttachment.support_squarefree N cap w z hPhys).ne_zero
  have hc : N.Coprime (a*q) :=
    (P4AUpperTaggedBetaAttachment.support_coprime_target N cap w z hPhys).symm
  by_cases hcut :
      (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
  · simp only [if_pos hcut]
    rw [discrepancy_eq_low_add_high R N d (a*q) hp hc hResidue, mul_add]
  · simp only [if_neg hcut, mul_zero, add_zero]

/-- Exact partition of the same F043 remainder consumed by the existing
smooth PP theorem. All physical positivity, coprimality and residue
identities are discharged from the original attached support and owner. -/
theorem modeRemainder_eq_low_add_high
    {K : ℕ} {b trim width ζ : ℝ} (R : ℕ) (s : Row K b trim width ζ)
    (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    modeRemainder s cap w z tau L keep tag =
      modeLowRemainder R s cap w z tau L keep tag +
        modeHighRemainder R s cap w z tau L keep tag := by
  unfold modeRemainder modeLowRemainder modeHighRemainder
  rw [← mul_add, ← sum_add_distrib]
  apply congrArg (fun c : ℂ => s.modeScalar * c)
  apply sum_congr rfl
  intro owner _
  dsimp only
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro key _
  exact regularCellError_eq_low_add_high R s.N cap w z tau L ζ tag key
    (s.ownerAtom owner) rfl

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
