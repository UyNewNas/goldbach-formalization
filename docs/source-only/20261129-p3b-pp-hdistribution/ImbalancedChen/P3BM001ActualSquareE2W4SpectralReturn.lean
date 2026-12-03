import ImbalancedChen.P3BM001ActualSquareE2W4PacketMass
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonDyadic
import ImbalancedChen.Part3SpectralReturn25

/-! F041: apply the manuscript's (24) to (25) return comparison to the
literal signed nonzero Poisson block. The analytic (24) estimate remains
an explicit premise; the zero-frequency allowance is kept separately.
No new spectral theorem is asserted. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier
open scoped BigOperators
open SpectralReturn25

theorem f041ActualBeta_signedPoissonBlock_return_of_eq24
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z eta K : ℝ) (j : ℕ)
    (negativeU negativeM : Bool)
    (ha : a.residue ≠ 0) (hY : 0 < Y) (hZ : 0 < Z)
    (hx : 1 ≤ a.scale) (heta : 0 ≤ eta) (hK : 0 ≤ K)
    (hj : (commonBlock (f041CommonPoissonCutoff
      ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2.1) (a.scale ^ eta)) j).Nonempty) :
    let A : ℝ := a.residue.natAbs
    let D : ℝ := 2 ^ p.1
    let C : ℝ := 2 ^ p.2.1
    let P : ℝ := 2 ^ j
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let I := f041CoprimePacketIndices a T
    let beta := f041ActualBeta a k S i y p₁ t H p
    let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a T ν, ‖beta q‖ ^ 2)
    let Ball := Real.sqrt (∑ q ∈ T, ‖beta q‖ ^ 2)
    let W := ∑ q ∈ T, beta q *
      f041BetaKernelSignedPoissonBlock a p q (a.scale ^ eta) j negativeM
    ‖(C / D : ℝ) • W‖ ^ 2 ≤ K * eq24Cost A Y C P Z (7 / 32) I Bν Ball →
      ‖W‖ ^ 2 + K * (D ^ 2 * Y * Z * Ball ^ 2) ≤
        K * a.scale ^ (2 * eta) * eq25Cost A Y C D Z (7 / 32) I Bν Ball := by
  dsimp only
  intro h24
  let A : ℝ := a.residue.natAbs
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  let P : ℝ := 2 ^ j
  let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
  let I := f041CoprimePacketIndices a T
  let beta := f041ActualBeta a k S i y p₁ t H p
  let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a T ν, ‖beta q‖ ^ 2)
  let Ball := Real.sqrt (∑ q ∈ T, ‖beta q‖ ^ 2)
  let W := ∑ q ∈ T, beta q *
    f041BetaKernelSignedPoissonBlock a p q (a.scale ^ eta) j negativeM
  change ‖(C / D : ℝ) • W‖ ^ 2 ≤ K * eq24Cost A Y C P Z (7 / 32) I Bν Ball at h24
  change ‖W‖ ^ 2 + K * (D ^ 2 * Y * Z * Ball ^ 2) ≤
    K * a.scale ^ (2 * eta) * eq25Cost A Y C D Z (7 / 32) I Bν Ball
  have hA : 0 < A := by
    change 0 < (a.residue.natAbs : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hcut := (f041_occupied_commonPoissonBlock_scale p
    (Real.rpow_nonneg (zero_le_one.trans hx) eta) j hj).2
  change P * D / C ≤ a.scale ^ eta at hcut
  have hv : P ≤ a.scale ^ eta * C / D :=
    (le_div_iff₀ hD).mpr ((div_le_iff₀ hC).mp hcut)
  have hI : ∀ ν ∈ I, 0 < ν := by
    intro ν hν
    obtain ⟨q, _, hdiv⟩ := mem_biUnion.mp (mem_filter.mp hν).1
    have hdiv' := Nat.mem_divisors.mp hdiv
    by_contra! hn
    have hzero : ν = 0 := by omega
    subst ν
    exact hdiv'.2 (zero_dvd_iff.mp hdiv'.1)
  have hcomp := eq24_to_eq25_seven_thirtyseconds hA hY hC hD hP hZ
    hx heta hv I hI Bν Ball
  have hnorm : (D / C) ^ 2 * ‖(C / D : ℝ) • W‖ ^ 2 = ‖W‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hC hD), mul_pow, ← mul_assoc]
    have hcancel : (D / C) ^ 2 * (C / D) ^ 2 = 1 := by
      field_simp [hC.ne', hD.ne']
    rw [hcancel, one_mul]
  calc
    _ = (D / C) ^ 2 * ‖(C / D : ℝ) • W‖ ^ 2 +
        K * (D ^ 2 * Y * Z * Ball ^ 2) := by rw [hnorm]
    _ ≤ (D / C) ^ 2 * (K * eq24Cost A Y C P Z (7 / 32) I Bν Ball) +
        K * (D ^ 2 * Y * Z * Ball ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left h24 (sq_nonneg _)) le_rfl
    _ = K * ((D / C) ^ 2 * eq24Cost A Y C P Z (7 / 32) I Bν Ball +
        D ^ 2 * Y * Z * Ball ^ 2) := by ring
    _ ≤ K * (a.scale ^ (2 * eta) * eq25Cost A Y C D Z (7 / 32) I Bν Ball) :=
      mul_le_mul_of_nonneg_left hcomp hK
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001

