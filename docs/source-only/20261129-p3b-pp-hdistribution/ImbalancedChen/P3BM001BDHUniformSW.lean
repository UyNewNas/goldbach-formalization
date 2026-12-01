import ImbalancedChen.P3BM001BDHLowConductor
import ImbalancedChen.Part3DistributionTargets

/-! The uniform auxiliary-SW payment on the original MediumAtom family.
The theorem is extracted unchanged from P3BM001BDHActualSW so that its
finite and analytic premises can be checked without actual-row imports. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Replace the free finite auxiliary SW premise in the already established
low-conductor BDH estimate by the literal uniform auxiliary SW on the SAME
medium-atom alpha carrier. The fixed accuracy loss is
A + 2*b + 2^(2*C0+1), chosen before the varying atom and its k, f, a.
No modulus-dependent coefficients or thresholds are introduced. -/
theorem uniformAuxSW_lowConductor_logAccuracy
    {ι : Type*} (F : ι → MediumAtom) (C0 A b : ℕ)
    (hSW : UniformAuxiliarySW F C0) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale → 0 ≤ (F i).U →
        ∀ (r H R : ℕ), 0 < r → 0 < H →
          (H : ℝ) ≤ (F i).scale →
          (R : ℝ) ≤ (Real.log (F i).scale)^b →
          (∑ ell ∈ Icc 1 H,
            bdhLowEnergy (F i).alphaCarrier (F i).alpha r ell R) ≤
            C^2 * 2^(2^(2*C0+1):ℕ) *
              ((r.divisors.card:ℝ)^(2*C0)) *
              (F i).U^2 / (Real.log (F i).scale)^A := by
  let B : ℕ := A + 2*b + 2^(2*C0+1)
  have hB : (0:ℝ) < (B:ℝ) := by
    dsimp [B]
    positivity
  obtain ⟨C,hC,x0,hx0,hUniform⟩ := hSW (B:ℝ) hB
  refine ⟨C,hC,max x0 (Real.exp 1),
    lt_of_lt_of_le hx0 (le_max_left _ _),?_⟩
  intro i hi hU r H R hr hH hHx hR
  let d := F i
  have hx0' : x0 ≤ d.scale := (le_max_left _ _).trans hi
  have hlog : 1 ≤ Real.log d.scale := by
    have hx : Real.exp 1 ≤ d.scale := (le_max_right _ _).trans hi
    have hh := Real.log_le_log (Real.exp_pos 1) hx
    simpa only [Real.log_exp] using hh
  have haux : ∀ k f a : ℕ, 0 < k → 0 < f → f ≤ R → a.Coprime f →
      ‖finiteAuxSWError d.alphaCarrier d.alpha k f a‖ ≤
        (C*d.U/(Real.log d.scale)^B)*((k.divisors.card:ℝ)^C0) := by
    intro k f a hk hf _ ha
    have hh := hUniform i hx0' k f a hk hf ha
    have heq : finiteAuxSWError d.alphaCarrier d.alpha k f a =
        d.auxSWError k f a := rfl
    rw [heq]
    calc
      ‖d.auxSWError k f a‖ ≤
          C*d.U*((k.divisors.card:ℝ)^C0)/(Real.log d.scale)^(B:ℝ) := hh
      _ = (C*d.U/(Real.log d.scale)^B)*((k.divisors.card:ℝ)^C0) := by
          rw [Real.rpow_natCast]
          ring
  have h := bdhLowEnergy_logAccuracy d.alphaCarrier d.alpha
    r H R C0 A b hr hH d.U d.scale C hU hlog hHx hR hC.le
    (fun k f a hk hf hfR ha => haux k f a hk hf hfR ha)
  change (∑ ell ∈ Icc 1 H, bdhLowEnergy d.alphaCarrier d.alpha r ell R) ≤
    C^2 * 2^(2^(2*C0+1):ℕ) *
      ((r.divisors.card:ℝ)^(2*C0)) *
      d.U^2 / (Real.log d.scale)^A
  exact h


end
end ImbalancedChen.Part3.M001
