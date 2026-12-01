import ImbalancedChen.P3BM001BDHUniformSW
import ImbalancedChen.P3BActualMediumFamily

/-! Actual first-medium rows instantiate the uniform low-conductor payment.
The public declarations and their hypotheses are unchanged. The uniform
family theorem is re-exported from P3BM001BDHUniformSW. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open ImbalancedChen.P3BActualMediumFamily

/-- Apply the previous payment to the actual first-medium HB occurrence
family. The same Row.atom, alpha carrier, residue, and uniform SW supply
are used; the norm divisor exponent is C0=1, so the prefactor is 256.
The remaining scale gate is explicit rather than silently inferred
from the row target N. -/
theorem actualMediumRows_lowConductor_logAccuracy
    (K A b : ℕ) (hK : 2 ≤ K)
    {beta kappa width kap zeta : ℝ}
    (hwidth : 0 < width) (hkap : 0 < kap) (hzeta : 0 < zeta)
    (hgap : 1/(1+kap) < 1-kappa-width) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ s : Row K beta kappa width zeta,
        N0 ≤ s.N → x0 ≤ s.atom.scale →
        ∀ (r H R : ℕ), 0 < r → 0 < H →
          (H:ℝ) ≤ s.atom.scale →
          (R:ℝ) ≤ (Real.log s.atom.scale)^b →
          (∑ ell ∈ Icc 1 H,
            bdhLowEnergy s.atom.alphaCarrier s.atom.alpha r ell R) ≤
            C^2 * 2^(2^(2*1+1):ℕ) *
              ((r.divisors.card:ℝ)^(2*1)) *
              s.atom.U^2 / (Real.log s.atom.scale)^A := by
  obtain ⟨N0,hfamily⟩ :=
    exists_actual_medium_family_nonmodulus_licences
      K hK (b:=beta) hwidth hkap hzeta hgap
  let I := {s : Row K beta kappa width zeta // N0 ≤ s.N}
  have hFamilySW : UniformAuxiliarySW (fun s : I => s.val.atom) 1 :=
    hfamily.1
  have hFamilyU : ∀ s : I, 1 ≤ s.val.atom.U := by
    intro s
    exact (hfamily.2 s).1
  obtain ⟨C,hC,x0,hx0,hLow⟩ :=
    uniformAuxSW_lowConductor_logAccuracy
      (fun s : I => s.val.atom) 1 A b hFamilySW
  refine ⟨N0,C,hC,x0,hx0,?_⟩
  intro s hs hx r H R hr hH hHx hR
  let i : I := ⟨s,hs⟩
  have hU : (0:ℝ) ≤ s.atom.U :=
    (by norm_num : (0:ℝ) ≤ 1).trans (hFamilyU i)
  exact hLow i hx hU r H R hr hH hHx hR

end
end ImbalancedChen.Part3.M001
