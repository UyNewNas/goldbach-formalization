import ImbalancedChen.Part3PrescribedTensorOrbitExchange
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp

/-! The prescribed opposite-sign test at the original marked
cusp-one modulus. The physical denominator, inverse level condition
and both marked frequencies are retained. -/
namespace ImbalancedChen.Part3.OriginalOppositeMarkedKuznetsov20261112
noncomputable section
open OriginalNonzeroCuspOneSource20261102
open InfinityZeroActualFiberFourier20261026a (zeroModulus)

def modulusTerm (Φ : ℝ → ℂ) (z p : ℕ) (h : ℤ) (d : ℕ+) : ℂ :=
  if hd : z.Coprime (d : ℕ) then
    cuspOneMatrixSum z d hd (p : ℤ) h/(zeroModulus z d : ℂ) *
      Φ (4*Real.pi*Real.sqrt ((p : ℝ)*(h.natAbs : ℝ))/zeroModulus z d)
  else 0
end
end ImbalancedChen.Part3.OriginalOppositeMarkedKuznetsov20261112

namespace ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112
noncomputable section
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorExpansion20261112 (c)
open PrescribedTensorOrbitExchange20261112 (orbit orbit_reconstruction)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open OriginalNonzeroCuspOneSource20261102 (cuspOneMatrixSum)
open InfinityZeroActualFiberFourier20261026a (zeroModulus)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

theorem modulus_reconstruction (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    (z p : ℕ) (hz : 0 < z) (hp : 0 < p) (h : ℤ) (hh : h ≠ 0) (d : ℕ+) :
    HasSum (fun q : Modes => c ell Y q*modulusTerm (orbit q) z p h d)
      (modulusTerm (spectralTest ell Y) z p h d) := by
  by_cases hd : z.Coprime (d:ℕ)
  · have hC : 0 < zeroModulus z d :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hz)) (Nat.cast_pos.mpr d.property)
    have hprod : 0 < (p : ℝ) * (h.natAbs : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hh))
    have ht : 0 < 4*Real.pi*Real.sqrt ((p:ℝ)*(h.natAbs:ℝ))/zeroModulus z d :=
      div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr hprod)) hC
    simp only [modulusTerm,dif_pos hd]
    apply ((orbit_reconstruction ell hY ht).mul_left _).congr_fun
    intro q
    ring
  · simpa only [modulusTerm,dif_neg hd,mul_zero] using
      (hasSum_zero : HasSum (fun _ : Modes => (0:ℂ)) 0)

theorem b15_modulus_reconstruction (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    (a : MediumAtom) (key : M001.F041BetaKey) (hz : 0 < key.2) (m : ℕ) (hm : 0 < m)
    (negativeM : Bool) (d : ℕ+) :
    let h := if negativeM then -(a.residue * key.1) else a.residue * key.1
    h < 0 → HasSum (fun q : Modes => c ell Y q * modulusTerm (orbit q) key.2 m h d)
      (modulusTerm (spectralTest ell Y) key.2 m h d) := by
  intro h hh
  exact modulus_reconstruction ell hY key.2 m hz hm h hh.ne d

end
end ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112
