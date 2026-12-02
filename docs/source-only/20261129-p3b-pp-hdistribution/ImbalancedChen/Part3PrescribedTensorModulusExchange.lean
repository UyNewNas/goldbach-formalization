import ImbalancedChen.Part3PrescribedTensorMarkedModulus

/-! The exact opposite-sign B15 test reconstructed through the entire
positive physical modulus series. Its support cuts off the moduli
uniformly in the tensor index at each actual marked pair. -/
namespace ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112
noncomputable section
open Finset
open scoped BigOperators
open PrescribedLogTensorCoefficients20261112 (Modes)
open PrescribedLogTensorExpansion20261112 (c)
open PrescribedTensorOrbitExchange20261112 (orbit qFloor qFloor_pos orbit_zero)
open OriginalOppositeMarkedKuznetsov20261112 (modulusTerm)
open InfinityZeroActualFiberFourier20261026a (zeroModulus)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

/-- The entire actual positive-modulus series for one of the negative
marked pairs reconstructs under the established tensor coefficients. -/
theorem b15_moduli_reconstruction (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    (a : MediumAtom) (key : M001.F041BetaKey) (hz : 0 < key.2) (m : ℕ) (hm : 0 < m)
    (negativeM : Bool) :
    let h := if negativeM then -(a.residue * key.1) else a.residue * key.1
    h < 0 → HasSum (fun q : Modes => c ell Y q * ∑' d : ℕ+, modulusTerm (orbit q) key.2 m h d)
      (∑' d : ℕ+, modulusTerm (spectralTest ell Y) key.2 m h d) := by
  intro h hh
  classical
  let K : ℝ := 4*Real.pi*Real.sqrt ((m : ℝ)*(h.natAbs : ℝ))
  have hZ : 0 < Real.sqrt (key.2 : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hz)
  have hK : 0 < K := by
    have : 0 < (h.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hh.ne)
    positivity
  have qpos := qFloor_pos hY
  let b := Real.sqrt (key.2 : ℝ) * qFloor Y
  have hb : 0 < b := mul_pos hZ qpos
  obtain ⟨N, hN⟩ := exists_nat_gt (K/b)
  have hNpos : 0 < N := Nat.cast_pos.mp ((div_pos hK hb).trans hN)
  let M : ℕ+ := ⟨N, hNpos⟩
  let F : Finset ℕ+ := Icc 1 M
  have ht (d : ℕ+) : 0 < K/zeroModulus key.2 d := by
    apply div_pos hK
    exact mul_pos hZ (Nat.cast_pos.mpr d.property)
  have small (d : ℕ+) (hd : d ∉ F) : K/zeroModulus key.2 d < qFloor Y := by
    have hle : 1 ≤ d := d.property
    have hNM : N < (d : ℕ) := by
      apply lt_of_not_ge
      intro hdd
      exact hd (mem_Icc.mpr ⟨hle, hdd⟩)
    have H : K/b < (d : ℝ) := hN.trans (Nat.cast_lt.mpr hNM)
    have Hd : 0 < zeroModulus key.2 d := mul_pos hZ (Nat.cast_pos.mpr d.property)
    apply (div_lt_iff₀ Hd).mpr
    have H' := (div_lt_iff₀ hb).mp H
    convert H' using 1
    dsimp [b, zeroModulus]; ring
  let x (q : Modes) (d : ℕ+) := c ell Y q * modulusTerm (orbit q) key.2 m h d
  let y (d : ℕ+) := modulusTerm (spectralTest ell Y) key.2 m h d
  have hsum (d : ℕ+) : HasSum (fun q : Modes => x q d) (y d) :=
    b15_modulus_reconstruction ell hY a key hz m hm negativeM d hh
  have xzero (q : Modes) (d : ℕ+) (hd : d ∉ F) : x q d = 0 := by
    by_cases hg : key.2.Coprime (d : ℕ)
    · simp only [x, modulusTerm, dif_pos hg]
      rw [mul_left_comm, show c ell Y q * orbit q (K/zeroModulus key.2 d) = 0 from
        orbit_zero ell hY (ht d) (small d hd) q, mul_zero]
    · simp [x, modulusTerm, hg]
  have yzero (d : ℕ+) (hd : d ∉ F) : y d = 0 := by
    simpa only [(funext (fun q => xzero q d hd) : (fun q => x q d) = fun _ => 0), tsum_zero] using
      (hsum d).tsum_eq.symm
  have hRec (q : Modes) : c ell Y q * (∑' d : ℕ+, modulusTerm (orbit q) key.2 m h d) =
      (∑ d ∈ F, x q d) := by
    rw [← tsum_mul_left]
    exact tsum_eq_sum (xzero q)
  simp_rw [hRec]
  change HasSum (fun q : Modes => ∑ d ∈ F, x q d) (∑' d, y d)
  rw [tsum_eq_sum yzero]
  exact hasSum_sum (fun d _ => hsum d)

end
end ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112
