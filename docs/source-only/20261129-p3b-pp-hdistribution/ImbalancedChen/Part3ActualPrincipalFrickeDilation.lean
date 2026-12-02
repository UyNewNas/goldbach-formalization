import ImbalancedChen.Part3ActualCompletedPrincipalInitial
import ImbalancedChen.Part3ActualOldformFrickeChart

/-! The original Fricke transport for a completed principal oldform at
each positive divisor of the physical level. -/
noncomputable section
open Complex Matrix
open scoped UpperHalfPlane MatrixGroups ModularGroup
open ImbalancedChen.Part3.FiniteLevelEisensteinOldforms20261025a
open ImbalancedChen.Part3.PrimeLevelEisensteinDegeneracy20261025a
open ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
open ImbalancedChen.Part3.FrickeNormalizer

namespace ImbalancedChen.Part3.LevelOldformFricke20261026a

def complementaryIndex (N : ℕ) (hN : 0 < N) (n : ℕ+) (hn : (n : ℕ) ∣ N) : ℕ+ :=
  ⟨N / (n : ℕ), Nat.div_pos (Nat.le_of_dvd hN hn) n.pos⟩

theorem complementaryIndex_real (N : ℕ) (hN : 0 < N) (n : ℕ+) (hn : (n : ℕ) ∣ N) :
    (complementaryIndex N hN n hn : ℝ) = (N : ℝ) / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  apply (eq_div_iff hnR).mpr
  have hm : (n : ℕ) * (N / (n : ℕ)) = N := Nat.mul_div_cancel' hn
  have hmR : (n : ℝ) * ((N / (n : ℕ) : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hm
  simpa only [complementaryIndex, PNat.mk_coe, mul_comm] using hmR

/-- The literal positive real complementary dilation; the preceding
support theorem identifies it with an integer on every actual oldform term. -/
def reflectedDilation (N : ℕ) (hN : 0 < N) (n : ℕ+) (z : UpperHalfPlane) : UpperHalfPlane :=
  dilate ((N : ℝ) / (n : ℝ))
    (div_pos (by exact_mod_cast hN) (by exact_mod_cast n.pos)) z

theorem reflectedDilation_eq_integer (N : ℕ) (hN : 0 < N) (n : ℕ+)
    (hn : (n : ℕ) ∣ N) (z : UpperHalfPlane) :
    reflectedDilation N hN n z = pnatDilate (complementaryIndex N hN n hn) z := by
  apply UpperHalfPlane.ext
  simp only [reflectedDilation, pnatDilate, dilate, complementaryIndex_real]

/-- Actual geometric identity n W_N z = S ((N/n)z). It holds for every
positive n; integrality of N/n is supplied separately on the finite support. -/
theorem dilation_fricke_eq_inversion (N : ℕ) (hN : 0 < N) (n : ℕ+)
    (z : UpperHalfPlane) :
    pnatDilate n (frickeSL N hN • z) = ModularGroup.S • reflectedDilation N hN n z := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hnC : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp only [pnatDilate, reflectedDilation, dilate, fricke_action_coe,
    Complex.ofReal_div, Complex.ofReal_natCast, inv_neg]
  field_simp [hNC, hnC, z.ne_zero]

/-- Genuine completed level-one identity, including the central parameter. -/
theorem completed_levelOne_fricke_dilation (N : ℕ) (hN : 0 < N) (n : ℕ+)
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (z : UpperHalfPlane) :
    completedActualEisenstein s (pnatDilate n (frickeSL N hN • z)) =
      completedActualEisenstein s (reflectedDilation N hN n z) := by
  rw [dilation_fricke_eq_inversion,
    completedActualEisenstein_SL2_invariant s hs0 hs1 ModularGroup.S]

theorem completed_levelOne_fricke_integer (N : ℕ) (hN : 0 < N) (n : ℕ+)
    (hn : (n : ℕ) ∣ N) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (z : UpperHalfPlane) :
    completedActualEisenstein s (pnatDilate n (frickeSL N hN • z)) =
      completedActualEisenstein s (pnatDilate (complementaryIndex N hN n hn) z) := by
  rw [completed_levelOne_fricke_dilation N hN n s hs0 hs1,
    reflectedDilation_eq_integer N hN n hn]

end ImbalancedChen.Part3.LevelOldformFricke20261026a
