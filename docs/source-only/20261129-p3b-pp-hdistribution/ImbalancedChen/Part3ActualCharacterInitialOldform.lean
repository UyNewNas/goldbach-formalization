import ImbalancedChen.Part3CharacterEisensteinSeries
import ImbalancedChen.Part3ActualInitialPrincipalAutomorphy

/-! Initial half-plane automorphy of the original signed character family
and of its actual positive-divisor oldforms. -/
namespace ImbalancedChen.Part3.CharacterEisensteinSeries

noncomputable section

open Matrix MatrixGroups
open scoped UpperHalfPlane MatrixGroups
open CharacterEisensteinRowAction Gamma0ActualCuspsSourceOnly
open Gamma0DegeneracyMapSourceOnly PrimitiveRealEisensteinAutomorphy
open PrimitiveEisensteinParameterAnalytic PrimitiveEisensteinParameterAutomorphy

theorem characterEisenstein_gamma0_invariant {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 (q ^ 2)) (z : ℍ) :
    characterEisenstein hq χ s (g • z) = characterEisenstein hq χ s z := by
  obtain ⟨g', hmem, _, hb, _, _, hconj⟩ :=
    exists_gamma0_degeneracy_matrix q q hq hq g (by simpa only [pow_two] using hg)
  have hb' : (q : ℤ) ∣ g' 0 1 := ⟨g 0 1, hb⟩
  have hc' : (q : ℤ) ∣ g' 1 0 := (gamma0_mem_iff_level_dvd_c q g').mp hmem
  change (g' : SL(2, ℝ)) =
    degeneracyDiagonal q hq * (g : SL(2, ℝ)) * (degeneracyDiagonal q hq)⁻¹ at hconj
  have hcomm : degeneracyDiagonal q hq * (g : SL(2, ℝ)) =
      (g' : SL(2, ℝ)) * degeneracyDiagonal q hq := by
    rw [hconj]
    group
  have hact (m : SL(2, ℤ)) (w : ℍ) : (m : SL(2, ℝ)) • w = m • w := rfl
  have hscale : scaledPoint q hq (g • z) = g' • scaledPoint q hq z := by
    unfold scaledPoint
    rw [← hact g z, ← mul_smul, hcomm, mul_smul, hact]
  let e := primitivePairEquiv g'
  have hw (v : PrimitivePair) : primitiveWeight χ (e v) = primitiveWeight χ v := by
    unfold primitiveWeight
    change characterWeight χ ((primitivePairEquiv g' v).1 0)
      ((primitivePairEquiv g' v).1 1) = _
    rw [primitivePairEquiv_value]
    exact characterWeight_vecMul χ g' hb' hc' v.1
  have hterm (v : PrimitivePair) :
      characterSeed hq χ (g • z) v s = characterSeed hq χ z (e v) s := by
    unfold characterSeed
    rw [hscale, complexSeed_SL2_apply s g' (scaledPoint q hq z) v]
    rw [← hw v]
  unfold characterEisenstein
  congr 1
  exact (tsum_congr hterm).trans (e.tsum_eq (fun v => characterSeed hq χ z v s))

end
end ImbalancedChen.Part3.CharacterEisensteinSeries

namespace ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s

noncomputable section

open Matrix MatrixGroups
open scoped UpperHalfPlane MatrixGroups
open CharacterEisensteinSeries Gamma0ActualCuspsSourceOnly Gamma0DegeneracyMapSourceOnly

theorem characterLatticeOldform_invariant (N : ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (d : ℕ+) (hN : q^2*(d : ℕ) ∣ N)
    (s : ℂ) (_hs : 1 < s.re) (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N)
    (w : ℍ) :
    characterLatticeOldform hq χ d s (g • w) = characterLatticeOldform hq χ d s w := by
  have hsub : g ∈ CongruenceSubgroup.Gamma0 (q^2*(d : ℕ)) := by
    apply (gamma0_mem_iff_level_dvd_c _ g).mpr
    exact (Int.natCast_dvd_natCast.mpr hN).trans ((gamma0_mem_iff_level_dvd_c N g).mp hg)
  exact scaled_function_gamma0_invariant (q^2) d (pow_pos hq _) d.pos
    (characterEisenstein hq χ s)
    (fun γ hγ z => characterEisenstein_gamma0_invariant hq χ s γ hγ z) g hsub w

end
end ImbalancedChen.Part3.OriginalCharacterPairDilation20261102s

