import ImbalancedChen.P5ZU1011NativeRegionalStepIntegral
import ImbalancedChen.P5ZU1011NativeUnpairedPrimeBox

/-! F086 S1. Exact original low and high domains, including the
ownership of the shared endpoint. Restore only the historical low
support definitions and measurability; prove their disjoint union
equals the actual unpaired domain. No coefficient bound or discarded
boundary term. Do not coimport the full U10Geometry module before
unique-provider migration. -/
namespace ImbalancedChen.P5Z.U1011OriginalSixteenU10Geometry
noncomputable section
open Set MeasureTheory Classical
open U11Integral U1011OriginalSixteenEligibilityState
open U1011OriginalSixteenMixedGatePrimeTests
def domain10 : Set LogFour := {v | (417/5000 : ℝ)≤v 3 ∧ v 3<v 2 ∧ v 2<v 1 ∧ v 1<v 0 ∧ v 0<(19/125 : ℝ)}

def supportGates : Fin 5 → MixedGate :=
  let proj (i : Fin 4) : LogFour →L[ℝ] ℝ := ContinuousLinearMap.proj i
  ![⟨-proj 3,-(417/5000 : ℝ),false⟩,
    ⟨proj 3-proj 2,0,true⟩, ⟨proj 2-proj 1,0,true⟩,
    ⟨proj 1-proj 0,0,true⟩, ⟨proj 0,19/125,true⟩]

theorem domain10_eq_mixed : domain10=mixedRegion supportGates := by
  ext v
  simp [domain10,mixedRegion,supportGates,MixedGate.Holds,Fin.forall_fin_succ,neg_le_neg_iff]

theorem measurableSet_domain10 : MeasurableSet domain10 := by
  rw [domain10_eq_mixed]
  exact measurableSet_mixedRegion _
end
end ImbalancedChen.P5Z.U1011OriginalSixteenU10Geometry

namespace ImbalancedChen.P5Z.U1011NativeUnpairedBands
noncomputable section
open Set MeasureTheory Classical
open U11Integral U1011OriginalSixteenU10Geometry
open U1011NativeUnpairedPrimeBox U1011SameRhoFixedCellPolyhedralIntegral
open U1011OriginalFifteenNativeGridCells

theorem unpairedDomain_eq_original_bands :
    unpairedDomain = domain10 ∪ originalDomain ∅ := by
  ext v
  constructor
  · intro hv
    obtain ⟨ha,h32,h21,h10,hy,hx⟩ := hv
    by_cases h : v 0 < (19/125 : ℝ)
    · exact Or.inl ⟨ha,h32,h21,h10,h⟩
    · exact Or.inr ⟨ha,h32,h21,hy,le_of_not_gt h,hx,by simp⟩
  · rintro (hl | hh)
    · obtain ⟨ha,h32,h21,h10,hx⟩ := hl
      exact ⟨ha,h32,h21,h10,h10.trans hx, hx.trans (by norm_num)⟩
    · obtain ⟨ha,h32,h21,hy,hxlo,hxhi,_⟩ := hh
      exact ⟨ha,h32,h21,hy.trans_le hxlo,hy,hxhi⟩

theorem original_bands_disjoint : Disjoint domain10 (originalDomain ∅) := by
  rw [Set.disjoint_left]
  intro v hl hh
  exact (not_lt_of_ge hh.2.2.2.2.1) hl.2.2.2.2

theorem unpaired_integral_eq_original_bands (n : ℕ) (eta : ℚ) :
    (∫ v in cube ∩ unpairedDomain, ordinaryStep n eta v * logWeight v) =
      (∫ v in cube ∩ domain10, ordinaryStep n eta v * logWeight v) +
      ∫ v in cube ∩ originalDomain ∅, ordinaryStep n eta v * logWeight v := by
  rw [unpairedDomain_eq_original_bands, Set.inter_union_distrib_left]
  have hi := integrableOn_weighted_step n eta
  exact setIntegral_union
    (original_bands_disjoint.mono inter_subset_right inter_subset_right)
    (by
      rw [cube_eq_literal]
      exact (by
        have h : MeasurableSet (logPrimeBox (fun _ : Fin 4 => (417/5000 : ℝ))
            (fun _ => (59/250 : ℝ))) := by
          unfold logPrimeBox
          exact MeasurableSet.pi (Set.to_countable _) (fun i hi => measurableSet_Ico)
        exact h.inter (measurableSet_originalDomain ∅ MeasurableSet.empty)))
    (hi.mono_set inter_subset_left) (hi.mono_set inter_subset_left)

end
end ImbalancedChen.P5Z.U1011NativeUnpairedBands
