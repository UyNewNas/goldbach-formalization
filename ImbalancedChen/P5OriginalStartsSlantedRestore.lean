import ImbalancedChen.P5OriginalStartsOwnCubeRestore
import ImbalancedChen.ActualOwnCubeTupleDictionary

/-! F072: the original slanted restoration geometry and its actual
ordinary admission. The row checks are the literal source inequalities;
no selected-bank total or numerical integral is assumed. -/
namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical BigOperators
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor

/-- Exact frozen lower selected endpoint and clipped-slab checks.
The selected cap is the source's endpoint infimum minus D^{-1}.
The old third envelope bound is a separate input, not silently replaced
by the old root. The same proof works for every selected m800 row. -/
theorem slanted_restore_gates
    (lo hi t : Fin 4 → ℝ) (I : Finset (Fin 4)) (D U3 C3 c a0 a1 : ℝ)
    (hD : 0 < D)
    (ht : ∀ i, lo i ≤ t i ∧ t i ≤ hi i)
    (hr : (249/448-19/125:ℝ)/9 ≤ lo 3)
    (hU : 249/448 ≤ U3) (hC : C3 ≤ U3)
    (hc : c = min ((1+∑ i ∈ I, lo i)/2)
      (min ((32-34*(∑ i ∈ I, hi i))/39) (57/64-3*(∑ i ∈ I, hi i)/2)) - D⁻¹)
    (hFull : ∀ j : Fin 4, (∑ i ∈ Finset.univ.filter (fun i => i < j), hi i) + 2*hi j < c)
    (hSel : ∀ j : Fin 4, j ∉ I →
      (∑ i ∈ I, hi i) + (∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ I), hi i) +
        2*hi j < c)
    (ha0 : U3 + D⁻¹ ≤ a0) (ha1 : a1 ≤ c-D⁻¹)
    (hslab : a0 < primeTupleOwnCubeForm (k:=3) t ∧ primeTupleOwnCubeForm (k:=3) t < a1) :
    C3 ≤ primeTupleOwnCubeForm (k:=3) t ∧ primeTupleOwnCubeForm (k:=3) t < c ∧
    (∀ j : Fin 4, (∑ i ∈ Finset.univ.filter (fun i => i < j), t i) + 2*t j < c) ∧
    (∀ j : Fin 4, j ∉ I →
      (∑ i ∈ I, t i) + (∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ I), t i) +
        2*t j < c) ∧
    c < min ((1+∑ i ∈ I, t i)/2)
      (min ((32-34*(∑ i ∈ I, t i))/39) (57/64-3*(∑ i ∈ I, t i)/2)) ∧
    2 < (c-∑ i, t i)/t 3 ∧ (c-∑ i, t i)/t 3 < 2+84375/90452 := by
  have hD0 : 0 < D⁻¹ := inv_pos.mpr hD
  have hslo : (∑ i ∈ I, lo i) ≤ ∑ i ∈ I, t i :=
    Finset.sum_le_sum (fun i _ => (ht i).1)
  have hshi : (∑ i ∈ I, t i) ≤ ∑ i ∈ I, hi i :=
    Finset.sum_le_sum (fun i _ => (ht i).2)
  have hc1 := min_le_left ((1+∑ i ∈ I, lo i)/2)
    (min ((32-34*(∑ i ∈ I, hi i))/39) (57/64-3*(∑ i ∈ I, hi i)/2))
  have hc2 := (min_le_right ((1+∑ i ∈ I, lo i)/2)
    (min ((32-34*(∑ i ∈ I, hi i))/39) (57/64-3*(∑ i ∈ I, hi i)/2))).trans
      (min_le_left _ _)
  have hc3 := (min_le_right ((1+∑ i ∈ I, lo i)/2)
    (min ((32-34*(∑ i ∈ I, hi i))/39) (57/64-3*(∑ i ∈ I, hi i)/2))).trans
      (min_le_right _ _)
  have hcap : c ≤ 153/256 := by linarith only [hc,hc1,hc3,hslo,hshi,hD0]
  have hOld : U3 < primeTupleOwnCubeForm (k:=3) t := by linarith [hslab.1]
  have hNew : primeTupleOwnCubeForm (k:=3) t < c := by linarith [hslab.2]
  refine ⟨hC.trans hOld.le, hNew, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hs : (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i < j), t i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i < j), hi i :=
      Finset.sum_le_sum (fun i _ => (ht i).2)
    linarith [hFull j, (ht j).2]
  · intro j hj
    have hs : (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i < j ∧ i ∉ I), t i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i < j ∧ i ∉ I), hi i :=
      Finset.sum_le_sum (fun i _ => (ht i).2)
    linarith [hSel j hj, (ht j).2]
  · apply lt_min
    · linarith
    · apply lt_min <;> linarith
  · have hpos : 0 < t 3 := by linarith [hr, (ht 3).1]
    apply (lt_div_iff₀ hpos).2
    change (∑ i, t i) + 2*t 3 < c at hNew
    linarith
  · have hpos : 0 < t 3 := by linarith [hr, (ht 3).1]
    apply (div_lt_iff₀ hpos).2
    change U3 < (∑ i, t i) + 2*t 3 at hOld
    have hprod : (84375/90452:ℝ)*((249/448-19/125)/9) ≤ (84375/90452:ℝ)*t 3 :=
      mul_le_mul_of_nonneg_left (hr.trans (ht 3).1) (by norm_num)
    linarith [hcap]

/-- The two inherited even cube tests on a selected restored fourth
history imply the complete ordinary lower prefix test at the NEW level,
not merely the total modulus bound. -/
theorem restore_history_admissible
    (N p1 p2 p3 p4 : ℕ) (hN : 1 < (N:ℝ))
    (hp4 : p4.Prime) (h43 : p4 < p3) (h32 : p3 < p2) (h21 : p2 < p1)
    (c : ℝ)
    (h2 : coordinate N p1+3*coordinate N p2 < c)
    (h4 : coordinate N p1+coordinate N p2+coordinate N p3+3*coordinate N p4 < c) :
    ordinaryRosserPrefixAdmissible true ((N:ℝ)^c) [p4,p3,p2,p1] := by
  have hp1 : 0 < p1 := by omega
  have hp2 : 0 < p2 := by omega
  have hp3 : 0 < p3 := by omega
  have hp4' := hp4.pos
  have htwo := (cube_test_integer_iff hN hp2 [p1] (by simpa using hp1) c).mp
    (by simpa [physicalWord] using h2)
  have hfour := (cube_test_integer_iff hN hp4' [p3,p2,p1]
    (by simp; omega) c).mp (by simpa [physicalWord, add_assoc] using h4)
  apply (ordinaryRosserPrefixAdmissible_lower_four_iff _ _ _ _ _ hp4' h43 h32 h21).2
  constructor
  · simpa using htwo
  · simp only [List.prod_cons,List.prod_nil,Nat.cast_mul,mul_one] at hfour ⊢
    nlinarith only [hfour]

/-- Prior rank-one and rank-three tests are odd bypasses. Rank two uses
the original root cap, so a genuine restoration slab satisfying the
buffered history gate belongs to the actual parent frontier. -/
theorem restore_parent_valid {depth m : ℕ} (P : CapPlan depth m)
    (a b seed : ℝ) (N p1 p2 p3 : ℕ)
    (h1 : 2*coordinate N p1 < seed)
    (h2 : coordinate N p1+3*coordinate N p2 < seed) :
    FirstExitValidSelection (evenFirstExitPolicy (retainEven P a b seed N))
      [] true [p1,p2,p3] := by
  simp [FirstExitValidSelection,evenFirstExitPolicy,retainEven,integerTrace,
    physicalWord,run,root,step,planChoice,admission,CapChoice.freeze,h1,h2]

end
end ImbalancedChen.P5OriginalStartsCommonBetaCount

