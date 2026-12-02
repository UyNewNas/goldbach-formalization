import ImbalancedChen.P2EnhancedSingletonRoughEndpoints
import ImbalancedChen.ActualFrozenSelectedPairSlots

/-!
Selected-subset factorization on one fixed F084 endpoint word. The full
and selected square tests are the conclusions of `active_rough_endpoint_support`.
Both capacity branches use the same labelled occurrences throughout a cell.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open scoped Classical

def singletonCellGroups {ι : Type*} (D A : ℝ) (upper : ι → ℕ)
    (word selected rest : List ι) : List ι × List ι × List ι :=
  if 1 ≤ D / (A * ((selected.map upper).prod : ℝ)) then
    let ac := actualTwoCapacityGreedy (fun i => (upper i : ℝ)) A rest
    (ac.1, selected, ac.2)
  else
    let ab := actualTwoCapacityGreedy (fun i => (upper i : ℝ)) A word
    (ab.1, ab.2, [])

theorem singletonCellGroups_perm {ι : Type*} (D A : ℝ) (upper : ι → ℕ)
    (word selected rest : List ι) (hpartition : (selected ++ rest).Perm word) :
    let g := singletonCellGroups D A upper word selected rest
    (g.1 ++ g.2.1 ++ g.2.2).Perm word := by
  unfold singletonCellGroups
  split_ifs
  · let ac := actualTwoCapacityGreedy (fun i => (upper i : ℝ)) A rest
    have hmove : (ac.1 ++ selected ++ ac.2).Perm (selected ++ (ac.1 ++ ac.2)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := ac.1) (l₂ := selected)).append_right ac.2
    have hpart := (actualTwoCapacityGreedy_partition (fun i => (upper i : ℝ)) A rest).perm
    exact hmove.trans ((hpart.append_left selected).trans hpartition)
  · simpa only [List.append_nil] using
      (actualTwoCapacityGreedy_partition (fun i => (upper i : ℝ)) A word).perm

/-- The selected-complement allocation and the full-vector repair both
give the three original monomial bounds on the same fixed endpoint groups. -/
theorem singletonCellGroups_monomials {ι : Type*} {N x δ θ α A : ℝ}
    (hx : 1 < x) (hN : 0 ≤ N) (hNscale : N ≤ x ^ α)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 100000) (hθlo : 1 / 2 ≤ θ) (hθhi : θ ≤ 5 / 8)
    (hAlower : x ^ δ ≤ A) (hAupper : A ≤ x ^ (1 / 3 - δ / 2))
    (upper : ι → ℕ) (word selected rest : List ι) (hpartition : (selected ++ rest).Perm word)
    (hpositive : ∀ i ∈ word, 0 < upper i)
    (hfull : actualDwellSupport (x ^ (θ - 2 * δ)) (word.map upper))
    (hrest : actualDwellSupport (x ^ (θ - 2 * δ) / ((selected.map upper).prod : ℝ)) (rest.map upper))
    (hblower : x ^ (2 * θ - 1) ≤ ((selected.map upper).prod : ℝ))
    (hbupper : ((selected.map upper).prod : ℝ) ≤ x ^ actualSelectedSubproductUpper α θ) :
    let g := singletonCellGroups (x ^ (θ - 2 * δ)) A upper word selected rest
    let a : ℝ := (g.1.map upper).prod
    let b : ℝ := (g.2.1.map upper).prod
    let c : ℝ := (g.2.2.map upper).prod
    a ≤ A ∧ A ^ 2 * b * c ^ 2 ≤ x ^ (1 - 4 * δ) ∧
      N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 4 * δ) ∧
      (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 39 * δ / 8) := by
  let D := x ^ (θ - 2 * δ)
  let b₀ := (selected.map upper).prod
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hA : 1 ≤ A := (Real.one_le_rpow hx.le hδ0.le).trans hAlower
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hpos (l : List ι) (hl : ∀ i ∈ l, i ∈ word) : 0 < (l.map upper).prod := by
    apply List.prod_pos
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact hpositive i (hl i hi)
  have hb₀ : 0 < b₀ := hpos selected (fun i hi => hpartition.mem_iff.mp (List.mem_append_left _ hi))
  have hb₀R : 0 < (b₀ : ℝ) := Nat.cast_pos.mpr hb₀
  have hNpow : N ^ (7 / 32 : ℝ) ≤ x ^ (7 * α / 32) := by
    calc
      _ ≤ (x ^ α) ^ (7 / 32 : ℝ) := Real.rpow_le_rpow hN hNscale (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
  dsimp only
  unfold singletonCellGroups
  by_cases hC : 1 ≤ D / (A * (b₀ : ℝ))
  · rw [if_pos hC]
    let ac := actualTwoCapacityGreedy (fun i => (upper i : ℝ)) A rest
    have hscale : A * (D / (A * (b₀ : ℝ))) = D / (b₀ : ℝ) := by
      field_simp [hA0.ne', hb₀R.ne']
    have hr : actualDwellSupport (A * (D / (A * (b₀ : ℝ)))) (rest.map upper) := by
      rwa [hscale]
    obtain ⟨hprod, ha, hc⟩ := actualFrozenCapacityFactors_correct hA hC upper upper rest hr
      (fun _ _ => le_rfl)
    change ((ac.1.map upper).prod : ℝ) ≤ A at ha
    change ((ac.2.map upper).prod : ℝ) ≤ D / (A * (b₀ : ℝ)) at hc
    have hrest0 : 0 < (rest.map upper).prod :=
      hpos rest (fun i hi => hpartition.mem_iff.mp (List.mem_append_right _ hi))
    have hprod0 : 0 < (ac.1.map upper).prod * (ac.2.map upper).prod := hprod ▸ hrest0
    have ha0 : 0 < ((ac.1.map upper).prod : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right hprod0
    have hc0 : 0 < ((ac.2.map upper).prod : ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_left hprod0
    have hcap : A * (b₀ : ℝ) * ((ac.2.map upper).prod : ℝ) ≤ D := by
      simpa only [mul_comm] using (le_div_iff₀ (mul_pos hA0 hb₀R)).mp hc
    obtain ⟨h₁, h₂, h₃⟩ := selectedPair_monomials hx hA0 ha0 hb₀R hc0 hcap hblower hbupper ha
    change _ ∧ _ ∧ N ^ (7 / 32 : ℝ) * A * ((ac.1.map upper).prod : ℝ) *
      (b₀ : ℝ) ^ 5 * ((ac.2.map upper).prod : ℝ) ^ 2 ≤ _ ∧ _
    refine ⟨ha, h₁, ?_, h₃⟩
    calc
      _ ≤ x ^ (7 * α / 32) * A * ((ac.1.map upper).prod : ℝ) *
            (b₀ : ℝ) ^ 5 * ((ac.2.map upper).prod : ℝ) ^ 2 := by gcongr
      _ ≤ _ := h₂
  · rw [if_neg hC]
    let ab := actualTwoCapacityFactors A (word.map upper)
    obtain ⟨_, ha, hb, _, h₂, h₃⟩ := actualDwell_full_vector_repair_monomials
      hx hδ0 hδ hθlo hθhi hAlower hAupper _
      (fun q hq => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; exact hpositive i hi)
      hfull b₀ hb₀ hbupper (lt_of_not_ge hC)
    have h₁ : A ^ 2 * (ab.2 : ℝ) ≤ x ^ (1 - 4 * δ) := by
      calc
        _ ≤ A ^ 2 * (D / A) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = A * D := by field_simp [hA0.ne']
        _ ≤ x ^ (1 / 3 - δ / 2) * D := mul_le_mul_of_nonneg_right hAupper (Real.rpow_nonneg hx0.le _)
        _ ≤ x ^ (1 - 4 * δ) := by
          rw [show D = x ^ (θ - 2 * δ) from rfl, ← Real.rpow_add hx0]
          exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have h₂' : N ^ (7 / 32 : ℝ) * A * (ab.1 : ℝ) * (ab.2 : ℝ) ^ 5 ≤ x ^ (2 - 4 * δ) := by
      calc
        _ ≤ x ^ (7 * α / 32) * A * (ab.1 : ℝ) * (ab.2 : ℝ) ^ 5 := by gcongr
        _ ≤ _ := h₂
    have hbnd := And.intro ha (And.intro h₁ (And.intro h₂' h₃))
    dsimp only [ab] at hbnd
    simpa only [actualTwoCapacityFactors, actualTwoCapacityGreedy_map, List.map_map,
      Function.comp_def, List.map_nil, List.prod_nil, Nat.cast_one, one_pow, mul_one] using hbnd

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
