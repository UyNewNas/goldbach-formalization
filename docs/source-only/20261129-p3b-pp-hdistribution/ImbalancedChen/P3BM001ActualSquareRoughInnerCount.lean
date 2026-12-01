import ImbalancedChen.P3BM001ActualSquare

/-!
# Retained rough-inner rows on the actual S3 carriers

The retained nonzero shifted product restricts both q and d to its
divisors. The second alpha label lies in one class modulo q*d. Grouping
the original first alpha and smooth m labels by their product then
counts each retained product by its divisor antidiagonal.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The retained low-divisor rows in the inner rough-prime estimate. -/
def squareRoughInnerRetainedGate (a : MediumAtom) (E : Finset ℕ) (H : ℝ)
    (q d n₁ n₂ m : ℕ) : Prop :=
  let v := n₁ * m
  let W := (a.residue - (v : ℤ)).natAbs
  W ≠ 0 ∧ q * d ∣ W ∧ Nat.ModEq (q * d) n₁ n₂ ∧ v ∈ E ∧
    (v.divisors.card : ℝ) ≤ H ∧ (W.divisors.card : ℝ) ≤ H

private theorem rough_inner_alpha_class_card_le (a : MediumAtom) (ell n : ℕ)
    (hU : 1 ≤ a.U) (hell : 0 < ell) :
    ((a.alphaCarrier.filter (fun m => Nat.ModEq ell n m)).card : ℝ) ≤
      2 * a.U / (ell : ℝ) + 1 := by
  let F := a.alphaCarrier.filter (fun m => Nat.ModEq ell n m)
  let M := Nat.floor (2 * a.U)
  have hcard : F.card ≤ M / ell + 1 := by
    rw [← card_range (M / ell + 1)]
    apply card_le_card_of_injOn (fun v : ℕ => v / ell)
    · intro v hv
      have hle : v ≤ M := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hv).1).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
    · intro v hv w hw he
      have hv' : v % ell = n % ell := (mem_filter.mp hv).2.symm
      have hw' : w % ell = n % ell := (mem_filter.mp hw).2.symm
      change v / ell = w / ell at he
      calc
        v = v % ell + ell * (v / ell) := (Nat.mod_add_div v ell).symm
        _ = w % ell + ell * (w / ell) := by rw [hv', hw', he]
        _ = w := Nat.mod_add_div w ell
  have hMF : (M : ℝ) ≤ 2 * a.U := Nat.floor_le (by linarith)
  change (F.card : ℝ) ≤ _
  calc
    _ ≤ ((M / ell : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ (M : ℝ) / (ell : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hMF (Nat.cast_pos.mpr hell).le) le_rfl

/-- The retained count by product fibres on the actual primitive smooth q,
half-open d, original alpha and original smooth m carriers. -/
theorem squareRoughInnerRetained_count_le (a : MediumAtom) (j : ℕ) (E : Finset ℕ) {H : ℝ}
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) (hQ1 : 1 ≤ a.Q1) (hH : 0 ≤ H) :
    (∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
        if squareRoughInnerRetainedGate a E H q d n₁ n₂ m then (1 : ℝ) else 0) ≤
      (4 * a.U / (a.Q1 * (2 : ℝ)^j) + 1) * H^3 * (E.card : ℝ) := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let A := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let W (v : ℕ) := (a.residue - (v : ℤ)).natAbs
  let G := E.filter (fun v : ℕ => W v ≠ 0 ∧
    (v.divisors.card : ℝ) ≤ H ∧ ((W v).divisors.card : ℝ) ≤ H)
  let S := (A ×ˢ M).filter (fun p => p.1 * p.2 ∈ G)
  let F (q d n₁ n₂ m : ℕ) : ℝ :=
    if squareRoughInnerRetainedGate a E H q d n₁ n₂ m then 1 else 0
  let Y := a.Q1 * (2 : ℝ)^j
  let B := 4 * a.U / Y + 1
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hU0 : 0 ≤ 2 * a.U := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmark {q d n₁ n₂ m : ℕ}
      (h : squareRoughInnerRetainedGate a E H q d n₁ n₂ m) : n₁ * m ∈ G :=
    mem_filter.mpr ⟨h.2.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hclass (q d n₁ m : ℕ) (hq : q ∈ Q) (hd : d ∈ D) :
      (∑ n₂ ∈ A, F q d n₁ n₂ m) ≤ B := by
    have hq' := (mem_filter.mp hq).1
    have hmod : 0 < q * d :=
      Nat.mul_pos (smoothMajorantCarrier_pos hQ1 hq') (dyadicCarrier_pos hd)
    have hsize : Y / 2 ≤ ((q * d : ℕ) : ℝ) :=
      (smoothMajorant_dyadic_product_bounds hQ1 hq' hd).1
    calc
      _ ≤ ∑ n₂ ∈ A, if Nat.ModEq (q * d) n₁ n₂ then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro n₂ _
        by_cases h : squareRoughInnerRetainedGate a E H q d n₁ n₂ m
        · simp only [F, if_pos h, if_pos h.2.2.1, le_rfl]
        · simp only [F, if_neg h]
          split_ifs <;> norm_num
      _ = ((A.filter (fun n₂ => Nat.ModEq (q * d) n₁ n₂)).card : ℝ) := by
        rw [← sum_filter]
        simp
      _ ≤ 2 * a.U / ((q * d : ℕ) : ℝ) + 1 :=
        rough_inner_alpha_class_card_le a (q * d) n₁ hU hmod
      _ ≤ 2 * a.U / (Y / 2) + 1 :=
        add_le_add (div_le_div_of_nonneg_left hU0 (by positivity) hsize) le_rfl
      _ = B := by dsimp only [B]; rw [div_div_eq_mul_div]; ring
  have hrow (p : ℕ × ℕ) (hp : p ∈ S) :
      (∑ q ∈ Q, ∑ d ∈ D, ∑ n₂ ∈ A, F q d p.1 n₂ p.2) ≤ B * H^2 := by
    let v := p.1 * p.2
    have hG : v ∈ G := (mem_filter.mp hp).2
    have hW0 : W v ≠ 0 := (mem_filter.mp hG).2.1
    have hWH : ((W v).divisors.card : ℝ) ≤ H := (mem_filter.mp hG).2.2.2
    let QW := Q.filter (fun q => q ∣ W v)
    let DW := D.filter (fun d => d ∣ W v)
    have hQW : (QW.card : ℝ) ≤ H := by
      have hsub : QW ⊆ (W v).divisors := fun q hq =>
        Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, hW0⟩
      exact (show (QW.card : ℝ) ≤ ((W v).divisors.card : ℝ) by
        exact_mod_cast card_le_card hsub).trans hWH
    have hDW : (DW.card : ℝ) ≤ H := by
      have hsub : DW ⊆ (W v).divisors := fun d hd =>
        Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hW0⟩
      exact (show (DW.card : ℝ) ≤ ((W v).divisors.card : ℝ) by
        exact_mod_cast card_le_card hsub).trans hWH
    have hDrow (q : ℕ) (hq : q ∈ Q) :
        (∑ d ∈ D, ∑ n₂ ∈ A, F q d p.1 n₂ p.2) ≤
          if q ∣ W v then (DW.card : ℝ) * B else 0 := by
      by_cases hqv : q ∣ W v
      · rw [if_pos hqv]
        calc
          _ ≤ ∑ d ∈ D, if d ∣ W v then B else 0 := by
            apply sum_le_sum
            intro d hd
            by_cases hdv : d ∣ W v
            · rw [if_pos hdv]
              exact hclass q d p.1 p.2 hq hd
            · rw [if_neg hdv]
              apply le_of_eq
              refine sum_eq_zero fun n₂ _ => ?_
              exact if_neg (fun h => hdv ((dvd_mul_left d q).trans h.2.1))
          _ = _ := by rw [← sum_filter]; simp [DW]
      · rw [if_neg hqv]
        apply le_of_eq
        refine sum_eq_zero fun d _ => sum_eq_zero fun n₂ _ => ?_
        exact if_neg (fun h => hqv ((dvd_mul_right q d).trans h.2.1))
    calc
      _ ≤ ∑ q ∈ Q, if q ∣ W v then (DW.card : ℝ) * B else 0 := sum_le_sum hDrow
      _ = (QW.card : ℝ) * ((DW.card : ℝ) * B) := by rw [← sum_filter]; simp [QW]
      _ ≤ H * (H * B) := mul_le_mul hQW (mul_le_mul_of_nonneg_right hDW hB)
        (mul_nonneg (Nat.cast_nonneg _) hB) hH
      _ = _ := by ring
  have hSCard : (S.card : ℝ) ≤ (E.card : ℝ) * H := by
    have hfibre (v : ℕ) (hv : v ∈ G) :
        ((S.filter (fun p => p.1 * p.2 = v)).card : ℝ) ≤ H := by
      have hsub : S.filter (fun p => p.1 * p.2 = v) ⊆ v.divisorsAntidiagonal := by
        intro p hp
        obtain ⟨hpS, hpv⟩ := mem_filter.mp hp
        obtain ⟨hpA, hpM⟩ := mem_product.mp (mem_filter.mp hpS).1
        have hlow : a.U ≤ (p.1 : ℝ) :=
          (Nat.le_ceil a.U).trans (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hpA).1).1)
        have hpApos : 0 < p.1 := by
          exact_mod_cast (show (0 : ℝ) < p.1 from zero_lt_one.trans_le (hU.trans hlow))
        have hvpos : 0 < v := hpv ▸ Nat.mul_pos hpApos (smoothMajorantCarrier_pos hV hpM)
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨hpv, hvpos.ne'⟩
      have hvdiv : ((S.filter (fun p => p.1 * p.2 = v)).card : ℝ) ≤
          (v.divisors.card : ℝ) := by
        have h := card_le_card hsub
        rw [← Nat.map_div_right_divisors, card_map] at h
        exact_mod_cast h
      exact hvdiv.trans (mem_filter.mp hv).2.2.1
    calc
      _ = ∑ _p ∈ S, (1 : ℝ) := by simp
      _ = ∑ v ∈ G, ∑ _p ∈ S.filter (fun p => p.1 * p.2 = v), (1 : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to (s := S) (t := G) (g := fun p => p.1 * p.2)
          (fun _ hp => (mem_filter.mp hp).2) (fun _ => (1 : ℝ))).symm
      _ ≤ ∑ _v ∈ G, H := by
        exact sum_le_sum (fun v hv => by simpa using hfibre v hv)
      _ = (G.card : ℝ) * H := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        exact_mod_cast card_le_card (show G ⊆ E from filter_subset _ _)) hH
  have hreorder :
      (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ M, F q d n₁ n₂ m) =
        ∑ p ∈ A ×ˢ M, ∑ q ∈ Q, ∑ d ∈ D, ∑ n₂ ∈ A, F q d p.1 n₂ p.2 := by
    calc
      _ = ∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ m ∈ M, ∑ n₂ ∈ A, F q d n₁ n₂ m :=
        sum_congr rfl (fun q _ => sum_congr rfl (fun d _ =>
          sum_congr rfl (fun n₁ _ => sum_comm)))
      _ = ∑ t ∈ Q ×ˢ D, ∑ p ∈ A ×ˢ M, ∑ n₂ ∈ A, F t.1 t.2 p.1 n₂ p.2 := by
        rw [sum_product]
        refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => ?_
        rw [sum_product]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_product _ _ _)
  have hrestrict :
      (∑ p ∈ A ×ˢ M, ∑ q ∈ Q, ∑ d ∈ D, ∑ n₂ ∈ A, F q d p.1 n₂ p.2) =
        ∑ p ∈ S, ∑ q ∈ Q, ∑ d ∈ D, ∑ n₂ ∈ A, F q d p.1 n₂ p.2 := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 * p.2 ∈ G
    · rw [if_pos hp]
    · rw [if_neg hp]
      refine sum_eq_zero fun q _ => sum_eq_zero fun d _ => sum_eq_zero fun n₂ _ => ?_
      exact if_neg (fun h => hp (hmark h))
  change (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ M, F q d n₁ n₂ m) ≤ _
  rw [hreorder, hrestrict]
  calc
    _ ≤ ∑ _p ∈ S, B * H^2 := sum_le_sum hrow
    _ = (S.card : ℝ) * (B * H^2) := by simp
    _ ≤ ((E.card : ℝ) * H) * (B * H^2) :=
      mul_le_mul_of_nonneg_right hSCard (mul_nonneg hB (sq_nonneg H))
    _ = _ := by change _ = B * H^3 * (E.card : ℝ); ring

end
end ImbalancedChen.Part3.M001
