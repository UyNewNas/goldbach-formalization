import ImbalancedChen.Part3ProperPowerOriginalChart
import ImbalancedChen.Part3ProperPowerResidualPayment

/-! F043.9.rev1: original-coordinate band cardinality, with the
occupied chart's actual padded box. No condition is imposed on a
coupled HB-factor product. The mixed moment is a separate obligation. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Use the same labelled tuple type as the real PP supplier. A band
is a finite set of values of one original slot, not of its HB factors. -/
theorem capBox_card_le (k P : ℕ) (U : Fin k → ℕ) (i : Fin k)
    (C : Finset ℕ) (T : Finset (Fin k → Fin (P + 1)))
    (hU : ∀ t ∈ T, ∀ j, (t j).val ≤ U j)
    (hC : ∀ t ∈ T, (t i).val ∈ C) :
    T.card ≤ C.card * ∏ j ∈ Finset.univ.erase i, (U j + 1) := by
  let S (j : Fin k) : Finset ℕ :=
    if j = i then C else Finset.range (U j + 1)
  have hmem (t : T) (j : Fin k) : (t.val j).val ∈ S j := by
    by_cases hji : j = i
    · subst j
      simpa only [S, if_pos rfl] using hC t.val t.property
    · simpa only [S, if_neg hji] using
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hU t.val t.property j))
  let encode : T → (j : Fin k) → S j := fun t j => ⟨(t.val j).val, hmem t j⟩
  have hinj : Function.Injective encode := by
    intro t u h
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact congrArg (fun f : (j : Fin k) → S j => (f j).val) h
  have hcard : T.card ≤ ∏ j : Fin k, (S j).card := by
    simpa only [Fintype.card_coe, Fintype.card_pi] using
      Fintype.card_le_of_injective encode hinj
  have hprod : (∏ j : Fin k, (S j).card) =
      C.card * ∏ j ∈ Finset.univ.erase i, (U j + 1) := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun j => (S j).card) (Finset.mem_univ i)]
    congr 1
    · simp [S]
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [S, if_neg (Finset.mem_erase.mp hj).1, Finset.card_range]
  rwa [hprod] at hcard

/-- A relative band plus one endpoint error on a nonempty original chart.
The count hypothesis is supplied by the integer interval length; the
padded volume is supplied by originalChart_geometry_of_witness. -/
theorem capBox_card_le_relative (k P : ℕ) (U : Fin k → ℕ) (i : Fin k)
    (C : Finset ℕ) (T : Finset (Fin k → Fin (P + 1)))
    (hU : ∀ t ∈ T, ∀ j, (t j).val ≤ U j)
    (hC : ∀ t ∈ T, (t i).val ∈ C)
    {delta r V : ℝ} (hd : 0 ≤ delta) (hr : 0 < r)
    (hlower : r ≤ ((U i + 1 : ℕ) : ℝ))
    (hwidth : (C.card : ℝ) ≤ 4 * delta * ((U i + 1 : ℕ) : ℝ) + 1)
    (hvolume : (∏ j : Fin k, ((U j + 1 : ℕ) : ℝ)) ≤ V) :
    (T.card : ℝ) ≤ (4 * delta + 1 / r) * V := by
  let A : ℝ := ((U i + 1 : ℕ) : ℝ)
  let B : ℝ := ∏ j ∈ Finset.univ.erase i, ((U j + 1 : ℕ) : ℝ)
  have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hAr : r ≤ A := hlower
  have hrec : 1 ≤ A / r := (le_div_iff₀ hr).mpr (by simpa using hAr)
  have hvol : A * B ≤ V := by
    dsimp [A, B]
    rw [Finset.mul_prod_erase Finset.univ
      (fun j : Fin k => ((U j + 1 : ℕ) : ℝ)) (Finset.mem_univ i)]
    exact hvolume
  have hcnt : (T.card : ℝ) ≤ (C.card : ℝ) * B := by
    dsimp [B]
    exact_mod_cast capBox_card_le k P U i C T hU hC
  calc
    _ ≤ (C.card : ℝ) * B := hcnt
    _ ≤ (4 * delta * A + 1) * B := mul_le_mul_of_nonneg_right hwidth hB
    _ ≤ (4 * delta * A + A / r) * B :=
      mul_le_mul_of_nonneg_right (add_le_add_right hrec _) hB
    _ = (4 * delta + 1 / r) * (A * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)

/-- Original exact-product diagonal: no evaluation at zero difference. -/
theorem capBox_diagonal_card_le (k P N : ℕ) (hN : N ≠ 0)
    (T : Finset (Fin k → Fin (P + 1))) :
    (T.filter (fun t => labelledProduct t = N)).card ≤ N.divisors.card ^ k := by
  apply le_trans (Finset.card_le_card (show T.filter (fun t => labelledProduct t = N) ⊆
    (Finset.univ : Finset (Fin k → Fin (P + 1))).filter
      (fun t => labelledProduct t = N) from by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩))
  exact card_labelledProduct_fibre_le k P N hN

#print axioms capBox_card_le
#print axioms capBox_card_le_relative
#print axioms capBox_diagonal_card_le
end
end ImbalancedChen.Part3.F043V4
