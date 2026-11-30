import ImbalancedChen.P5ActualHBDyadicProductWindow

/-! Boundedly many right-closed owners contain the product of fixed
original complementary occurrences. -/

namespace ImbalancedChen.P3BActualComplementaryBlockBank

open Finset
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicProductWindow

def complementaryBlockBank (D L : ℕ) : Finset Block :=
  let k := Nat.log2 (D - 1)
  insert .unit ((Icc k (k + L)).image Block.dyadic)

theorem complementaryBlockBank_card_le (D L : ℕ) :
    (complementaryBlockBank D L).card ≤ L + 2 := by
  let k := Nat.log2 (D - 1)
  have hCard : (Icc k (k + L)).card = L + 1 := by
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ((Icc k (k + L)).image Block.dyadic).card + 1 := card_insert_le _ _
    _ ≤ (Icc k (k + L)).card + 1 := Nat.add_le_add_right card_image_le 1
    _ = _ := by rw [hCard]

theorem owner_mem_complementaryBlockBank {D L p : ℕ} (hD : 0 < D)
    (hLo : D ≤ p) (hHi : p ≤ 2^L * D) :
    owner p ∈ complementaryBlockBank D L := by
  by_cases hp1 : p = 1
  · simp [hp1, owner, complementaryBlockBank]
  let k := Nat.log2 (D - 1)
  let j := Nat.log2 (p - 1)
  have hp : 0 < p := hD.trans_le hLo
  have hOwn : 2^j < p ∧ p ≤ 2^(j + 1) := by
    simpa only [owner, if_neg hp1, Owns, j] using owner_owns hp
  have hDRange (hD1 : D ≠ 1) : 2^k < D ∧ D ≤ 2^(k + 1) := by
    simpa only [owner, if_neg hD1, Owns, k] using owner_owns hD
  have hDHi : D ≤ 2^(k + 1) := by
    by_cases hD1 : D = 1
    · exact hD1.le.trans (Nat.one_le_pow _ _ (by norm_num))
    · exact (hDRange hD1).2
  have hjLo : k ≤ j := by
    by_cases hD1 : D = 1
    · simp [k, hD1]
    by_contra! hlt
    have hPow : (2 : ℕ)^(j + 1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ((hDRange hD1).1.trans_le (hLo.trans (hOwn.2.trans hPow))).false
  have hjHi : j ≤ k + L := by
    by_contra! hlt
    have hPow : (2 : ℕ)^(L + (k + 1)) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpPow : p ≤ (2 : ℕ)^(L + (k + 1)) := by
      rw [pow_add]
      exact hHi.trans (Nat.mul_le_mul_left _ hDHi)
    exact (hOwn.1.trans_le (hpPow.trans hPow)).false
  unfold complementaryBlockBank
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hjLo, hjHi⟩, by simp [owner, hp1, j]⟩

theorem owner_mem_complementaryBlockBank_of_owns {bs : List Block} {ps : List ℕ}
    (hOwn : List.Forall₂ Owns bs ps) :
    owner ps.prod ∈ complementaryBlockBank (bs.map lower).prod bs.length := by
  obtain ⟨hLo, hHi⟩ := owns_product_window hOwn
  apply owner_mem_complementaryBlockBank _ hLo hHi
  apply List.prod_pos
  intro d hd
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
  exact lower_pos b

end ImbalancedChen.P3BActualComplementaryBlockBank
