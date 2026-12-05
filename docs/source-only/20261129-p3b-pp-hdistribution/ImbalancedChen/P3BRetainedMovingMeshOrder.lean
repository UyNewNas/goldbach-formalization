import ImbalancedChen.LogPrimeBoxMesh

/-! The common-mesh geometry used by the retained moving W
endpoint consumer.  This is only an endpoint-order and padding supplier;
the actual marked/rough coordinates and their source bounds are supplied
by the separate arithmetic specialization. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

/-- The original half-open common mesh preserves the two W head orders
and the late-slot ceiling, while charging exactly one mesh step to the
head padding. Equal labels keep their original occurrences. -/
theorem retained_moving_W_common_mesh_inputs {r m : ℕ}
    (x : Fin 4 → ℝ) (y : Fin r → ℝ)
    (a : Fin 4 → Fin (m + 1)) (c : Fin r → Fin (m + 1))
    (hx : x ∈ logPrimeMeshCell 0 1 m a)
    (hy : y ∈ logPrimeMeshCell 0 1 m c)
    (lo hi : Fin 4 → ℝ)
    (hlo : ∀ i, lo i ≤ x i) (hhi : ∀ i, x i ≤ hi i)
    (h10 : x 1 ≤ x 0) (h32 : x 3 ≤ x 2) (hlate : ∀ i, y i ≤ x 2)
    (padding : ℝ) (hmesh : logPrimeMeshStep 0 1 m ≤ padding) :
    let u := logPrimeMeshHi 0 1 m a
    let v := logPrimeMeshHi 0 1 m c
    (∀ i, lo i ≤ u i) ∧
      (∀ i, u i ≤ hi i + padding) ∧
      0 ≤ u 2 ∧ u 1 ≤ u 0 ∧ u 3 ≤ u 2 ∧
      (∀ i, v i ≤ u 2) := by
  intro u v
  have hfront := mem_logPrimeMeshCell.mp hx
  have hrough := mem_logPrimeMeshCell.mp hy
  have hmono := logPrimeMeshPoint_mono (by norm_num : (0 : ℝ) ≤ 1) m
  have hupper (i j : Fin (m + 1)) (s t : ℝ)
      (his : logPrimeMeshPoint 0 1 m i.val ≤ s)
      (htj : t < logPrimeMeshPoint 0 1 m (j.val + 1))
      (hst : s ≤ t) :
      logPrimeMeshPoint 0 1 m (i.val + 1) ≤
        logPrimeMeshPoint 0 1 m (j.val + 1) := by
    have hij : i.val ≤ j.val := by
      by_contra h
      have hji : j.val + 1 ≤ i.val := by omega
      have hsep := hmono hji
      exact (not_lt_of_ge (hsep.trans (his.trans hst))) htj
    exact hmono (Nat.succ_le_succ hij)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hlo i).trans (hfront i).2.le
  · intro i
    change logPrimeMeshHi 0 1 m a i ≤ hi i + padding
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add ((hfront i).1.trans (hhi i)) hmesh
  · exact (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a 2).1.trans
      (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m a 2).2.1.le
  · exact hupper (a 1) (a 0) _ _ (hfront 1).1 (hfront 0).2 h10
  · exact hupper (a 3) (a 2) _ _ (hfront 3).1 (hfront 2).2 h32
  · intro i
    exact hupper (c i) (a 2) _ _ (hrough i).1 (hfront 2).2 (hlate i)

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
