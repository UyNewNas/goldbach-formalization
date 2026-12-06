import ImbalancedChen.P3BRetainedMovingMeshOrder
import ImbalancedChen.P5ZU1011OriginalSixteenArithmeticProducts
import ImbalancedChen.P5ZU1011OriginalSixteenNearCapBoxProfiles

/-! Original common-mesh W endpoint inputs for the actual marked tuple.

The W endpoint inputs on the original common logarithmic mesh.  At the
retained moving consumer, `tail` is exactly
`[q.2, q.1] ++ d.primeFactorsList.reverse`; `htail` is the conclusion of
`actual_retained_moving_rough_support`, with `rowZ` unfolded.  The mesh
and the tail occurrences are unchanged.  `padding` is instantiated by
the existing `endpointPadding wPolicy B eta` by the actual consumer.

This proves the six previously explicit padding/order inputs to
`retained_moving_W_beta_groups`.  It does not assert mesh coverage,
coefficient constancy, wall payment or a signed distribution estimate.
-/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

open Classical U11Integral
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenArithmeticProducts U1011OriginalSixteenNearCapBoxProfiles
open P5U1011JointOverlap

/-- The actual marked tuple and its literal retained tail license the
original W ordering and padded-head prerequisites on one common mesh.
In particular, equality of fine labels is allowed, and no arbitrary
choice of separately inflated endpoints is used. -/
theorem actual_retained_moving_W_mesh_inputs {N m : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : Four} (ht : t ∈ jointSelector N E)
    (B : Box) (eta : ℚ) (heta : 0 < eta)
    (hvalid : B.Valid) (hpositive : 0 < B.lo 3)
    (htest : wholeBoxEligibleTest wPolicy B = true)
    (hbox : coordinates N t ∈ B.region)
    (tail : List ℕ)
    (htail : ∀ q ∈ tail, Nat.Prime q ∧
      (q : ℝ) < (N : ℝ) ^ (cutoffExponent wPolicy B eta : ℝ))
    (a : Fin 4 → Fin (m + 1)) (c : Fin tail.length → Fin (m + 1))
    (ha : coordinates N t ∈ logPrimeMeshCell 0 1 m a)
    (hc : actualPrimeTupleLog N (fun r : Fin tail.length => tail[r.val]'r.isLt) ∈
      logPrimeMeshCell 0 1 m c)
    (padding : ℝ) (hmesh : logPrimeMeshStep 0 1 m ≤ padding) :
    let u := logPrimeMeshHi 0 1 m a
    let v := logPrimeMeshHi 0 1 m c
    (∀ i, (B.lo i : ℝ) ≤ u i) ∧
      (∀ i, u i ≤ (B.hi i : ℝ) + padding) ∧
      0 ≤ u 2 ∧ u 1 ≤ u 0 ∧ u 3 ≤ u 2 ∧
      (∀ i, v i ≤ u 2) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have hlogN := Real.log_pos hn
  have hanti := (coordinates_strictAnti hN ht).antitone
  have hxi : (0 : ℚ) < xi wPolicy B eta :=
    (rational_parameters wPolicy B eta hvalid hpositive htest heta).2.2.2.1
  have hcutQ : cutoffExponent wPolicy B eta ≤ B.lo 3 :=
    (min_le_left _ _).trans (sub_le_self _ hxi.le)
  have hcut : (cutoffExponent wPolicy B eta : ℝ) ≤ coordinates N t 2 := by
    have hcut' : (cutoffExponent wPolicy B eta : ℝ) ≤ (B.lo 3 : ℝ) := by
      exact_mod_cast hcutQ
    exact hcut'.trans ((hbox.1 3).trans (hanti (by decide : (2 : Fin 4) ≤ 3)))
  have hlate (i : Fin tail.length) :
      actualPrimeTupleLog N (fun r : Fin tail.length => tail[r.val]'r.isLt) i ≤
        coordinates N t 2 := by
    obtain ⟨hp, hz⟩ := htail _ (List.getElem_mem i.isLt)
    have hlog := Real.log_lt_log (Nat.cast_pos.mpr hp.pos) hz
    rw [Real.log_rpow hn0] at hlog
    have hsmall : Real.log ((tail[i.val]'i.isLt : ℕ) : ℝ) / Real.log (N : ℝ) <
        (cutoffExponent wPolicy B eta : ℝ) :=
      (div_lt_iff₀ hlogN).mpr hlog
    exact hsmall.le.trans hcut
  exact retained_moving_W_common_mesh_inputs (coordinates N t)
    (actualPrimeTupleLog N (fun r : Fin tail.length => tail[r.val]'r.isLt))
    a c ha hc (fun i => (B.lo i : ℝ)) (fun i => (B.hi i : ℝ)) hbox.1 hbox.2
    (hanti (by decide : (0 : Fin 4) ≤ 1))
    (hanti (by decide : (2 : Fin 4) ≤ 3)) hlate padding hmesh

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
