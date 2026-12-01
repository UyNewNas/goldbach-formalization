import ImbalancedChen.P3BCausalTailBV
import ImbalancedChen.OrdinaryRosserContinuation

/-! The literal causal tail is a lower Rosser continuation after the
third selection. The inherited first cube is NEVER tested at the new cap. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open scoped Classical List BigOperators
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

private theorem evenListLength_eq (xs : List ℕ) :
    evenListLength xs = decide (Even xs.length) := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [evenListLength,ih,List.length_cons,Nat.even_add_one,decide_not]

/-- On an admitted lower residual history, the next even test is
equivalent to precisely its own cube, not another inherited test. -/
private theorem lower_next_ownCube {R : ℝ} {pre : List ℕ} {q : ℕ}
    (hpre : ordinaryRosserPrefixAdmissible true R pre)
    (hq : q.Prime) (hsort : (q::pre).Pairwise (· < ·))
    (he : Even (q::pre).length) :
    ordinaryRosserPrefixAdmissible true R (q::pre) ↔
      (((q::pre).prod:ℕ):ℝ)*(q:ℝ)^2 < R := by
  have hmin := (List.pairwise_cons.mp hsort).1
  have hnot : q∉pre.toFinset := fun hqmem => (lt_irrefl q) (hmin q (List.mem_toFinset.mp hqmem))
  have hnd := (List.pairwise_cons.mp hsort).2.nodup
  have hprod : pre.toFinset.prod id=pre.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) hnd
  have hfil : (insert q pre.toFinset).filter (fun p=>q≤p)=insert q pre.toFinset :=
    Finset.filter_eq_self.mpr (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact le_rfl
      · exact (hmin p (List.mem_toFinset.mp hp)).le)
  have hcard : Even (insert q pre.toFinset).card := by
    rw [Finset.card_insert_of_notMem hnot,List.toFinset_card_of_nodup hnd]
    simpa only [List.length_cons] using he
  constructor
  · intro h
    have ht : LowerAdmissibleSet R (insert q pre.toFinset) := by
      simpa [List.toFinset_cons] using h.2
    have hv := ht q (Finset.mem_insert_self _ _) (by rwa [hfil])
    rw [hfil,Finset.prod_insert hnot,id_eq,hprod] at hv
    simpa only [List.prod_cons] using hv
  · intro hcube
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq.one_lt.le
    have hsq : (1:ℝ)≤(q:ℝ)^2 := by nlinarith
    refine ⟨(le_mul_of_one_le_right (by positivity) hsq).trans_lt hcube,?_⟩
    simp only [List.toFinset_cons]
    intro p hp hpc
    rcases Finset.mem_insert.mp hp with rfl|hp
    · rw [hfil,Finset.prod_insert hnot,id_eq,hprod]
      simpa only [List.prod_cons] using hcube
    · have hn : ¬p≤q := not_le.mpr (hmin p (List.mem_toFinset.mp hp))
      have hf : (insert q pre.toFinset).filter (fun r=>p≤r)=
          pre.toFinset.filter (fun r=>p≤r) := by simp [Finset.filter_insert,hn]
      rw [hf] at hpc ⊢
      exact (show LowerAdmissibleSet R pre.toFinset by simpa using hpre.2) p hp hpc

/-- Appending smaller factors preserves the actual third ancestor. -/
private theorem tail_append {h : ℝ} {N : ℕ} {base : List ℕ}
    (ht : isTail h N base) (later : List ℕ) :
    isTail h N (later++base) := by
  refine ⟨by simp only [List.length_append]; have := ht.1; omega,?_⟩
  rw [rosserAncestor_append 3 later base ht.1]
  exact ht.2

/-- Exact residual tree identity, with actual incoming negative sign.
The auxiliary pre is a *residual* history, not the old rank-three
history, so its admissibility does not recheck the old first cube. -/
private theorem tail_poly_aux
    (e h : ℝ) (mesh N : ℕ) (base : List ℕ)
    (ht : isTail h N base) (hP : (0:ℝ)<(base.prod:ℕ))
    (g : ℕ→ℝ) (carrier pre : List ℕ) (b : Bool) (mass : ℝ)
    (hpre : ordinaryRosserPrefixAdmissible true ((N:ℝ)^tailCap/(base.prod:ℝ)) pre)
    (hsign : b=evenListLength pre)
    (hprime : ∀ p∈carrier,p.Prime)
    (hlevel : ∀ p∈carrier,(p:ℝ)<(N:ℝ)^tailCap/(base.prod:ℝ))
    (hsort : (carrier.reverse++pre).Pairwise (· < ·)) :
    firstExitRetainedPolynomial (policy e h mesh N) g (pre++base) (!b) mass carrier =
      -firstExitRetainedPolynomial
        (ordinaryRosserRetainedPolicy true ((N:ℝ)^tailCap/(base.prod:ℝ)))
        g pre b mass carrier := by
  let R := (N:ℝ)^tailCap/(base.prod:ℝ)
  induction carrier generalizing pre b mass with
  | nil => cases b <;> simp [firstExitRetainedPolynomial]
  | cons q qs ih =>
    have hsort' : (qs.reverse++q::pre).Pairwise (· < ·) := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hsort
    have hskip : (qs.reverse++pre).Pairwise (· < ·) :=
      hsort'.sublist ((List.Sublist.refl qs.reverse).append ((List.Sublist.refl pre).cons q))
    have hnext := (List.pairwise_append.mp hsort').2.1
    have hqp := hprime q (by simp)
    have ht' : isTail h N ((q::pre)++base) := tail_append ht _
    have htest : policy e h mesh N b ((q::pre)++base)=
        ordinaryRosserRetainedPolicy true R (!b) (q::pre) := by
      cases b with
      | true =>
        have he := ordinaryParityRosserPolicy_eq_full_on_valid_prefix true R pre true q
          hpre hsign hqp (fun _ => hlevel q (by simp)) hnext
        simpa only [Bool.not_true,ordinaryParityRosserPolicy_lower_odd,policy_even] using he
      | false =>
        have hodd : ¬Even pre.length := by
          rw [evenListLength_eq] at hsign
          exact of_decide_eq_false hsign.symm
        have heven : Even (q::pre).length := by
          rw [List.length_cons,Nat.even_add_one]
          exact hodd
        apply Bool.eq_iff_iff.mpr
        rw [policy_tail_odd e h mesh N _ ht']
        change _ ↔ decide (ordinaryRosserPrefixAdmissible true R (q::pre))=true
        rw [decide_eq_true_eq,lower_next_ownCube hpre hqp hnext heven]
        rw [List.prod_append,Nat.cast_mul]
        simp only [List.cons_append,List.headD_cons]
        rw [lt_div_iff₀ hP]
        rw [mul_right_comm]
    have hpr : ∀ p∈qs,p.Prime := fun p hp=>hprime p (by simp [hp])
    have hlev : ∀ p∈qs,(p:ℝ)<R := fun p hp=>hlevel p (by simp [hp])
    change policy e h mesh N b ((q::pre)++base)=ordinaryRosserRetainedPolicy true ((N:ℝ)^tailCap/(base.prod:ℝ)) (!b) (q::pre) at htest
    simp only [firstExitRetainedPolynomial,Bool.not_not,←List.cons_append]
    rw [htest]
    rw [ih pre b mass hpre hsign hpr hlev hskip]
    by_cases ha : ordinaryRosserRetainedPolicy true ((N:ℝ)^tailCap/(base.prod:ℝ)) (!b) (q::pre)=true
    · simp only [if_pos ha]
      have hnew : ordinaryRosserPrefixAdmissible true R (q::pre) := of_decide_eq_true ha
      have hsg : (!b)=evenListLength (q::pre) := by rw [hsign]; rfl
      have heq := ih (q::pre) (!b) (mass*g q) hnew hsg hpr hlev hsort'
      simp only [Bool.not_not] at heq
      rw [heq]
      ring
    · simp only [if_neg ha,add_zero]

/-- Raw full-carrier rank-three tail is exactly the original negative
prime mass times the literal lower density at the new quotient level. -/
theorem tail_continuation_actualDensity
    (e h : ℝ) (mesh N cap : ℕ) (base : List ℕ)
    (ht : isTail h N base) (hP : (0:ℝ)<(base.prod:ℕ))
    (y mass : ℝ) (hy : 1≤y) (hR : y<(N:ℝ)^tailCap/(base.prod:ℝ)) :
    firstExitRetainedPolynomial (policy e h mesh N)
        (fun p=>1/((p:ℝ)-1)) base false mass (roughPrimeUniverse N cap 0 y) =
      -mass*actualSmallRosserMinusDensity N cap y ((N:ℝ)^tailCap/(base.prod:ℝ)) := by
  let R := (N:ℝ)^tailCap/(base.prod:ℝ)
  have hR1 : 1<R := hy.trans_lt hR
  have h := tail_poly_aux e h mesh N base ht hP (fun p=>1/((p:ℝ)-1))
    (roughPrimeUniverse N cap 0 y) [] true mass
    (ordinaryRosserPrefixAdmissible_nil true hR1) rfl
    (fun p hp => mem_roughPrimeUniverse_prime hp)
    (fun p hp => (mem_roughPrimeUniverse_upper hp).trans hR)
    (by simpa only [List.append_nil,List.pairwise_reverse] using
      roughPrimeUniverse_pairwise_gt N cap 0 y)
  simp only [List.nil_append,Bool.not_true] at h
  rw [h]
  have hmul : firstExitRetainedPolynomial (ordinaryRosserRetainedPolicy true R)
      (fun p=>1/((p:ℝ)-1)) [] true mass (roughPrimeUniverse N cap 0 y) =
        mass * firstExitRetainedPolynomial (ordinaryRosserRetainedPolicy true R)
          (fun p=>1/((p:ℝ)-1)) [] true 1 (roughPrimeUniverse N cap 0 y) := by
    have h := firstExitRetainedPolynomial_ordinaryRosser_continuation true R []
      (roughPrimeUniverse N cap 0 y) (ordinaryRosserPrefixAdmissible_nil true hR1)
      (by simp) (by simp) (by simp) (fun p=>1/((p:ℝ)-1)) true mass
    simpa only [List.length_nil,ordinaryRosserResidualLower,show Even (0:ℕ) by decide,if_true,
      List.prod_nil,Nat.cast_one,div_one,signedTreeCoefficient_true] using h
  rw [hmul,firstExitRetainedPolynomial_eq_actualSmallRosserDensity true N cap y R hR1]
  change -(mass*actualSmallRosserMinusDensity N cap y R) = -mass*actualSmallRosserMinusDensity N cap y R
  ring

end
end ImbalancedChen.P3BCausalTailBV
