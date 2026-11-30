import ImbalancedChen.P3BCausalTailSignedPayment
import ImbalancedChen.Part3ActualAttachedRoughFrontier
import ImbalancedChen.Part3ActualSmallAttachmentSupport

/-! Only the actual active high physical moduli are left in F042.
The old policy is unchanged on their entire causal history, including
all earlier decisions. Reuse the old frontier and full-square proof
instead of building new coefficient factorization machinery. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Classical Finset Set
open scoped BigOperators List
open Part3 Part3.ActualAttachedRoughFrontier Part3.ActualCompactAllRankSupport

private theorem tail_append {h : ℝ} {N : ℕ} {pre : List ℕ}
    (ht : isTail h N pre) (later : List ℕ) :
    isTail h N (later++pre) := by
  refine ⟨by simp only [List.length_append]; have := ht.1; omega,?_⟩
  rw [rosserAncestor_append 3 later pre ht.1]
  exact ht.2

private theorem valid_old_of_nonTail (e h : ℝ) (mesh N : ℕ)
    (chosen pre : List ℕ) (positive : Bool)
    (hnt : ¬isTail h N (chosen.reverse++pre))
    (hv : FirstExitValidSelection (policy e h mesh N) pre positive chosen) :
    FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h mesh N)
      pre positive chosen := by
  induction chosen generalizing pre positive with
  | nil => trivial
  | cons p ps ih =>
    have hfinal : ¬isTail h N (ps.reverse++p::pre) := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hnt
    have hpre : ¬isTail h N (p::pre) := fun ht=>hfinal (tail_append ht ps.reverse)
    refine ⟨?_,ih (p::pre) (!positive) hfinal hv.2⟩
    simpa only [policy,if_neg hpre] using hv.1

/-- Every remaining active modulus keeps the original small factor
and exact original compact rho value, and has rough rank >=3.
The chosen history is the literal sublist of the actual rough carrier. -/
theorem remaining_original_selection
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ)
    (hN : 1<N) (heps : epsilon ≤ 1/384) {q : ℕ}
    (hq : q ∈ remainingModuli e h epsilon mesh N cap) :
    ∃ s : ℕ, ∃ chosen : List ℕ,
      s ∈ actualSmallRosserSupport N (cap N) ((N:ℝ)^(epsilon^2)) ∧
      (s:ℝ)<(N:ℝ)^epsilon ∧ q=s*chosen.prod ∧
      chosen <+ roughPrimeUniverse N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ∧
      3 ≤ chosen.length ∧ ¬isTail h N chosen.reverse ∧
      FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h mesh N) [] true chosen ∧
      rho e h epsilon mesh N cap q =
        actualExtendedThirdCompactRho e h mesh N (cap N)
          ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ((N:ℝ)^epsilon) q := by
  obtain ⟨_,hcut,hne⟩ := mem_filter.mp hq
  let w := (N:ℝ)^(epsilon^2)
  let z := (N:ℝ)^thirdPrefixRho
  let L := (N:ℝ)^epsilon
  let old := actualExtendedThirdCompactUpperPolicy e h mesh N
  let new := policy e h mesh N
  obtain ⟨s,hs,d,hd,hprod,hsL,hc⟩ :=
    actualSmallRoughRho_ne_zero_factors (new false) N (cap N) w z L hne
  have hret : d ∈ firstExitRetainedModuli new (roughPrimeUniverse N (cap N) w z) := by
    rw [←UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
      new (policy_even e h mesh N)]
    exact hd
  obtain ⟨chosen,hsub,hv,hD⟩ :=
    (mem_firstExitRetainedModuli_iff_validSelection new (roughPrimeUniverse N (cap N) w z) d).mp hret
  have hqprod : q=s*chosen.prod := by rw [hD,hprod]
  have hsort := (roughPrimeUniverse_pairwise_gt N (cap N) w z).sublist hsub
  have hpr (p : ℕ) (hp : p ∈ chosen) : p.Prime := mem_roughPrimeUniverse_prime (hsub.subset hp)
  have hnot : ¬isTail h N chosen.reverse := by
    intro ht
    have hqLt := retained_tail_attached_lt e h epsilon mesh N hN heps hsL ht
      (by simpa only [List.reverse_reverse] using hv)
      (by simpa only [List.pairwise_reverse] using hsort)
      (fun p hp=> (hpr p (by simpa only [List.mem_reverse] using hp)).one_lt.le)
    rw [List.prod_reverse,←hqprod] at hqLt
    exact (not_le_of_gt hcut) (Nat.le_floor hqLt.le)
  have hold : FirstExitValidSelection old [] true chosen :=
    valid_old_of_nonTail e h mesh N chosen [] true (by simpa only [List.append_nil] using hnot) hv
  have hdold : d ∈ fixedRoughSupport (old false) N (cap N) w z := by
    rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
      old (actualExtendedThirdCompactUpperPolicy_even e h mesh N)]
    exact (mem_firstExitRetainedModuli_iff_validSelection old _ d).mpr ⟨chosen,hsub,hold,hD⟩
  have hcoeff : fixedRoughCoefficient (new false) N (cap N) w z d =
      fixedRoughCoefficient (old false) N (cap N) w z d := by
    unfold fixedRoughCoefficient oddFirstExitRetainedCoefficient
    have hd' : d ∈ oddFirstExitRetainedModuli (new false) (fun _=>1) (roughPrimeUniverse N (cap N) w z) := hd
    have hdold' : d ∈ oddFirstExitRetainedModuli (old false) (fun _=>1) (roughPrimeUniverse N (cap N) w z) := hdold
    rw [if_pos hd',if_pos hdold']
  have hsame : rho e h epsilon mesh N cap q =
        actualExtendedThirdCompactRho e h mesh N (cap N) w z L q := by
    change actualSmallRoughRho (new false) N (cap N) w z L q =
      actualSmallRoughRho (old false) N (cap N) w z L q
    rw [hprod]
    unfold actualSmallRoughRho
    rw [smallRoughRho_mul
      (fun _ h=>actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ h)
      (fun _ h=>fixedRoughSupport_roughPrimeSupportedAt _ _ _ _ _ h)
      _ _ _ hs hd,
      smallRoughRho_mul
      (fun _ h=>actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ h)
      (fun _ h=>fixedRoughSupport_roughPrimeSupportedAt _ _ _ _ _ h)
      _ _ _ hs hdold]
    simp only [smallRoughPairCoefficient,signAttachedCoefficient,hcoeff]
  have hlen : 3 ≤ chosen.length := by
    by_contra hbad
    have hn : (1:ℝ)<N := by exact_mod_cast hN
    have hn0 := zero_lt_one.trans hn
    have hz : 1 ≤ z := Real.one_le_rpow hn.le (by norm_num [thirdPrefixRho])
    have hp := List.prod_map_le_prod_map₀ (s:=chosen)
      (fun p : ℕ => (p:ℝ)) (fun _ : ℕ=>z)
      (fun _ _=>by positivity)
      (fun p hp=>(mem_roughPrimeUniverse_upper (hsub.subset hp)).le)
    have hp' : (chosen.prod:ℝ) ≤ z^chosen.length := by
      simpa only [List.map_const',List.prod_replicate,actualNatList_cast_prod] using hp
    have hrough : (chosen.prod:ℝ) ≤ (N:ℝ)^(2*thirdPrefixRho) := by
      calc
        _ ≤ z^2 := hp'.trans (pow_le_pow_right₀ hz (by omega))
        _ = _ := by unfold z; rw [pow_two,←Real.rpow_add hn0,two_mul]
    have hlt : (q:ℝ)<(N:ℝ)^(191/384:ℝ) := by
      rw [hqprod,Nat.cast_mul]
      calc
        _ ≤ (N:ℝ)^epsilon*(N:ℝ)^(2*thirdPrefixRho) :=
          mul_le_mul hsL.le hrough (by positivity) (by positivity)
        _ = (N:ℝ)^(epsilon+2*thirdPrefixRho) := (Real.rpow_add hn0 _ _).symm
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num [thirdPrefixRho]; linarith)
    exact (not_le_of_gt hcut) (Nat.le_floor hlt.le)
  exact ⟨s,chosen,hs,hsL,hqprod,hsub,hlen,hnot,hold,hsame⟩

/-- Reuse the original full-square supplier on every remaining high
modulus, with the unchanged old coefficient and literal frozen level.
The level is NOT claimed to satisfy the medium factorization gates. -/
theorem remaining_attached_full_squares
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ)
    (hN : 1 < N) (he0 : 0 ≤ e) (he : e ≤ 1/1000)
    (heps : epsilon ≤ e) (hmesh : actualExtendedThirdDyadicStep mesh ≤ e/2)
    {q : ℕ} (hq : q ∈ remainingModuli e h epsilon mesh N cap) :
    ∃ (s : ℕ) (chosen : List ℕ),
      s ∈ actualSmallRosserSupport N (cap N) ((N:ℝ)^(epsilon^2)) ∧
      (s:ℝ) < (N:ℝ)^epsilon ∧ q=s*chosen.prod ∧
      chosen <+ roughPrimeUniverse N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ∧
      3 ≤ chosen.length ∧ ¬isTail h N chosen.reverse ∧
      actualDwellSupport
        ((N:ℝ)^(actualExtendedThirdCompactCellLevel e h mesh
          (primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 chosen.reverse)) + epsilon))
        (s::chosen) ∧
      rho e h epsilon mesh N cap q =
        actualExtendedThirdCompactRho e h mesh N (cap N)
          ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ((N:ℝ)^epsilon) q := by
  obtain ⟨s,chosen,hs,hsL,hprod,hsub,hlen,hnt,hvalid,hsame⟩ :=
    remaining_original_selection e h epsilon mesh N cap hN (by linarith) hq
  let w := (N:ℝ)^(epsilon^2)
  let z := (N:ℝ)^thirdPrefixRho
  let carrier := roughPrimeUniverse N (cap N) w z
  let old := actualExtendedThirdCompactUpperPolicy e h mesh N
  let t := primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 chosen.reverse)
  let lam := actualExtendedThirdCompactCellLevel e h mesh t
  obtain ⟨state,hstate,hselected⟩ :=
    valid_selection_frontier_witness old (fun _=>1) hsub [] true 1 hvalid
  simp only [List.length_nil,zero_add] at hstate
  simp only [List.append_nil] at hselected
  have hsort : (carrier.reverse++([]:List ℕ)).Pairwise (· < ·) := by
    simpa only [List.append_nil,List.pairwise_reverse] using
      roughPrimeUniverse_pairwise_gt N (cap N) w z
  have hprime : ∀ p∈carrier,p.Prime := fun p hp=>mem_roughPrimeUniverse_prime hp
  have hstate3 : 3 ≤ state.selectedPrefix.length := by
    rw [hselected,List.length_reverse]
    exact hlen
  have hadm := (mem_firstExitDepthFrontier_thirdCapped_valid
    (actualExtendedThirdCompactInitialPolicy e mesh N)
    (actualExtendedThirdCompactRawLevel e h mesh N) chosen.length (fun _=>1)
    [] carrier true 1 (by simp) rfl hprime hsort state hstate).1 hstate3
  rw [hselected] at hadm
  have hfull : actualDwellSupport ((N:ℝ)^lam) chosen := by
    apply upper_set_dwell_support chosen
      (fun p hp=>hprime p (hsub.subset hp))
      ((roughPrimeUniverse_pairwise_gt N (cap N) w z).sublist hsub)
    simpa only [actualExtendedThirdCompactRawLevel,List.toFinset_reverse,Bool.false_eq_true,if_false] using hadm.2
  have hlam : e ≤ lam := by
    by_cases hactive : actualExtendedThirdCompactActive e h mesh N (rosserAncestor 3 chosen.reverse)
    · obtain ⟨j,hj,ht⟩ := hactive
      change e ≤ actualExtendedThirdCompactCellLevel e h mesh t
      rw [actualExtendedThirdCompactCellLevel_on_cell hj ht]
      exact Part3.ActualSmallAttachmentSupport.actual_compact_level_ge_e he0
        (by linarith : e≤1/384) hmesh hj ht
    · change e ≤ actualExtendedThirdCompactCellLevel e h mesh t
      rw [actualExtendedThirdCompactCellLevel_outside]
      · norm_num [thirdPrefixTheta]; linarith
      · intro j hj ht
        exact hactive ⟨j,hj,ht⟩
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  exact ⟨s,chosen,hs,hsL,hprod,hsub,hlen,hnt,
    Part3.ActualSmallAttachmentSupport.dwell_prepend_small_power hn s chosen hsL.le
      (heps.trans hlam) hfull,hsame⟩

/-- An actual admitted first stop, not a hypothetical wall clearance,
forces the owner of the third prefix to be retained. Alignment of the
tail threshold with the same mesh makes every non-tail owner compact. -/
private theorem compact_owner_of_selection
    (e h : ℝ) (mesh N cap : ℕ) (w : ℝ)
    (hN : 1 < N) (k : ℕ) (halign : h=(k:ℝ)*actualExtendedThirdDyadicStep mesh)
    (chosen : List ℕ)
    (hsub : chosen <+ roughPrimeUniverse N cap w ((N:ℝ)^thirdPrefixRho))
    (hlen : 3 ≤ chosen.length)
    (hnt : ¬isTail h N chosen.reverse)
    (hvalid : FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h mesh N) [] true chosen) :
    actualExtendedThirdCompactActive e h mesh N (rosserAncestor 3 chosen.reverse) := by
  cases chosen with
  | nil => simp at hlen
  | cons p0 rest =>
    cases rest with
    | nil => simp at hlen
    | cons p1 rest =>
      cases rest with
      | nil => simp at hlen
      | cons p2 tail =>
        let H := [p2,p1,p0]
        have hanc : rosserAncestor 3 (p0::p1::p2::tail).reverse=H := by
          simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
          change rosserAncestor 3 (tail.reverse++H)=H
          rw [rosserAncestor_append 3 tail.reverse H (by simp [H]),
            rosserAncestor_self_of_length 3 H (by rfl)]
        have hfirst := hvalid.1
        simp only [Bool.not_true] at hfirst
        rw [actualExtendedThirdCompactUpperPolicy_through_two e h mesh N false [p0] (by simp)] at hfirst
        have hp0 : p0.Prime := mem_roughPrimeUniverse_prime (hsub.subset (by simp))
        have hp1 : p1.Prime := mem_roughPrimeUniverse_prime (hsub.subset (by simp))
        have hp2 : p2.Prime := mem_roughPrimeUniverse_prime (hsub.subset (by simp))
        have hstop := ((actualExtendedThirdCompactInitialPolicy_first_iff e mesh N p0 hp0.pos).mp hfirst).2
        obtain ⟨i,hiLo,hiHi,hiStop⟩ := hstop
        let t := primeHistoryLogCoordinates (N:ℝ) 3 H
        have hlog0 : t 0=primeHistoryLogCoordinates (N:ℝ) 1 [p0] 0 := rfl
        have hn : (1:ℝ)<N := by exact_mod_cast hN
        have hprime : ∀ p∈H,p.Prime := by
          intro p hp
          simp only [H,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl
          · exact hp2
          · exact hp1
          · exact hp0
        have hsort : H.Pairwise (· < ·) := by
          have hs := (roughPrimeUniverse_pairwise_gt N cap w ((N:ℝ)^thirdPrefixRho)).sublist hsub
          have h01 : p1<p0 := (List.pairwise_cons.mp hs).1 p1 (by simp)
          have h02 : p2<p0 := (List.pairwise_cons.mp hs).1 p2 (by simp)
          have h12 : p2<p1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 p2 (by simp)
          simp [H,h01,h02,h12]
        have htpos := primeHistoryLogCoordinates_pos (N:ℝ) hn (show H.length=3 by rfl) hprime
        have horder := primeHistoryLogCoordinates_strictAnti (N:ℝ) hn (show H.length=3 by rfl)
          (fun p hp=>(hprime p hp).pos) hsort
        have ht : t∈actualExtendedThirdClosedOrder :=
          ⟨(htpos 2).le,(horder (show (1:Fin 3)<2 by decide)).le,
            (horder (show (0:Fin 3)<1 by decide)).le⟩
        have hx : t 0 < thirdPrefixRho := by
          rw [hlog0]
          exact hiHi.trans_le (actualExtendedThirdDyadic_bounds mesh (fun _=>i) 0).2.2
        obtain ⟨j,hj⟩ := exists_actualExtendedThirdOwnedCell (m:=mesh) ht hx
        have hj0 := hj.1 0 (mem_univ _)
        have hji : j 0=i := by
          have hp : 0 ≤ (2:ℝ)^mesh := by positivity
          have hr : 0 ≤ thirdPrefixRho := by norm_num [thirdPrefixRho]
          have hti : actualExtendedThirdDyadicLo mesh (fun _=>i) 0 ≤ t 0 ∧
              t 0 < actualExtendedThirdDyadicHi mesh (fun _=>i) 0 := by
            rw [hlog0]; exact ⟨hiLo,hiHi⟩
          apply Fin.ext
          by_contra heq
          rcases lt_or_gt_of_ne heq with hlt|hlt
          · have hs : actualExtendedThirdDyadicHi mesh j 0 ≤
                actualExtendedThirdDyadicLo mesh (fun _=>i) 0 := by
              apply div_le_div_of_nonneg_right _ hp
              apply mul_le_mul_of_nonneg_left _ hr
              exact_mod_cast Nat.succ_le_of_lt hlt
            exact (not_lt_of_ge hs) (hti.1.trans_lt hj0.2)
          · have hs : actualExtendedThirdDyadicHi mesh (fun _=>i) 0 ≤
                actualExtendedThirdDyadicLo mesh j 0 := by
              apply div_le_div_of_nonneg_right _ hp
              apply mul_le_mul_of_nonneg_left _ hr
              exact_mod_cast Nat.succ_le_of_lt hlt
            exact (not_lt_of_ge hs) (hj0.1.trans_lt hti.2)
        have hret : j∈actualExtendedThirdRetainedCells e mesh := by
          refine mem_actualExtendedThirdRetainedCells.mpr ⟨⟨t,actualExtendedThirdOwnedCell_subset_physicalCell _ _ hj⟩,?_⟩
          simpa only [actualExtendedThirdDyadicHi,hji] using hiStop
        have hthird : h ≤ t 2 := by
          by_contra hbad
          apply hnt
          refine ⟨by simpa only [List.length_reverse] using hlen,?_⟩
          rw [hanc]
          exact lt_of_not_ge hbad
        have hlo : h ≤ actualExtendedThirdDyadicLo mesh j 2 := by
          have hd : 0 < actualExtendedThirdDyadicStep mesh := actualExtendedThirdDyadicStep_pos mesh
          have hLo : actualExtendedThirdDyadicLo mesh j 2 =
              ((j 2).val:ℝ)*actualExtendedThirdDyadicStep mesh := by
            unfold actualExtendedThirdDyadicLo actualExtendedThirdDyadicStep
            ring
          by_contra hbad
          have hlt : ((j 2).val:ℝ) < k := by
            rw [hLo,halign,not_le] at hbad
            exact lt_of_not_ge (fun hn => (not_lt_of_ge (mul_le_mul_of_nonneg_right hn hd.le)) hbad)
          have hjk : (j 2).val+1 ≤ k := by
            have hh : (j 2).val < k := by exact_mod_cast hlt
            omega
          have hhi : actualExtendedThirdDyadicHi mesh j 2 ≤ h := by
            rw [actualExtendedThirdDyadicHi_eq_lo_add_step,hLo,halign]
            calc
              _ = (((j 2).val:ℝ)+1)*actualExtendedThirdDyadicStep mesh := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hd.le
          exact (not_lt_of_ge (hhi.trans hthird)) (hj.1 2 (mem_univ _)).2
        rw [hanc]
        exact ⟨j,mem_filter.mpr ⟨hret,hlo⟩,hj⟩

/-- Every unpaid modulus has a retained physical compact owner once the
tail threshold is aligned. Thus the inactive global fallback is absent
from the actual high-modulus support, not merely negligible on average. -/
theorem remaining_compact_owner
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ)
    (hN : 1 < N) (heps : epsilon ≤ 1/384) (k : ℕ)
    (halign : h=(k:ℝ)*actualExtendedThirdDyadicStep mesh)
    {q : ℕ} (hq : q ∈ remainingModuli e h epsilon mesh N cap) :
    ∃ (s : ℕ) (chosen : List ℕ) (j : ActualExtendedThirdDyadicLabel mesh),
      s ∈ actualSmallRosserSupport N (cap N) ((N:ℝ)^(epsilon^2)) ∧
      (s:ℝ)<(N:ℝ)^epsilon ∧ q=s*chosen.prod ∧
      chosen <+ roughPrimeUniverse N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ∧
      3 ≤ chosen.length ∧ j∈actualExtendedThirdCompactCells e h mesh ∧
      primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 chosen.reverse) ∈
        actualExtendedThirdOwnedCell mesh j ∧
      rho e h epsilon mesh N cap q =
        actualExtendedThirdCompactRho e h mesh N (cap N)
          ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ((N:ℝ)^epsilon) q := by
  obtain ⟨s,chosen,hs,hsL,hprod,hsub,hlen,hnt,hvalid,hsame⟩ :=
    remaining_original_selection e h epsilon mesh N cap hN heps hq
  obtain ⟨j,hj,ht⟩ := compact_owner_of_selection e h mesh N (cap N) _ hN k halign
    chosen hsub hlen hnt hvalid
  exact ⟨s,chosen,j,hs,hsL,hprod,hsub,hlen,hj,ht,hsame⟩

end
end ImbalancedChen.P3BCausalTailBV
