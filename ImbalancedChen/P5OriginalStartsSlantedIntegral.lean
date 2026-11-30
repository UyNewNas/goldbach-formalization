import ImbalancedChen.P5OriginalStartsSlantedRestore
import ImbalancedChen.FirstExitFrontierTupleReindex
import ImbalancedChen.ActualPrimeOwnCubeAffineIntegral
import ImbalancedChen.ActualRosserLowerLimit

/-! F073: exact actual restored-start sum on a fixed positive slanted
region. The source's geometric checks replace the old free frontier
admissibility premise; only the actual inherited third-cap bound is
still needed. -/
namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical BigOperators
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open Filter Topology

/-- The actual rank-four mask; the restored continuation freezes it at
the fourth ancestor, and never recomputes the mask on a descendant. -/
def slabPick (N : ℕ) (R : Set (Fin 4 → ℝ)) (pre : List ℕ) : Bool :=
  decide (primeHistoryLogCoordinates (N:ℝ) 4 pre ∈ R)

private theorem tuple_history4 (p : Fin 4 → ℕ) :
    (List.ofFn p).reverse = [p 3,p 2,p 1,p 0] := by rfl

private theorem tuple_history_inverse (p : Fin 4 → ℕ) :
    primeHistoryTuple 4 (List.ofFn p).reverse = p := by
  apply List.ofFn_injective
  rw [primeHistoryTuple_ofFn (by simp),List.reverse_reverse]

private theorem slabPick_tuple (N : ℕ) (R : Set (Fin 4 → ℝ)) (p : Fin 4 → ℕ) :
    slabPick N R (List.ofFn p).reverse = true ↔ actualPrimeTupleLog N p ∈ R := by
  simp only [slabPick,decide_eq_true_eq,primeHistoryLogCoordinates_eq_actualPrimeTupleLog,
    tuple_history_inverse]

/-- On a selected slab the exact old fourth candidate sum equals the
ordinary prime-box residual sum, with no unproved parent-frontier
matching condition. The old third-cap inequality is deliberately explicit. -/
theorem rawFullStart_restored_slab_eq {depth m : ℕ} (P : CapPlan depth m)
    (a b seed r c : ℝ) (N : ℕ) (hN : 1 < N) (R : Set (Fin 4 → ℝ))
    (hR : ∀ t ∈ R, t ∈ logPrimeBox (fun _ => r) (fun _ => (19/125:ℝ)) ∧
      StrictAnti t ∧ 2*t 0 < seed ∧ t 0+3*t 1 < seed ∧
        t 0+3*t 1 < c ∧ primeTupleOwnCubeForm (k:=3) t < c)
    (hOld : ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => r) (fun _ => (19/125:ℝ)),
      actualPrimeTupleLog N p ∈ R →
      (integerTrace P a b seed N [p 2,p 1,p 0]).cap ≤
        (physicalWord N [p 2,p 1,p 0]).sum+3*coordinate N (p 3)) :
    let old := retainEven P a b seed N
    (rawFullStart N (cutoffH N) (restoredStartRetain old (slabPick N R)
      (fun _ => (N:ℝ)^c)) - rawFullStart N (cutoffH N) old) *
        Real.log (N:ℝ) / singularSeries N =
      actualPrimeBoxOwnCubeMinusSum 3 N (commonCap N) r (19/125) c R := by
  dsimp only
  let old := retainEven P a b seed N
  let pick := slabPick N R
  let Q : List ℕ → ℝ := fun _ => (N:ℝ)^c
  let h : ℕ → ℝ := fun p => 1/((p:ℝ)-1)
  let carrier := roughPrimeUniverse N (commonCap N) 0 (cutoffH N)
  have hNr : 1 < (N:ℝ) := by exact_mod_cast hN
  have hadm : ∀ frontier ∈ firstExitDepthFrontier 3 (evenFirstExitPolicy old)
        h [] true 1 carrier,
      ∀ candidate ∈ firstExitNextSelectionCandidates h frontier.selectedPrefix
          frontier.positive frontier.mass frontier.remaining,
      restoreFlag old pick candidate.selectedPrefix = true →
      ordinaryRosserPrefixAdmissible true (Q candidate.selectedPrefix) frontier.selectedPrefix := by
    intro f hf d hd hs
    obtain ⟨hlen,hsort,_,_,_,_,_,hprime⟩ :=
      actualPrimeNextSelection_geometry 3 (evenFirstExitPolicy old) N (commonCap N)
        (cutoffH N) f hf d hd
    let p := primeHistoryTuple 4 d.selectedPrefix
    have he : (List.ofFn p).reverse = d.selectedPrefix :=
      primeHistoryTuple_reverse_ofFn hlen
    have hpick : pick d.selectedPrefix = true := by
      simp only [restoreFlag,Bool.and_eq_true] at hs
      exact hs.1
    have hregion : actualPrimeTupleLog N p ∈ R := by
      apply (slabPick_tuple N R p).mp
      rw [he]
      exact hpick
    have hp : ∀ i, (p i).Prime := by
      intro i
      apply hprime
      rw [← he,List.mem_reverse]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have hanti := (actualPrimeTupleLog_strictAnti_iff hN p (fun i => (hp i).pos)).mp
      (hR _ hregion).2.1
    have htwo : coordinate N (p 0)+3*coordinate N (p 1)<c :=
      (hR _ hregion).2.2.2.2.1
    have hfour : coordinate N (p 0)+coordinate N (p 1)+coordinate N (p 2)+
        3*coordinate N (p 3)<c := by
      have hh := (hR _ hregion).2.2.2.2.2
      simp [primeTupleOwnCubeForm,Fin.sum_univ_four,actualPrimeTupleLog,
        Fin.last] at hh
      unfold coordinate
      linarith only [hh]
    have hfull := restore_history_admissible N (p 0) (p 1) (p 2) (p 3)
      hNr (hp 3) (hanti (by decide : (2:Fin 4)<3))
      (hanti (by decide : (1:Fin 4)<2)) (hanti (by decide : (0:Fin 4)<1)) c htwo hfour
    have hfull' : ordinaryRosserPrefixAdmissible true (Q d.selectedPrefix)
        d.selectedPrefix := by
      rw [← he,tuple_history4]
      exact hfull
    obtain ⟨before,q,after,_,heq⟩ := (mem_firstExitNextSelectionCandidates_iff _ _ _ _ _ d).mp hd
    have ht : d.selectedPrefix.tail = f.selectedPrefix := by rw [heq]; rfl
    have htail : ordinaryRosserPrefixAdmissible true (Q d.selectedPrefix)
        d.selectedPrefix.tail := by
      rw [← he,tuple_history4] at hsort hfull' ⊢
      exact ordinaryRosserPrefixAdmissible_tail true _ _ _ (hp 3) hsort hfull'
    rwa [ht] at htail
  have hraw := rawFullStart_restoration_eq N (cutoffH N) old pick Q hadm
  let F : List ℕ → ℝ := fun pre => if restoreFlag old pick pre = true then
      actualOwnCubeGatedMinusDensity N (commonCap N) Q pre else 0
  have hflat : rawFullStart N (cutoffH N) (restoredStartRetain old pick Q) -
      rawFullStart N (cutoffH N) old =
      ∑ p ∈ firstExitFrontierTuples 3 (evenFirstExitPolicy old) carrier,
        (∏ i, h (p i)) * F (List.ofFn p).reverse := by
    rw [← firstExitFrontierCandidates_history_sum_eq_tuple_sum 3 (evenFirstExitPolicy old)
      h carrier (roughPrimeUniverse_nodup N (commonCap N) 0 (cutoffH N)) F]
    rw [hraw]
    simp only [firstExitFrontierCandidates,mul_ite,mul_zero,F]
    generalize firstExitDepthFrontier 3 (evenFirstExitPolicy old) h [] true 1 carrier = states
    induction states with
    | nil => rfl
    | cons f fs ih =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
          List.sum_append,ih,h]
  let T := firstExitFrontierTuples 3 (evenFirstExitPolicy old) carrier
  let B := actualPrimeBoxTuples N (fun _ : Fin 4 => r) (fun _ => (19/125:ℝ))
  have hcut : cutoffH N ≤ (commonCap N:ℝ) := Nat.le_ceil _
  have hfilter : T.filter (fun p => actualPrimeTupleLog N p ∈ R) =
      B.filter (fun p => actualPrimeTupleLog N p ∈ R) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hreg⟩
      have ht := (mem_actualPrimeFrontierTuples_iff_of_cutoff_le_cap 3
        (evenFirstExitPolicy old) N (commonCap N) 0 (cutoffH N) hcut p).mp hp
      exact ⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).2
        ⟨fun i => ⟨(ht.2.1 i).1,(ht.2.1 i).2.1⟩,(hR _ hreg).1⟩,hreg⟩
    · rintro ⟨hp,hreg⟩
      have ht := mem_actualPrimeBoxTuples_iff.mp hp
      have hg := hR _ hreg
      refine ⟨(mem_actualPrimeFrontierTuples_iff_of_cutoff_le_cap 3
        (evenFirstExitPolicy old) N (commonCap N) 0 (cutoffH N) hcut p).2
        ⟨(actualPrimeTupleLog_strictAnti_iff hN p (fun i => (ht i).1.pos)).mp hg.2.1,
          fun i => ⟨(ht i).1,(ht i).2.1,by positivity,(ht i).2.2.2⟩,?_⟩,hreg⟩
      change FirstExitValidSelection (evenFirstExitPolicy old) [] true [p 0,p 1,p 2]
      exact restore_parent_valid P a b seed N _ _ _ hg.2.2.1 hg.2.2.2.1
  change (rawFullStart N (cutoffH N) (restoredStartRetain old pick Q) -
    rawFullStart N (cutoffH N) old) * Real.log (N:ℝ) / singularSeries N = _
  rw [hflat,Finset.sum_mul,Finset.sum_div]
  change (∑ p ∈ T, ((∏ i, h (p i)) * F (List.ofFn p).reverse) *
    Real.log (N:ℝ) / singularSeries N) = _
  unfold actualPrimeBoxOwnCubeMinusSum
  calc
    _ = ∑ p ∈ T, (∏ i, h (p i)) *
      (if actualPrimeTupleLog N p ∈ R then actualPrimeTupleOwnCubeMinus N (commonCap N) c p else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hg : actualPrimeTupleLog N p ∈ R
        · have hB : p ∈ B := (Finset.mem_filter.mp
            (hfilter ▸ Finset.mem_filter.mpr ⟨hp,hg⟩)).1
          have hrej := old_fourth_exit_not_retained P a b seed N (p 3) [p 2,p 1,p 0]
            (by simp) (hOld p hB hg)
          have hflag : restoreFlag old pick (List.ofFn p).reverse = true := by
            change (slabPick N R (List.ofFn p).reverse && !old (List.ofFn p).reverse) = true
            rw [(slabPick_tuple N R p).mpr hg, tuple_history4]
            simp [old,hrej]
          have hh := actualPrimeTupleOwnCubeMinus_primeHistoryTuple N (commonCap N) c
            (k:=3) (history:=(List.ofFn p).reverse) (by simp)
          rw [tuple_history_inverse] at hh
          simp only [F,hflag,if_true,hg,hh,Q]
          ring
        · have hflag : restoreFlag old pick (List.ofFn p).reverse ≠ true := by
            intro ht
            simp only [restoreFlag,Bool.and_eq_true] at ht
            exact hg ((slabPick_tuple N R p).mp ht.1)
          simp only [F,if_neg hflag,if_neg hg,mul_zero,zero_mul,zero_div]
    _ = _ := by
      simp_rw [mul_ite,mul_zero]
      rw [← Finset.sum_filter,← Finset.sum_filter,hfilter]

/-- Actual F073 on any fixed legal affine slab with the stated old
third-cap bound eventually. No integral-limit premise is supplied. -/
theorem tendsto_rawFullStart_restored_slab {depth m rdim : ℕ} (P : CapPlan depth m)
    (a b seed r c : ℝ) (hr : 0<r) (hrh : r<19/125)
    (L : Fin rdim → (Fin 4 → ℝ) →L[ℝ] ℝ) (v : Fin rdim → ℝ) (hL : ∀ j,L j≠0)
    (hR : ∀ t ∈ primeAffineGateRegion L v,
      t ∈ logPrimeBox (fun _ => r) (fun _ => (19/125:ℝ)) ∧
      StrictAnti t ∧ 2*t 0 < seed ∧ t 0+3*t 1 < seed ∧
        t 0+3*t 1 < c ∧ primeTupleOwnCubeForm (k:=3) t < c)
    (hOld : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N},
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => r) (fun _ => (19/125:ℝ)),
      actualPrimeTupleLog N p ∈ primeAffineGateRegion L v →
      (integerTrace P a b seed N [p 2,p 1,p 0]).cap ≤
        (physicalWord N [p 2,p 1,p 0]).sum+3*coordinate N (p 3)) :
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (retainEven P a b seed N) (slabPick N (primeAffineGateRegion L v))
          (fun _ => (N:ℝ)^c)) -
        rawFullStart N (cutoffH N) (retainEven P a b seed N)) *
          Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (primeOwnCubeAffineIntegral r (19/125) c L v)) := by
  have hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N},
      (N:ℝ)^(19/125:ℝ) ≤ (commonCap N:ℝ) :=
    Filter.Eventually.of_forall (fun N => Nat.le_ceil _)
  apply (tendsto_actualPrimeBoxOwnCubeMinusSum_affineGates 3 r (19/125) c
    hr hrh L v hL commonCap hcap).congr'
  filter_upwards [hOld,(eventually_gt_atTop (1:ℕ)).filter_mono inf_le_left] with N hO hN
  exact (rawFullStart_restored_slab_eq P a b seed r c N hN _ hR hO).symm

/-- Exact F073 integrand on the manuscript's clipped first-interval
slab; the Mertens and Rosser amplitudes cancel, and there is no extra
old residual or factorial. -/
theorem slanted_integral_source_formula {rdim : ℕ}
    (r c : ℝ) (hr : 0 < r)
    (L : Fin rdim → (Fin 4 → ℝ) →L[ℝ] ℝ) (v : Fin rdim → ℝ)
    (hR : ∀ t ∈ primeAffineGateRegion L v,
      t ∈ logPrimeBox (fun _ => r) (fun _ => (19/125:ℝ)) ∧
        2 < (c-∑ i,t i)/t 3 ∧ (c-∑ i,t i)/t 3 < 3) :
    primeOwnCubeAffineIntegral r (19/125) c L v =
      ∫ t in primeAffineGateRegion L v,
        4*(Real.log ((c-∑ i,t i)/t 3-1)/((c-∑ i,t i)/t 3)) /
          (t 0*t 1*t 2*t 3^2) := by
  have hpos (t : Fin 4 → ℝ) (ht : t ∈ primeAffineGateRegion L v) (i : Fin 4) :
      0<t i := hr.trans_le (mem_logPrimeBox.mp (hR t ht).1 i).1
  have hgate (t : Fin 4 → ℝ) (ht : t ∈ primeAffineGateRegion L v) :
      primeTupleOwnCubeForm (k:=3) t < c := by
    have hh := (lt_div_iff₀ (hpos t ht 3)).mp (hR t ht).2.1
    change (∑ i,t i)+2*t 3<c
    linarith
  unfold primeOwnCubeAffineIntegral
  have he : logPrimeBox (fun _ : Fin 4 => r) (fun _ => (19/125:ℝ)) ∩
      primeAffineGateRegion (primeOwnCubeGateForms L) (primeOwnCubeGateBounds c v) =
        primeAffineGateRegion L v := by
    ext t
    rw [Set.mem_inter_iff,mem_primeOwnCubeGateRegion]
    exact ⟨fun ht => ht.2.2,fun ht => ⟨(hR t ht).1,hgate t ht,ht⟩⟩
  rw [he]
  apply MeasureTheory.setIntegral_congr_fun (measurableSet_primeAffineGateRegion L v)
  intro t ht
  have hs := (hR t ht).2
  dsimp only
  rw [primeTupleMinusProfile_of_ownCube (k:=3) (hpos t ht 3) (hgate t ht).le]
  change (2*Real.exp (-Real.eulerMascheroniConstant)/t 3) *
    MathlibNt.SieveTheory.suzukiContinuousLowerFactor ((c-∑ i,t i)/t 3) *
      (∏ i,1/t i) = _
  rw [suzukiContinuousLowerFactor_firstInterval_eq _ hs.1.le (by linarith [hs.2]),
    Real.exp_neg,Fin.prod_univ_four]
  field_simp [ne_of_gt (hpos t ht 0),ne_of_gt (hpos t ht 1),
    ne_of_gt (hpos t ht 2),ne_of_gt (hpos t ht 3)]
  ring


end
end ImbalancedChen.P5OriginalStartsCommonBetaCount

