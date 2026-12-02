import ImbalancedChen.P5OriginalLowerSourceTable
import ImbalancedChen.P5OriginalLockedF072F074
import ImbalancedChen.P5OriginalSourceBankCertifiedGain

/-! F072/F073/F075 on the same formula-generated causal lower table.
No new numerical computation and no claimed F043 distribution bound. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators Topology
open Filter Topology MeasureTheory
open P2OriginalLowerSelectedCapConstructor (Code BranchTable prefixCode)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2PhysicalIncomingPrefixCells
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount

theorem originalLowerSource_cap3_le {m : ℕ} (S : CompactStart)
    (e : ℚ) (rho : ℝ) (he : 0 < e) (hrho : 0 ≤ rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (code : Code m) (lo hi x : Fin 5 → ℝ)
    (hbox : inBox (boxOfCode S (prefixCode 3 code)) x)
    (hx : ∀ i : Fin 5, i.val < 3 → lo i ≤ x i ∧ x i ≤ hi i) :
    cap3 S (originalLowerSourceTable S m e rho) rho code ≤ thirdBoxUpper lo hi := by
  let c := prefixCode 3 code
  have hseed : baselineCap rho ≤ thirdBoxUpper lo hi :=
    (show baselineCap rho ≤ 249/448 by unfold baselineCap; linarith).trans (le_max_left _ _)
  have heR : (0:ℝ) < e := by exact_mod_cast he
  have hcap (k : ℕ) (hk : lowerSourceIndex S 3 c e (baselineCap rho) = some k) :
      (lowerSourceCap S c e k : ℝ) ≤ thirdBoxUpper lo hi := by
    by_cases hw : k = 32
    · subst k
      obtain ⟨ha,hphys,_⟩ := lowerSource_selected_W S c e he _ hk
      rw [hphys]
      exact (P2OriginalLowerWCover.W_physical_lt_restoreThirdEnvelope S c e he
        hmesh ha x lo hi hbox (hx 2 (by decide)).1).le
    · have hm := (Finset.mem_filter.mp (lowerSourceIndex_some S 3 c e _ k hk).1).2.1
      unfold lowerSourceEligible at hm
      rw [if_neg hw] at hm
      have hk' : k ∈ ({1,3,5,6,7} : Finset ℕ) := by
        rcases hm.2 with h|h|h
        · exact h.2
        · exact False.elim ((by decide : (3 : Fin 6) ≠ 4) h.1)
        · exact False.elim ((by decide : (3 : Fin 6) ≠ 5) h.1)
      let I := lowerSourceMask k
      have hl : (∑ i ∈ I, ((boxOfCode S c).lo i : ℝ)) ≤ ∑ i ∈ I, x i :=
        Finset.sum_le_sum (fun i _ => (hbox i).1)
      have hh : (∑ i ∈ I,x i) ≤ ∑ i ∈ I, ((boxOfCode S c).hi i : ℝ) :=
        Finset.sum_le_sum (fun i _ => (hbox i).2)
      have hv := third_tent_le_boxUpper lo hi x I (lowerSource_third_mask k hk') hx
      apply le_trans _ hv
      unfold lowerSourceCap
      rw [if_neg hw]
      push_cast
      change min ((1+∑ i ∈ I, ((boxOfCode S c).lo i : ℝ))/2)
        (min ((32-34*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ)))/39)
          (57/64-3*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ))/2)) - 2*(e:ℝ) ≤ _
      apply le_min
      · linarith [min_le_left ((1+∑ i ∈ I, ((boxOfCode S c).lo i : ℝ))/2)
          (min ((32-34*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ)))/39)
          (57/64-3*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ))/2))]
      · have hp := (min_le_right ((1+∑ i ∈ I, ((boxOfCode S c).lo i : ℝ))/2)
          (min ((32-34*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ)))/39)
          (57/64-3*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ))/2))).trans (min_le_right _ _)
        linarith
  unfold cap3 checkedCap checkedChoice
  simp only [show (3 : Fin 6).val = 3 from rfl]
  rw [originalLowerSourceTable_third_row]
  change (match lowerSourceRow S 3 c e (baselineCap rho) with
    | none => CapChoice.inherit 2
    | some (candidate,argument) =>
      if branchGates S 3 (baselineCap rho) candidate c then
        CapChoice.fresh candidate argument else CapChoice.inherit 2).freeze (baselineCap rho) ≤ _
  unfold lowerSourceRow
  cases hidx : lowerSourceIndex S 3 c e (baselineCap rho) with
  | none => simpa [CapChoice.freeze] using hseed
  | some k =>
      have h := hcap k hidx
      simp only [Option.map_some]
      split_ifs
      · exact h
      · exact hseed


theorem actual_originalLowerSource_third_trace_le {m : ℕ} (S : CompactStart) (e : ℚ) (rho : ℝ) (he : 0<e) (hrho : 0≤rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (N p1 p2 p3 : ℕ) (lo hi : Fin 5 → ℝ)
    (hcoords : ∀ p ∈ [p1,p2,p3],
      coordinate N p ∈ Set.Icc (S.epsilon:ℝ) (startCutoff S.start:ℝ))
    (hx : ∀ i : Fin 5, i.val<3 →
      lo i ≤ (![coordinate N p1,coordinate N p2,coordinate N p3,
        (startCutoff S.start:ℝ),(startCutoff S.start:ℝ)] : Fin 5 → ℝ) i ∧
      (![coordinate N p1,coordinate N p2,coordinate N p3,
        (startCutoff S.start:ℝ),(startCutoff S.start:ℝ)] : Fin 5 → ℝ) i ≤ hi i) :
    (integerTrace (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon:ℝ) (startCutoff S.start:ℝ)
      (P2OriginalLowerCompactStartCapConstructor.baselineCap rho) N [p3,p2,p1]).cap ≤
      thirdBoxUpper lo hi := by
  let T := originalLowerSourceTable S m e rho
  let P := P2OriginalLowerCompactStartCapConstructor.compactPlan S T rho
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let seed := P2OriginalLowerCompactStartCapConstructor.baselineCap rho
  let H := integerTrace P a b seed N [p2,p1]
  let x : Fin 5 → ℝ := ![coordinate N p1,coordinate N p2,coordinate N p3,b,b]
  let code := P2OriginalLowerCompactTraceBinding.codeAt S m 3
    [coordinate N p1,coordinate N p2,coordinate N p3]
  have hlen : H.word.length=2 := by simp [H,physicalWord]
  have hcap : H.cap=seed := by
    simp [H,integerTrace,physicalWord,run,step,root,planChoice,CapChoice.freeze]
  have hw : H.word++[coordinate N p3] =
      [coordinate N p1,coordinate N p2,coordinate N p3] := by simp [H,physicalWord]
  have hab : a≤b := by
    have hh : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by
      exact_mod_cast S.epsilon_lt_start
    exact hh.le
  have hmem : ∀ i : Fin 5, x i∈Set.Icc a b := by
    intro i
    fin_cases i
    · exact hcoords p1 (by simp)
    · exact hcoords p2 (by simp)
    · exact hcoords p3 (by simp)
    · exact ⟨hab,le_rfl⟩
    · exact ⟨hab,le_rfl⟩
  have hcode : ∀ i : Fin 5, (prefixCode 3 code i).1=exponentCode a b m (x i) := by
    intro i
    fin_cases i <;>
      simp [code,P2OriginalLowerCompactTraceBinding.codeAt,incomingCode,
        physicalCode,marked,prefixCode,x,a,b,exponentCode]
  have hbox : inBox (P2OriginalLowerCompactStartCapConstructor.boxOfCode S
      (prefixCode 3 code)) x := by
    apply P2OriginalLowerCompactStartCapConstructor.inBox_of_exponentCodes
    intro i
    rw [hcode i]
    exact exponentCode_membership (hmem i)
  change (integerTrace P a b seed N (p3::[p2,p1])).cap ≤ _
  rw [integerTrace_cons]
  change (step P a b H (coordinate N p3)).cap ≤ _
  rw [P2OriginalLowerCompactTraceBinding.compact_step_three_cap S T rho
    (coordinate N p3) H hlen hcap,hw]
  exact originalLowerSource_cap3_le S e rho he hrho hmesh code lo hi x hbox hx


theorem tendsto_originalLowerSource_restored_slab {m rdim : ℕ} (S : CompactStart)
    (e : ℚ) (rho r c : ℝ)
    (hepos : 0<e) (hrho : 0≤rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10) (hS : S.start = .second)
    (hr : 0<r) (hrh : r<19/125) (he : (S.epsilon:ℝ)≤r)
    (lo hi : Fin 5 → ℝ)
    (L : Fin rdim → (Fin 4 → ℝ) →L[ℝ] ℝ) (v : Fin rdim → ℝ)
    (hL : ∀ j,L j≠0)
    (hR : ∀ t ∈ primeAffineGateRegion L v,
      t ∈ logPrimeBox (fun _ => r) (fun _ => (19/125:ℝ)) ∧
      StrictAnti t ∧ 2*t 0 < baselineCap rho ∧
      t 0+3*t 1 < baselineCap rho ∧ t 0+3*t 1 < c ∧
      primeTupleOwnCubeForm (k:=3) t < c)
    (hBox : ∀ t ∈ primeAffineGateRegion L v, ∀ i : Fin 3,
      lo (Fin.castAdd 2 i) ≤ t i.castSucc ∧ t i.castSucc ≤ hi (Fin.castAdd 2 i))
    (hSlab : ∀ t ∈ primeAffineGateRegion L v,
      thirdBoxUpper lo hi ≤ primeTupleOwnCubeForm (k:=3) t)
    (hRes : ∀ t ∈ primeAffineGateRegion L v,
      2 < (c-∑ i,t i)/t 3 ∧ (c-∑ i,t i)/t 3 < 3) :
    let P := compactPlan S (originalLowerSourceTable S m e rho) rho
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ)
          (baselineCap rho) N) (slabPick N (primeAffineGateRegion L v))
          (fun _ => (N:ℝ)^c)) -
        rawFullStart N (cutoffH N) (retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ)
          (baselineCap rho) N)) * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (∫ t in primeAffineGateRegion L v,
        4*(Real.log ((c-∑ i,t i)/t 3-1)/((c-∑ i,t i)/t 3)) /
          (t 0*t 1*t 2*t 3^2))) := by
  dsimp only
  rw [← slanted_integral_source_formula r c hr L v
    (fun t ht => ⟨(hR t ht).1,hRes t ht⟩)]
  apply tendsto_rawFullStart_restored_slab _ _ _ _ r c hr hrh L v hL hR
  filter_upwards [(eventually_gt_atTop (1:ℕ)).filter_mono inf_le_left] with N hN
  intro p hp hreg
  let t := actualPrimeTupleLog N p
  have ht : t ∈ primeAffineGateRegion L v := hreg
  have hB := (hR t ht).1
  have hstart : (startCutoff S.start:ℝ) = 19/125 := by
    rw [hS]; norm_num [startCutoff]
  have hcoord (i : Fin 4) : coordinate N (p i) ∈
      Set.Icc (S.epsilon:ℝ) (startCutoff S.start:ℝ) := by
    have hh := mem_logPrimeBox.mp hB i
    change (S.epsilon:ℝ) ≤ t i ∧ t i ≤ (startCutoff S.start:ℝ)
    rw [hstart]
    exact ⟨he.trans hh.1,hh.2.le⟩
  have hcap := actual_originalLowerSource_third_trace_le S e rho hepos hrho hmesh N
    (p 0) (p 1) (p 2) lo hi (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl
      · exact hcoord 0
      · exact hcoord 1
      · exact hcoord 2) (by
      intro i hi'
      fin_cases i
      · exact hBox t ht 0
      · exact hBox t ht 1
      · exact hBox t ht 2
      · norm_num at hi'
      · norm_num at hi')
  apply hcap.trans
  have h := hSlab t ht
  simp [primeTupleOwnCubeForm,Fin.sum_univ_four,Fin.last,t,physicalWord,actualPrimeTupleLog,
    coordinate] at h ⊢
  linarith only [h]


/-- The original restoration family is used on the generated table,
not on a second unrelated old policy. -/
theorem tendsto_originalLowerSource_restore {m : ℕ} (S : CompactStart)
    (e : ℚ) (hepos : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (hS : S.start = .second) (he : (S.epsilon : ℝ) ≤ 1/25) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1/2500 ∧
    let T := originalLowerSourceTable S m e rho
    let old := fun N => retainEven (compactPlan S T rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S T rho N) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
        restoreKernel (restoreCap box) t)) := by
  obtain ⟨rho,hr,hrMax,hhist⟩ := sourceBank_common_history
  refine ⟨rho,hr,hrMax,?_⟩
  dsimp only
  let T := originalLowerSourceTable S m e rho
  let old := fun N => retainEven (compactPlan S T rho)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  let pick := fun N box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))
  let Q := fun (N : ℕ) box (_ : List ℕ) => (N : ℝ)^(qCap box (winningCode box) : ℝ)
  have hlim := tendsto_finsetSum sourceBank (fun box hbox => by
    obtain ⟨ho,hl,hh,_,hc,hFull,hSel,ha0,ha1⟩ := sourceBank_row box hbox
    have hg := m800_region_legal box (qMask (winningCode box)) rho
      (qCap box (winningCode box) : ℝ) (qA0 box : ℝ) (qA1 box : ℝ)
      hr.le hrMax ho hl hh (hhist box hbox) hc hFull hSel ha0 ha1
    exact tendsto_originalLowerSource_restored_slab (m:=m) S e rho (1/25)
      (qCap box (winningCode box) : ℝ) hepos hr.le hmesh hS (by norm_num)
      (by norm_num) he (m800Lo5 box) (m800Hi5 box) m800Forms
      (m800Bounds box (qA0 box : ℝ) (qA1 box : ℝ)) m800Forms_ne_zero
      (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2.1)
      (fun t ht => (hg t ht).2.2.1) (fun t ht => (hg t ht).2.2.2))
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro N
  have hdisj : ∀ pre : List ℕ, pre.length = 4 →
      ∀ i ∈ sourceBank, ∀ j ∈ sourceBank, i ≠ j → pick N i pre = true → pick N j pre = false := by
    intro pre _ i _ j _ hij hi
    apply Bool.eq_false_iff.mpr
    intro hj
    exact (Set.disjoint_left.mp (m800Region_disjoint hij (qA0 i : ℝ) (qA1 i : ℝ)
      (qA0 j : ℝ) (qA1 j : ℝ))) (decide_eq_true_eq.mp hi) (decide_eq_true_eq.mp hj)
  change (∑ box ∈ sourceBank, (rawFullStart N (cutoffH N)
      (restoredStartRetain (old N) (pick N box) (Q N box)) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N) =
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (old N) (restoreFamilyPick sourceBank (pick N))
          (restoreFamilyLevel sourceBank (pick N) (Q N))) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N
  rw [rawFullStart_restoration_finset sourceBank N (cutoffH N) (old N) (pick N) (Q N) hdisj,
    Finset.sum_mul, Finset.sum_div]


theorem exists_originalLowerSource_certified_raw_gain
    {m : ℕ} (S : CompactStart) (e : ℚ) (hepos : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (hS : S.start = .second)
    (he : (S.epsilon : ℝ) ≤ 1 / 25) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
      ∀ margin : ℝ, 0 < margin →
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let old := retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
          (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
        rawFullStart N (cutoffH N) old +
          ((5900940623085383187303 : ℝ) / 2 ^ 80 - margin) *
            singularSeries N / Real.log (N : ℝ) ≤
          rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) := by
  obtain ⟨rho, hr, hrMax, hlimit⟩ := tendsto_originalLowerSource_restore (m:=m) S e hepos hmesh hS he
  let old := fun N : ℕ =>
    retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  let integral : ℝ := ∑ box ∈ sourceBank,
    ∫ t in m800Region box (qA0 box) (qA1 box), restoreKernel (restoreCap box) t
  change Tendsto (fun N : ℕ =>
    (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) -
      rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N)
    (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 integral) at hlimit
  have hcert : (5900940623085383187303 : ℝ) / 2 ^ 80 ≤ integral :=
    sourceRestoreIntegral_bound
  refine ⟨rho, hr, hrMax, ?_⟩
  intro margin hmargin
  have hnear : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (5900940623085383187303 : ℝ) / 2 ^ 80 - margin <
        (rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) -
          rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N :=
    (tendsto_order.mp hlimit).1 _ ((sub_lt_self _ hmargin).trans_le hcert)
  rw [Filter.eventually_inf_principal] at hnear
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hnear
  refine ⟨max N1 2, le_max_right _ _, ?_⟩
  intro N hN hEven
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := by omega
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hbound := (hN1 N ((le_max_left _ _).trans hN) ⟨hNpos, hEven⟩).le
  have hscaled := (le_div_iff₀ (singularSeries_pos N)).mp hbound
  have hraw := (div_le_iff₀ hlog).mpr hscaled
  change rawFullStart N (cutoffH N) (old N) +
    ((5900940623085383187303 : ℝ) / 2 ^ 80 - margin) *
      singularSeries N / Real.log (N : ℝ) ≤
    rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N)
  linarith only [hraw]


theorem exists_originalLowerSource_certified_physical_density
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (m : ℕ) (S : CompactStart) (e : ℚ),
        0 < e → logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10 →
        S.start = .second → (S.epsilon : ℝ) ≤ 1 / 25 →
        ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
        ∀ tauMax : ℝ, 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let old := retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
          (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
        let policy := sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N
        let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N)
        let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        (∀ n : ℤ, physicalDivisorSum carrier physicalRho n.natAbs ≤
          actualSmallRoughIndicator N (cutoffH N) n) ∧
        (∀ q : ℕ, |physicalRho q| ≤ 1) ∧
        (rawFullStart N (cutoffH N) old +
          ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              physicalDensitySum carrier physicalRho) ∧
        (∀ q : ℕ, physicalRho q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨epsilon, he, heSmall, heMax, hphysical⟩ :=
    exists_sourceBank_restored_physical_density_minorant_of_table (delta / 2) epsilonMax
      (half_pos hd) hepsilonMax
  refine ⟨epsilon, he, heSmall, heMax, ?_⟩
  intro m S e hepos hmesh hS hepsilon
  obtain ⟨rho, hr, hrMax, hgain⟩ :=
    exists_originalLowerSource_certified_raw_gain (m:=m) S e hepos hmesh hS hepsilon
  obtain ⟨Ng, hNg, hgainN⟩ := hgain (delta / 2) (half_pos hd)
  refine ⟨rho, hr, hrMax, ?_⟩
  intro tauMax htauMax
  obtain ⟨tau, ht, htMax, htLevel, Np, _hNp, hphysicalN⟩ :=
    hphysical m S (originalLowerSourceTable S m e rho) rho tauMax hr.le hrMax htauMax
  refine ⟨tau, ht, htMax, htLevel, max Ng Np, hNg.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNg' : Ng ≤ N := (le_max_left _ _).trans hN
  have hNp' : Np ≤ N := (le_max_right _ _).trans hN
  have hraw := hgainN N hNg' hEven
  obtain ⟨hminorant, hunit, hdensity, hlevel⟩ := hphysicalN N hNp' hEven
  dsimp only at hraw hdensity ⊢
  refine ⟨hminorant, hunit, ?_, hlevel⟩
  let old := retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  calc
    rawFullStart N (cutoffH N) old +
        ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
          singularSeries N / Real.log (N : ℝ) =
      (rawFullStart N (cutoffH N) old +
        ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta / 2) *
          singularSeries N / Real.log (N : ℝ)) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := by ring
    _ ≤ rawFullStart N (cutoffH N) (sourceBankRestoredPolicyFromTable S (originalLowerSourceTable S m e rho) rho N) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := sub_le_sub_right hraw _
    _ ≤ _ := hdensity


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
