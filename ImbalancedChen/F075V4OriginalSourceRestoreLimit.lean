import ImbalancedChen.P5OriginalLowerSourceTable

/-!
F075 V4: original lower-source restoration box binding.
Reuse the old arithmetic/integral providers; replace only the tent-only
selector by the actual W-inclusive originalLowerSourceTable. The compact
mesh condition of its existing cap3 bound is retained explicitly.
No PP estimate or numerical certificate is assumed here.
SOURCE ONLY pending strict compilation and independent kernel replay.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open Filter Topology MeasureTheory
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2OriginalLowerAffineTieSelector P2OriginalLowerBufferedAffineBoxes
open P2OriginalLowerSelectedCapConstructor (Code prefixCode)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount

theorem actual_originalLowerSource_third_trace_le {m : ℕ} (S : CompactStart)
    (e : ℚ) (rho : ℝ) (he : 0 < e) (hrho : 0 ≤ rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ) / 10)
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
    (hePos : 0 < e) (hrho : 0 ≤ rho) (hS : S.start = .second)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ) / 10)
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
  have hcap := actual_originalLowerSource_third_trace_le S e rho hePos hrho hmesh N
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

theorem tendsto_originalLowerSource_m800_restored_union {m : ℕ} (S : CompactStart)
    (e : ℚ) (rho : ℝ)
    (hePos : 0 < e) (hrho : 0 ≤ rho) (hrhomax : rho ≤ 1/2500)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ) / 10)
    (hS : S.start=.second) (he : (S.epsilon:ℝ) ≤ 1/25)
    (J : Finset (Fin 4 → ℕ)) (I : (Fin 4 → ℕ) → Finset (Fin 4))
    (c a0 a1 : (Fin 4 → ℕ) → ℝ)
    (hrows : ∀ box  ∈  J,
      StrictAnti box ∧
      (249/448-19/125:ℝ)/9 ≤ m800Lo box 3 ∧ m800Hi box 0 ≤ 19/125 ∧
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho ∧
      c box = min ((1+∑ i  ∈  I box,m800Lo box i)/2)
        (min ((32-34*(∑ i  ∈  I box,m800Hi box i))/39)
          (57/64-3*(∑ i  ∈  I box,m800Hi box i)/2)) - (13977600:ℝ)⁻¹ ∧
      (∀ j : Fin 4,(∑ i  ∈  Finset.univ.filter (fun i => i<j),m800Hi box i)+
        2*m800Hi box j < c box) ∧
      (∀ j : Fin 4,j ∉ I box →
        (∑ i  ∈  I box,m800Hi box i) +
        (∑ i  ∈  Finset.univ.filter (fun i => i<j ∧ i ∉ I box),m800Hi box i)+
          2*m800Hi box j < c box) ∧
      m800U3 box+(13977600:ℝ)⁻¹ ≤ a0 box ∧ a1 box ≤ c box-(13977600:ℝ)⁻¹) :
    let P := compactPlan S (originalLowerSourceTable S m e rho) rho
    let old := fun N => retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
    let pick := fun N box => slabPick N (m800Region box (a0 box) (a1 box))
    let Q := fun (N : ℕ) box (_ : List ℕ) => (N:ℝ)^c box
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (old N) (restoreFamilyPick J (pick N))
          (restoreFamilyLevel J (pick N) (Q N))) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (∑ box  ∈  J, ∫ t in m800Region box (a0 box) (a1 box),
        4*(Real.log ((c box-∑ i,t i)/t 3-1)/((c box-∑ i,t i)/t 3)) /
          (t 0*t 1*t 2*t 3^2))) := by
  dsimp only
  let P := compactPlan S (originalLowerSourceTable S m e rho) rho
  let old := fun N => retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
  let pick := fun N box => slabPick N (m800Region box (a0 box) (a1 box))
  let Q := fun (N : ℕ) box (_ : List ℕ) => (N:ℝ)^c box
  have hlim := tendsto_finsetSum J (fun box hbox => by
    obtain ⟨ho,hl,hh,hhist,hc,hFull,hSel,ha0,ha1⟩ := hrows box hbox
    have hg := m800_region_legal box (I box) rho (c box) (a0 box) (a1 box)
      hrho hrhomax ho hl hh hhist hc hFull hSel ha0 ha1
    exact tendsto_originalLowerSource_restored_slab S e rho (1/25) (c box)
      hePos hrho hS hmesh (by norm_num) (by norm_num) he (m800Lo5 box) (m800Hi5 box)
      m800Forms (m800Bounds box (a0 box) (a1 box)) m800Forms_ne_zero
      (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2.1)
      (fun t ht => (hg t ht).2.2.1) (fun t ht => (hg t ht).2.2.2))
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro N
  have hdisj : ∀ pre : List ℕ, pre.length=4 →
      ∀ i  ∈  J, ∀ j  ∈  J, i ≠ j → pick N i pre=true → pick N j pre=false := by
    intro pre _ i _ j _ hij hi
    apply Bool.eq_false_iff.mpr
    intro hj
    have hdi := Set.disjoint_left.mp (m800Region_disjoint hij (a0 i) (a1 i) (a0 j) (a1 j))
    exact hdi (decide_eq_true_eq.mp hi) (decide_eq_true_eq.mp hj)
  change (∑ box  ∈  J, (rawFullStart N (cutoffH N)
      (restoredStartRetain (old N) (pick N box) (Q N box)) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N:ℝ) / singularSeries N) =
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (old N) (restoreFamilyPick J (pick N))
          (restoreFamilyLevel J (pick N) (Q N))) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N:ℝ) / singularSeries N
  rw [rawFullStart_restoration_finset J N (cutoffH N) (old N) (pick N) (Q N) hdisj,
    Finset.sum_mul,Finset.sum_div]

theorem tendsto_originalLowerSource_sourceBank_restore {m : ℕ} (S : CompactStart)
    (e : ℚ) (hePos : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ) / 10)
    (hS : S.start=.second) (he : (S.epsilon:ℝ)≤1/25) :
    ∃ rho : ℝ, 0<rho ∧ rho≤1/2500 ∧
    let P := compactPlan S (originalLowerSourceTable S m e rho) rho
    let old := fun N => retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
    let pick := fun N box => slabPick N (m800Region box (qA0 box:ℝ) (qA1 box:ℝ))
    let Q := fun (N : ℕ) box (_ : List ℕ) => (N:ℝ)^(qCap box (winningCode box):ℝ)
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (old N) (restoreFamilyPick sourceBank (pick N))
          (restoreFamilyLevel sourceBank (pick N) (Q N))) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box:ℝ) (qA1 box:ℝ),
        4*(Real.log (((qCap box (winningCode box):ℝ)-∑ i,t i)/t 3-1)/
          (((qCap box (winningCode box):ℝ)-∑ i,t i)/t 3)) /
          (t 0*t 1*t 2*t 3^2))) := by
  obtain ⟨rho,hr,hmax,hhist⟩ := sourceBank_common_history
  refine ⟨rho,hr,hmax,?_⟩
  refine tendsto_originalLowerSource_m800_restored_union S e rho hePos hr.le hmax hmesh hS he
    sourceBank (fun box => qMask (winningCode box))
    (fun box => (qCap box (winningCode box):ℝ))
    (fun box => (qA0 box:ℝ)) (fun box => (qA1 box:ℝ)) ?_
  intro box hb'
  obtain ⟨ho,hl,hh,_,hc,hfull,hselected,ha0,ha1⟩ := sourceBank_row box hb'
  exact ⟨ho,hl,hh,hhist box hb',hc,hfull,hselected,ha0,ha1⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.actual_originalLowerSource_third_trace_le
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_originalLowerSource_restored_slab
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_originalLowerSource_m800_restored_union
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_originalLowerSource_sourceBank_restore
