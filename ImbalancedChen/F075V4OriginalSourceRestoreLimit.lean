import ImbalancedChen.P5OriginalLowerSourceRestore

/-!
F075 V4: original lower-source restoration box binding.
Reuse the canonical P5OriginalLowerSourceRestore cap3 and slab suppliers.
Do not redeclare their names. The remaining family-union statements use
the actual W-inclusive originalLowerSourceTable and the same mesh condition.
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
      hePos hrho hmesh hS (by norm_num) (by norm_num) he (m800Lo5 box) (m800Hi5 box)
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
