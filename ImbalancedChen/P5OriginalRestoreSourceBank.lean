import ImbalancedChen.P5OriginalRestoreM800Union

/-! The literal m800 source generator, using rational arithmetic only.
All selected masks contain slot four; largest admissible cap wins, and
ties use the smallest original integer mask. No supplied row archive or
geometric-check hypothesis in the final fixed-library limit. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

set_option maxRecDepth 1000

open scoped BigOperators
open Filter Topology MeasureTheory
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect (CandidateBank)
open P5OriginalStartsCommonBetaCount

abbrev RestoreBox := Fin 4 → ℕ

def qLo (box : RestoreBox) (i : Fin 4) : ℚ := (box i:ℚ)/800
def qHi (box : RestoreBox) (i : Fin 4) : ℚ := ((box i:ℚ)+1)/800
def qLo5 (box : RestoreBox) : Fin 5 → ℚ :=
  ![qLo box 0,qLo box 1,qLo box 2,0,0]
def qHi5 (box : RestoreBox) : Fin 5 → ℚ :=
  ![qHi box 0,qHi box 1,qHi box 2,0,0]

def qTentUpper (lo hi : ℚ) : ℚ :=
  min (153/256) (min ((1+hi)/2) (57/64-3*lo/2))

def qThirdMasks : Finset (Finset (Fin 5)) :=
  (Finset.univ.filter (fun i : Fin 5 => i.val < 3)).powerset

private theorem qThirdMasks_nonempty : qThirdMasks.Nonempty :=
  ⟨∅,by simp [qThirdMasks]⟩

@[irreducible] def qU3 (box : RestoreBox) : ℚ :=
  max (249/448) (max (153/256-3*qLo5 box 2/8)
    (qThirdMasks.sup' qThirdMasks_nonempty (fun I =>
      qTentUpper (∑ i ∈ I,qLo5 box i) (∑ i ∈ I,qHi5 box i))))

def qMask (m : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun i => m.testBit i.val

@[irreducible] def qCap (box : RestoreBox) (m : ℕ) : ℚ :=
  min ((1+∑ i ∈ qMask m,qLo box i)/2)
    (min ((32-34*(∑ i ∈ qMask m,qHi box i))/39)
      (57/64-3*(∑ i ∈ qMask m,qHi box i)/2)) - (13977600:ℚ)⁻¹

def qFull (box : RestoreBox) (j : Fin 4) : ℚ :=
  (∑ i ∈ Finset.univ.filter (fun i => i<j),qHi box i)+2*qHi box j

def qSelected (box : RestoreBox) (m : ℕ) (j : Fin 4) : ℚ :=
  (∑ i ∈ qMask m,qHi box i) +
  (∑ i ∈ Finset.univ.filter (fun i => i<j ∧ i ∉ qMask m),qHi box i)+2*qHi box j

@[irreducible] def eligibleMasks (box : RestoreBox) : Finset ℕ :=
  (Finset.Ico 8 16).filter fun m =>
    qU3 box < qCap box m ∧ (∀ j : Fin 4,qFull box j < qCap box m) ∧
      (∀ j : Fin 4,j ∉ qMask m → qSelected box m j < qCap box m)

@[irreducible] def bestCap (box : RestoreBox) : ℚ :=
  if h : (eligibleMasks box).Nonempty then
    (eligibleMasks box).sup' h (qCap box) else 0

@[irreducible] def winningMasks (box : RestoreBox) : Finset ℕ :=
  (eligibleMasks box).filter fun m => qCap box m = bestCap box

@[irreducible] def winningCode (box : RestoreBox) : ℕ :=
  if h : (winningMasks box).Nonempty then (winningMasks box).min' h else 0

theorem masks_source_exact :
    (Finset.Ico 8 16).image qMask =
      (Finset.univ : Finset (Fin 4)).powerset.filter (fun I => (3:Fin 4) ∈ I) := by
  decide

theorem winningCode_mem (box : RestoreBox) (h : (eligibleMasks box).Nonempty) :
    winningCode box ∈ eligibleMasks box ∧ qCap box (winningCode box) = bestCap box := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' h (qCap box)
  have hbest : bestCap box = qCap box i := by simpa only [bestCap,dif_pos h] using he
  have hw : (winningMasks box).Nonempty := by
    unfold winningMasks
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hbest.symm⟩⟩
  have hmem : winningCode box ∈ winningMasks box := by
    rw [winningCode,dif_pos hw]
    exact Finset.min'_mem _ _
  unfold winningMasks at hmem
  exact Finset.mem_filter.mp hmem

theorem winningCode_max (box : RestoreBox) (h : (eligibleMasks box).Nonempty)
    (m : ℕ) (hm : m ∈ eligibleMasks box) :
    qCap box m ≤ qCap box (winningCode box) := by
  rw [(winningCode_mem box h).2,bestCap,dif_pos h]
  exact Finset.le_sup' _ hm

def qAlo (box : RestoreBox) : ℚ :=
  qLo box 0+qLo box 1+qLo box 2+3*qLo box 3
def qAhi (box : RestoreBox) : ℚ :=
  qHi box 0+qHi box 1+qHi box 2+3*qHi box 3
def qA0 (box : RestoreBox) : ℚ := max (qAlo box) (qU3 box+(13977600:ℚ)⁻¹)
def qA1 (box : RestoreBox) : ℚ := min (qAhi box) (qCap box (winningCode box)-(13977600:ℚ)⁻¹)

/-- The source grid, enumerated in decreasing physical order, not a
Cartesian product of arbitrary row labels. -/
private def gridRange (a b : ℕ) : Finset RestoreBox :=
  (Finset.Ico (a+3) b).biUnion fun i =>
    (Finset.Ico (a+2) i).biUnion fun j =>
      (Finset.Ico (a+1) j).biUnion fun k =>
        (Finset.Ico a k).image fun l => ![i,j,k,l]

private theorem gridRange_mem_iff (a b : ℕ) (box : RestoreBox) :
    box ∈ gridRange a b ↔ a ≤ box 3 ∧ box 0 < b ∧ StrictAnti box := by
  simp only [gridRange,Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image]
  constructor
  · rintro ⟨i,hi, j,hj, k,hk,l,hl,rfl⟩
    refine ⟨hl.1,hi.2,Fin.strictAnti_iff_succ_lt.mpr ?_⟩
    intro u
    fin_cases u
    · exact hj.2
    · exact hk.2
    · exact hl.2
  · rintro ⟨hl,hi,ho⟩
    have h01 := ho (by decide : (0:Fin 4)<1)
    have h12 := ho (by decide : (1:Fin 4)<2)
    have h23 := ho (by decide : (2:Fin 4)<3)
    refine ⟨box 0,⟨by omega,hi⟩,box 1,⟨by omega,h01⟩,
      box 2,⟨by omega,h12⟩,box 3,⟨hl,h23⟩,?_⟩
    funext u
    fin_cases u <;> rfl

@[irreducible] def sourceGrid : Finset RestoreBox := gridRange 36 121

@[irreducible] def sourceBank : Finset RestoreBox :=
  sourceGrid.filter fun box =>
    qHi box 0+3*qHi box 1 < 249/448 ∧
      (eligibleMasks box).Nonempty ∧ qA0 box < qA1 box

theorem sourceGrid_mem_iff (box : RestoreBox) :
    box ∈ sourceGrid ↔ 36 ≤ box 3 ∧ box 0 < 121 ∧ StrictAnti box := by
  unfold sourceGrid
  exact gridRange_mem_iff 36 121 box

@[simp] theorem qLo_cast (box : RestoreBox) (i : Fin 4) :
    (qLo box i:ℝ) = m800Lo box i := by simp [qLo,m800Lo]
@[simp] theorem qHi_cast (box : RestoreBox) (i : Fin 4) :
    (qHi box i:ℝ) = m800Hi box i := by simp [qHi,m800Hi]

private theorem qLo5_cast (box : RestoreBox) (i : Fin 5) :
    (qLo5 box i:ℝ) = m800Lo5 box i := by
  fin_cases i <;> simp [qLo5,m800Lo5]
private theorem qHi5_cast (box : RestoreBox) (i : Fin 5) :
    (qHi5 box i:ℝ) = m800Hi5 box i := by
  fin_cases i <;> simp [qHi5,m800Hi5]

private theorem cast_sup' {α : Type*} (J : Finset α) (h : J.Nonempty) (f : α → ℚ) :
    ((J.sup' h f : ℚ):ℝ) = J.sup' h (fun i => (f i:ℝ)) := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' h f
    rw [he]
    exact Finset.le_sup' (fun i => (f i:ℝ)) hi
  · apply Finset.sup'_le
    intro i hi
    exact_mod_cast Finset.le_sup' f hi

@[simp] theorem qU3_cast (box : RestoreBox) : (qU3 box:ℝ) = m800U3 box := by
  unfold qU3 m800U3 thirdBoxUpper
  rw [Rat.cast_max,Rat.cast_max,cast_sup']
  congr 1
  · norm_num
  congr 1
  · push_cast
    rw [qLo5_cast]
  · change qThirdMasks.sup' _ (fun I => (qTentUpper _ _ : ℝ)) =
      thirdMasks.sup' _ (fun I => tentUpper _ _)
    change qThirdMasks.sup' _ (fun I => (qTentUpper _ _ : ℝ)) =
      qThirdMasks.sup' _ (fun I => tentUpper _ _)
    congr 1
    funext I
    unfold qTentUpper tentUpper
    push_cast
    simp only [qLo5_cast,qHi5_cast]

theorem qCap_cast (box : RestoreBox) (m : ℕ) :
    (qCap box m:ℝ) =
      min ((1+∑ i ∈ qMask m,m800Lo box i)/2)
        (min ((32-34*(∑ i ∈ qMask m,m800Hi box i))/39)
          (57/64-3*(∑ i ∈ qMask m,m800Hi box i)/2)) - (13977600:ℝ)⁻¹ := by
  unfold qCap
  push_cast
  simp only [qLo_cast,qHi_cast]

/-- Every actual selected source row passes the same real endpoint tests
required by the verified m800 union consumer. -/
theorem sourceBank_row (box : RestoreBox) (hb : box ∈ sourceBank) :
    StrictAnti box ∧
    (249/448-19/125:ℝ)/9 ≤ m800Lo box 3 ∧ m800Hi box 0 ≤ 19/125 ∧
    m800Hi box 0+3*m800Hi box 1 < 249/448 ∧
    (qCap box (winningCode box):ℝ) =
      min ((1+∑ i ∈ qMask (winningCode box),m800Lo box i)/2)
        (min ((32-34*(∑ i ∈ qMask (winningCode box),m800Hi box i))/39)
          (57/64-3*(∑ i ∈ qMask (winningCode box),m800Hi box i)/2)) - (13977600:ℝ)⁻¹ ∧
    (∀ j : Fin 4,(∑ i ∈ Finset.univ.filter (fun i => i<j),m800Hi box i)+
      2*m800Hi box j < (qCap box (winningCode box):ℝ)) ∧
    (∀ j : Fin 4,j ∉ qMask (winningCode box) →
      (∑ i ∈ qMask (winningCode box),m800Hi box i)+
      (∑ i ∈ Finset.univ.filter (fun i => i<j ∧ i ∉ qMask (winningCode box)),m800Hi box i)+
        2*m800Hi box j < (qCap box (winningCode box):ℝ)) ∧
    m800U3 box+(13977600:ℝ)⁻¹ ≤ (qA0 box:ℝ) ∧
    (qA1 box:ℝ) ≤ (qCap box (winningCode box):ℝ)-(13977600:ℝ)⁻¹ := by
  unfold sourceBank at hb
  obtain ⟨hgrid,hhist,helig,hclip⟩ := Finset.mem_filter.mp hb
  obtain ⟨hlo,hhi,hord⟩ := (sourceGrid_mem_iff box).mp hgrid
  have hwin := (winningCode_mem box helig).1
  unfold eligibleMasks at hwin
  obtain ⟨_,hparent,hfull,hselected⟩ := Finset.mem_filter.mp hwin
  have hlo' : (36:ℝ) ≤ (box 3:ℝ) := by exact_mod_cast hlo
  have hhi' : (box 0:ℝ)+1 ≤ 121 := by exact_mod_cast (show box 0+1≤121 by omega)
  refine ⟨hord,by unfold m800Lo; linarith,by unfold m800Hi; linarith,?_,
    qCap_cast _ _,?_,?_,?_,?_⟩
  · have h : ((qHi box 0+3*qHi box 1:ℚ):ℝ) < ((249/448:ℚ):ℝ) := Rat.cast_lt.mpr hhist
    push_cast at h
    simpa only [qHi_cast] using h
  · intro j
    have h : (qFull box j:ℝ) < (qCap box (winningCode box):ℝ) := by exact_mod_cast hfull j
    unfold qFull at h
    push_cast at h
    simpa only [qHi_cast] using h
  · intro j hj
    have h : (qSelected box (winningCode box) j:ℝ) < (qCap box (winningCode box):ℝ) := by
      exact_mod_cast hselected j hj
    unfold qSelected at h
    push_cast at h
    simpa only [qHi_cast] using h
  · have h : qU3 box+(13977600:ℚ)⁻¹ ≤ qA0 box := le_max_right _ _
    have hr : ((qU3 box+(13977600:ℚ)⁻¹:ℚ):ℝ) ≤ (qA0 box:ℝ) := Rat.cast_le.mpr h
    push_cast at hr
    simpa only [qU3_cast] using hr
  · have h : qA1 box ≤ qCap box (winningCode box)-(13977600:ℚ)⁻¹ := min_le_right _ _
    have hr : (qA1 box:ℝ) ≤ ((qCap box (winningCode box)-(13977600:ℚ)⁻¹:ℚ):ℝ) := Rat.cast_le.mpr h
    push_cast at hr
    exact hr

/-- Finiteness of the actual source bank gives one positive common
buffer, before the target N. It is not necessary to assume the Python
reported minimum history slack. -/
theorem sourceBank_common_history :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1/2500 ∧
      ∀ box ∈ sourceBank,m800Hi box 0+3*m800Hi box 1≤baselineCap rho := by
  classical
  have aux (J : Finset RestoreBox) (hJ : ∀ box ∈ J,
      m800Hi box 0+3*m800Hi box 1 < 249/448) :
      ∃ rho : ℝ, 0<rho ∧ rho≤1/2500 ∧ ∀ box ∈ J,
        m800Hi box 0+3*m800Hi box 1≤baselineCap rho := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1/2500,by norm_num,le_rfl,by simp⟩
    | @insert box J hnot ih =>
        obtain ⟨r,hr,hrmax,hrest⟩ := ih (fun b hb => hJ b (Finset.mem_insert_of_mem hb))
        let gap : ℝ := 249/448-(m800Hi box 0+3*m800Hi box 1)
        have hg : 0<gap := sub_pos.mpr (hJ box (Finset.mem_insert_self _ _))
        refine ⟨min r (gap/2),lt_min hr (by positivity),
          (min_le_left _ _).trans hrmax,?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · unfold baselineCap
          have hm := min_le_right r (gap/2)
          dsimp [gap] at hm hg ⊢
          linarith
        · have hm := min_le_left r (gap/2)
          have hh := hrest b hb
          unfold baselineCap at hh ⊢
          linarith
  exact aux sourceBank (fun b hb => (sourceBank_row b hb).2.2.2.1)

noncomputable section

/-- The fixed, formula-generated source bank consumes the verified
joint actual-density limit. No free J, mask bank, or hrows remains.
The old compact tent policy is still a parameter, as in the provider. -/
theorem tendsto_sourceBank_restore {m : ℕ} (S : CompactStart)
    (bank : CandidateBank m) (buffer : ℚ) (hb : 0<buffer)
    (hS : S.start=.second) (he : (S.epsilon:ℝ)≤1/25) :
    ∃ rho : ℝ, 0<rho ∧ rho≤1/2500 ∧
    let P := boxedPlan S (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer rho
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
  refine tendsto_m800_restored_union S bank buffer rho hb hr.le hmax hS he
    sourceBank (fun box => qMask (winningCode box))
    (fun box => (qCap box (winningCode box):ℝ))
    (fun box => (qA0 box:ℝ)) (fun box => (qA1 box:ℝ)) ?_
  intro box hb'
  obtain ⟨ho,hl,hh,_,hc,hfull,hselected,ha0,ha1⟩ := sourceBank_row box hb'
  exact ⟨ho,hl,hh,hhist box hb',hc,hfull,hselected,ha0,ha1⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

