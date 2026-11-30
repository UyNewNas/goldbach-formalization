import ImbalancedChen.P5OriginalAboveMuThirdLowerPhysicalCoefficient
import ImbalancedChen.SelectedPrefixRationalMesh

/-! Dependency-minimal extraction of the existing canonical finite fallback
bank. The original source formulae and public names are retained. Unrelated
Full87 and late density dependencies are not needed for the rational geometry.
The original owners must be refactored to avoid duplicate declarations if
this extracted source is integrated into the canonical module tree. -/
namespace ImbalancedChen.P4AOriginalBufferedFallbackCaps
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
abbrev Mesh (r m : ℕ) := Fin r → Fin (m + 1)

def step (m : ℕ) : ℝ := logPrimeMeshStep 0 (19 / 96) m

def table2 (m : ℕ) (j : Mesh 2 m) : ℚ :=
  qVLo (qLogPrimeMeshLo 0 (19 / 96) m j 1)
    (qLogPrimeMeshHi 0 (19 / 96) m j 1)

def table3 (m : ℕ) (j : Mesh 3 m) : ℚ :=
  qVLo (qLogPrimeMeshLo 0 (19 / 96) m j 1 +
    qLogPrimeMeshLo 0 (19 / 96) m j 2)
    (qLogPrimeMeshHi 0 (19 / 96) m j 1 +
    qLogPrimeMeshHi 0 (19 / 96) m j 2)


end
end ImbalancedChen.P4AOriginalBufferedFallbackCaps

namespace ImbalancedChen.P4AOriginalFiniteFallbackBank
noncomputable section
open scoped Classical
open Set

/-- Common pre-rough mesh and the two tables of licensed rational levels. -/
structure Bank where
  mesh : ℕ
  second : (Fin 2 → Fin (mesh+1)) → Option ℚ
  third : (Fin 3 → Fin (mesh+1)) → Option ℚ

def read {k : ℕ} (m : ℕ) (rows : (Fin k → Fin (m+1)) → Option ℚ)
    (t : Fin k → ℝ) : Option ℚ :=
  if h : ∃ j, t ∈ logPrimeMeshCell 0 (19/96) m j then rows h.choose else none

theorem read_on_cell {k m : ℕ} {rows : (Fin k → Fin (m+1)) → Option ℚ}
    {t : Fin k → ℝ} {j : Fin k → Fin (m+1)} (ht : t ∈ logPrimeMeshCell 0 (19/96) m j) :
    read m rows t=rows j := by
  have h : ∃ i, t ∈ logPrimeMeshCell 0 (19/96) m i := ⟨j,ht⟩
  rw [read,dif_pos h,logPrimeMeshCell_unique (by norm_num) h.choose_spec ht]

theorem read_some_iff {k m : ℕ} {rows : (Fin k → Fin (m+1)) → Option ℚ}
    {t : Fin k → ℝ} {c : ℚ} : read m rows t=some c ↔
      ∃ j, t ∈ logPrimeMeshCell 0 (19/96) m j ∧ rows j=some c := by
  constructor
  · unfold read
    split_ifs with h
    · intro hc
      exact ⟨h.choose,h.choose_spec,hc⟩
    · simp
  · rintro ⟨j,hj,hc⟩
    exact (read_on_cell hj).trans hc

end
end ImbalancedChen.P4AOriginalFiniteFallbackBank

namespace ImbalancedChen.P4AFallbackCanonicalBanks
noncomputable section
open scoped Classical BigOperators
open Set VariableEnvelope
open P5OriginalAboveMuThirdLowerPhysicalCoefficient (SecondRegion ThirdRegion secondMask thirdMask)
open P4AOriginalFiniteFallbackBank (Bank)

abbrev Label (k m : ℕ) := Fin k → Fin (m+1)
abbrev QPoint (k : ℕ) := Fin k → ℚ
abbrev Point (k : ℕ) := Fin k → ℝ

def lo {k : ℕ} (m : ℕ) (j : Label k m) : QPoint k := qLogPrimeMeshLo 0 (19/96) m j
def hi {k : ℕ} (m : ℕ) (j : Label k m) : QPoint k := qLogPrimeMeshHi 0 (19/96) m j
def realPoint {k : ℕ} (x : QPoint k) : Point k := fun i => (x i : ℝ)
def closedBox {k : ℕ} (m : ℕ) (j : Label k m) : Set (Point k) :=
  Icc (realPoint (lo m j)) (realPoint (hi m j))

def buffer (m : ℕ) : ℚ := 1 / ((m : ℚ)+1)
def level2 (m : ℕ) (j : Label 2 m) : ℚ := P4AOriginalBufferedFallbackCaps.table2 m j-buffer m
def level3 (m : ℕ) (j : Label 3 m) : ℚ := P4AOriginalBufferedFallbackCaps.table3 m j-buffer m

theorem buffer_pos (m : ℕ) : 0 < buffer m := by unfold buffer; positivity
theorem buffer_cast (m : ℕ) : (buffer m : ℝ) = 1 / ((m : ℝ)+1) := by simp [buffer]

/-- Explicit strict rational corner rows for the TRUE second region,
including the original first cube at the old endpoint. -/
def corners2 (l u : QPoint 2) : Prop :=
  (25/128 : ℚ)<l 0 ∧ u 0<(19/96 : ℚ) ∧
    2*qC (l 0)-1<l 1 ∧ u 1<l 0 ∧ 3*u 0<qC (u 0)

/-- The strict inner third region. Its two weak original chart faces
are trimmed inward; all recorded rows imply the original ThirdRegion.
The original third cube is retained at the same old endpoint. -/
def corners3 (l u : QPoint 3) : Prop :=
  (25/128 : ℚ)<l 0 ∧ u 0<(19/96 : ℚ) ∧ 0<l 2 ∧ u 2<l 1 ∧
    2*qC (l 0)-1<l 1+l 2 ∧ u 1+u 2<l 0 ∧
    5*(u 1+u 2)<18*l 2 ∧ (5/96 : ℚ)<l 2 ∧ u 1<(3/16 : ℚ) ∧
    3*u 0<qC (u 0) ∧ u 0+u 1+3*u 2<qC (u 0)

def capRows {k : ℕ} [NeZero k] (I : Finset (Fin k)) (l u : QPoint k) (c : ℚ) : Prop :=
  selectedCapLower I (qC (l 0)) u<c ∧ c<selectedCapUpper I (299/500) l u

def good2 (m : ℕ) (j : Label 2 m) : Prop :=
  corners2 (lo m j) (hi m j) ∧ capRows secondMask (lo m j) (hi m j) (level2 m j)
def good3 (m : ℕ) (j : Label 3 m) : Prop :=
  corners3 (lo m j) (hi m j) ∧ capRows thirdMask (lo m j) (hi m j) (level3 m j)

def bank (m : ℕ) : Bank :=
  ⟨m,fun j => if good2 m j then some (level2 m j) else none,
    fun j => if good3 m j then some (level3 m j) else none⟩

theorem second_some_iff (m : ℕ) (j : Label 2 m) (c : ℚ) :
    (bank m).second j=some c ↔ good2 m j ∧ c=level2 m j := by
  simp only [bank]
  split_ifs with h <;> simp [h,eq_comm]

theorem third_some_iff (m : ℕ) (j : Label 3 m) (c : ℚ) :
    (bank m).third j=some c ↔ good3 m j ∧ c=level3 m j := by
  simp only [bank]
  split_ifs with h <;> simp [h,eq_comm]

theorem closedBox_compact {k : ℕ} (m : ℕ) (j : Label k m) : IsCompact (closedBox m j) := isCompact_Icc

theorem meshCell_subset_closedBox {k : ℕ} (m : ℕ) (j : Label k m) :
    logPrimeMeshCell 0 (19/96) m j ⊆ closedBox m j := by
  intro t ht
  refine ⟨fun i => ?_,fun i => ?_⟩
  · change (lo m j i : ℝ) ≤ t i
    have h := congrFun (cast_qLogPrimeMeshLo 0 (19/96) m j) i
    norm_num only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] at h
    rw [lo,h]
    exact (mem_logPrimeMeshCell.mp ht i).1
  · change t i ≤ (hi m j i : ℝ)
    have h := congrFun (cast_qLogPrimeMeshHi 0 (19/96) m j) i
    norm_num only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] at h
    rw [hi,h]
    exact (mem_logPrimeMeshCell.mp ht i).2.le

private theorem old_bounds {k : ℕ} [NeZero k] (l u : QPoint k) (t : Point k)
    (hmu : (25/128 : ℚ)<l 0) (ht : t ∈ Icc (realPoint l) (realPoint u)) :
    (qC (u 0) : ℝ) ≤ v (t 0) ∧ v (t 0) ≤ (qC (l 0) : ℝ) := by
  have hl (i : Fin k) : (l i : ℝ) ≤ t i := ht.1 i
  have hu (i : Fin k) : t i ≤ (u i : ℝ) := ht.2 i
  have hm : mu<t 0 := by
    have hh : (25/128 : ℝ)<(l 0 : ℝ) := by
      have hcast : (((25/128 : ℚ) : ℚ) : ℝ) < ((l 0 : ℚ) : ℝ) := by exact_mod_cast hmu
      norm_num at hcast ⊢
      exact hcast
    dsimp only [mu]
    linarith [hl 0]
  rw [v_eq_C hm.le,cast_qC,cast_qC]
  dsimp only [C]
  constructor <;> linarith [hl 0,hu 0]

theorem corners2_sound (l u : QPoint 2) (h : corners2 l u) (t : Point 2)
    (ht : t ∈ Icc (realPoint l) (realPoint u)) :
    SecondRegion (t 0) (t 1) ∧ 3*t 0<v (t 0) := by
  obtain ⟨hm,hr,hb,ho,hcube⟩ := h
  obtain ⟨hvlo,hvhi⟩ := old_bounds l u t hm ht
  have hl (i : Fin 2) : (l i : ℝ) ≤ t i := ht.1 i
  have hu (i : Fin 2) : t i ≤ (u i : ℝ) := ht.2 i
  have hmR : (25/128 : ℝ)<(l 0 : ℝ) := by
    have hcast : (((25/128 : ℚ) : ℚ) : ℝ) < ((l 0 : ℚ) : ℝ) := by exact_mod_cast hm
    norm_num at hcast ⊢
    exact hcast
  have hrR : (u 0 : ℝ)<(19/96 : ℝ) := by
    have hcast : ((u 0 : ℚ) : ℝ) < (((19/96 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hr
    norm_num at hcast ⊢
    exact hcast
  have hbR : 2*(qC (l 0) : ℝ)-1<(l 1 : ℝ) := by exact_mod_cast hb
  have hoR : (u 1 : ℝ)<(l 0 : ℝ) := by exact_mod_cast ho
  have hcR : 3*(u 0 : ℝ)<(qC (u 0) : ℝ) := by exact_mod_cast hcube
  change (mu<t 0 ∧ t 0<P5OriginalAboveMuThirdLowerPhysicalCoefficient.rho ∧
    2*v (t 0)-1<t 1 ∧ t 1<t 0) ∧ _
  dsimp only [mu,P5OriginalAboveMuThirdLowerPhysicalCoefficient.rho]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> linarith [hl 0,hu 0,hl 1,hu 1]

theorem corners3_sound (l u : QPoint 3) (h : corners3 l u) (t : Point 3)
    (ht : t ∈ Icc (realPoint l) (realPoint u)) :
    ThirdRegion (t 0) (t 1) (t 2) ∧ 3*t 0<v (t 0) ∧
      t 0+t 1+3*t 2<v (t 0) := by
  obtain ⟨hm,hr,hz,ho,hb,hs,hw,hcut,hy,hcube,hthird⟩ := h
  obtain ⟨hvlo,hvhi⟩ := old_bounds l u t hm ht
  have hl (i : Fin 3) : (l i : ℝ) ≤ t i := ht.1 i
  have hu (i : Fin 3) : t i ≤ (u i : ℝ) := ht.2 i
  have hmR : (25/128 : ℝ)<(l 0 : ℝ) := by
    have hcast : (((25/128 : ℚ) : ℚ) : ℝ) < ((l 0 : ℚ) : ℝ) := by exact_mod_cast hm
    norm_num at hcast ⊢
    exact hcast
  have hrR : (u 0 : ℝ)<(19/96 : ℝ) := by
    have hcast : ((u 0 : ℚ) : ℝ) < (((19/96 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hr
    norm_num at hcast ⊢
    exact hcast
  have hzR : (0 : ℝ)<(l 2 : ℝ) := by exact_mod_cast hz
  have hoR : (u 2 : ℝ)<(l 1 : ℝ) := by exact_mod_cast ho
  have hbR : 2*(qC (l 0) : ℝ)-1<(l 1 : ℝ)+(l 2 : ℝ) := by exact_mod_cast hb
  have hsR : (u 1 : ℝ)+(u 2 : ℝ)<(l 0 : ℝ) := by exact_mod_cast hs
  have hwR : 5*((u 1 : ℝ)+(u 2 : ℝ))<18*(l 2 : ℝ) := by exact_mod_cast hw
  have hcR : (5/96 : ℝ)<(l 2 : ℝ) := by
    have hcast : (((5/96 : ℚ) : ℚ) : ℝ) < ((l 2 : ℚ) : ℝ) := by exact_mod_cast hcut
    norm_num at hcast ⊢
    exact hcast
  have hyR : (u 1 : ℝ)<(3/16 : ℝ) := by
    have hcast : ((u 1 : ℚ) : ℝ) < (((3/16 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hy
    norm_num at hcast ⊢
    exact hcast
  have hcubeR : 3*(u 0 : ℝ)<(qC (u 0) : ℝ) := by exact_mod_cast hcube
  have hthirdR : (u 0 : ℝ)+(u 1 : ℝ)+3*(u 2 : ℝ)<(qC (u 0) : ℝ) := by exact_mod_cast hthird
  have hz0 : 0<t 2 := by linarith [hl 2]
  have hzy : t 2<t 1 := by linarith [hu 2,hl 1]
  have hs0 : 0<t 1+t 2 := by linarith
  have hlo : (5/9 : ℝ)≤2*t 2/(t 1+t 2) := by
    apply (le_div_iff₀ hs0).mpr
    linarith [hu 1,hu 2,hl 2]
  have hhi : 2*t 2/(t 1+t 2)≤1 := (div_le_one hs0).mpr (by linarith)
  refine ⟨?_,?_,?_⟩
  · change mu<t 0 ∧ t 0<P5OriginalAboveMuThirdLowerPhysicalCoefficient.rho ∧ _
    dsimp only [mu,P5OriginalAboveMuThirdLowerPhysicalCoefficient.rho]
    refine ⟨?_,?_,hz0,hzy,?_,?_,hlo,hhi,?_,?_⟩ <;>
      linarith [hl 0,hu 0,hl 1,hu 1,hl 2,hu 2]
  · linarith [hu 0]
  · linarith [hu 0,hu 1,hu 2]

/-- Reuse the original rational lower/max and tent/min bounding lemmas
for a chosen rational level c, rather than the old midpoint level. -/
theorem capRows_sound {k : ℕ} [NeZero k] (I : Finset (Fin k)) (l u : QPoint k) (c : ℚ)
    (h : capRows I l u c) (t : Point k) (ht : t ∈ Icc (realPoint l) (realPoint u)) :
    (qC (l 0) : ℝ)<(c : ℝ) ∧ (c : ℝ)<299/500 ∧ (1/2 : ℝ)<c ∧
      (∀ j,prefixSquareExpr t j<c) ∧
      (∀ j∉I,selectedSquareExpr I t j<c) ∧ (c : ℝ)<v (∑ j∈I,t j) := by
  have hl' (i : Fin k) : (l i : ℝ) ≤ t i := ht.1 i
  have hu' (i : Fin k) : t i ≤ (u i : ℝ) := ht.2 i
  have hlow : (selectedCapLower I (qC (l 0)) u : ℝ)<c := by exact_mod_cast h.1
  have hhigh : (c : ℝ)<selectedCapUpper I (299/500) l u := by exact_mod_cast h.2
  have hold : (qC (l 0) : ℝ)≤ selectedCapLower I (qC (l 0)) u := by
    exact_mod_cast selectedCapLower_old_le I (qC (l 0)) u
  have hhalf : (1/2 : ℝ)≤ selectedCapLower I (qC (l 0)) u := by
    have hc : (((1/2:ℚ):ℝ)) ≤ (selectedCapLower I (qC (l 0)) u:ℝ) := by
      exact_mod_cast selectedCapLower_half_le I (qC (l 0)) u
    norm_num at hc ⊢
    exact hc
  have hup : (selectedCapUpper I (299/500) l u : ℝ) =
      min (299/500 : ℝ) (qVLo (∑ j∈I,l j) (∑ j∈I,u j) : ℝ) := by simp [selectedCapUpper]
  rw [hup] at hhigh
  refine ⟨hold.trans_lt hlow,hhigh.trans_le (min_le_left _ _),hhalf.trans_lt hlow,?_,?_,?_⟩
  · intro j
    have hh : ((prefixSquareExpr u j : ℚ) : ℝ)≤ selectedCapLower I (qC (l 0)) u := by
      exact_mod_cast selectedCapLower_prefix_le I (qC (l 0)) u j
    rw [cast_prefixSquareExpr] at hh
    exact (prefixSquareExpr_mono hu' j).trans_lt (hh.trans_lt hlow)
  · intro j hj
    have hh : ((selectedSquareExpr I u j : ℚ) : ℝ)≤ selectedCapLower I (qC (l 0)) u := by
      exact_mod_cast selectedCapLower_selected_le I (qC (l 0)) u j hj
    rw [cast_selectedSquareExpr] at hh
    exact (selectedSquareExpr_mono I hu' j).trans_lt (hh.trans_lt hlow)
  · have hls : ((∑ j∈I,l j : ℚ) : ℝ)≤∑ j∈I,t j := by
      push_cast
      exact Finset.sum_le_sum (fun j _ => ht.1 j)
    have hus : (∑ j∈I,t j)≤((∑ j∈I,u j : ℚ) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum (fun j _ => ht.2 j)
    exact (hhigh.trans_le (min_le_right _ _)).trans_le (qVLo_le_v hls hus)

theorem capRows_original_check {k : ℕ} [NeZero k] (I : Finset (Fin k)) (l u : QPoint k) (c : ℚ)
    (h : capRows I l u c) : selectedBoxCapCheck I (qC (l 0)) (299/500) l u=true :=
  decide_eq_true (h.1.trans h.2)

theorem good2_sound (m : ℕ) (j : Label 2 m) (h : good2 m j) (t : Point 2)
    (ht : t ∈ closedBox m j) :
    SecondRegion (t 0) (t 1) ∧ 3*t 0<v (t 0) ∧
      v (t 0)<(level2 m j : ℝ) ∧ (level2 m j : ℝ)<299/500 ∧
      (1/2 : ℝ)<level2 m j ∧ (∀ i,prefixSquareExpr t i<level2 m j) ∧
      (∀ i∉secondMask,selectedSquareExpr secondMask t i<level2 m j) ∧
      (level2 m j : ℝ)<v (t 1) := by
  have hr := corners2_sound _ _ h.1 t ht
  have hc := capRows_sound secondMask _ _ _ h.2 t ht
  have ho := (old_bounds _ _ t h.1.1 ht).2
  exact ⟨hr.1,hr.2,ho.trans_lt hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,
    by simpa [secondMask] using hc.2.2.2.2.2⟩

theorem good3_sound (m : ℕ) (j : Label 3 m) (h : good3 m j) (t : Point 3)
    (ht : t ∈ closedBox m j) :
    ThirdRegion (t 0) (t 1) (t 2) ∧ 3*t 0<v (t 0) ∧
      t 0+t 1+3*t 2<v (t 0) ∧
      v (t 0)<(level3 m j : ℝ) ∧ (level3 m j : ℝ)<299/500 ∧
      (1/2 : ℝ)<level3 m j ∧ (∀ i,prefixSquareExpr t i<level3 m j) ∧
      (∀ i∉thirdMask,selectedSquareExpr thirdMask t i<level3 m j) ∧
      (level3 m j : ℝ)<v (t 1+t 2) := by
  have hr := corners3_sound _ _ h.1 t ht
  have hc := capRows_sound thirdMask _ _ _ h.2 t ht
  have ho := (old_bounds _ _ t h.1.1 ht).2
  exact ⟨hr.1,hr.2.1,hr.2.2,ho.trans_lt hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,
    by simpa [thirdMask] using hc.2.2.2.2.2⟩

end
end ImbalancedChen.P4AFallbackCanonicalBanks
