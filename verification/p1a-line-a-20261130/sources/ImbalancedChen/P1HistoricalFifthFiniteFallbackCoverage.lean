import ImbalancedChen.P1HistoricalFifthFiniteFallbackPolicy
import ImbalancedChen.CompactLocalThreshold

/-! Reuse the original compact endpoint cover and strict-region suppliers,
extracting only their rational geometry and compactness proofs.
One mesh works on both actual strict compact fallback regions. -/
namespace ImbalancedChen.P4AFallbackCompactEndpointCover
noncomputable section
open scoped Classical BigOperators Topology
open Set Filter VariableEnvelope
open P4AFallbackCanonicalBanks
open P5OriginalAboveMuThirdLowerPhysicalCoefficient (secondMask thirdMask)
def width (m : ℕ) : ℝ := (buffer m : ℝ)
theorem width_pos (m : ℕ) : 0 < width m := by
  unfold width
  exact_mod_cast buffer_pos m

theorem width_tendsto : Tendsto width atTop (𝓝 0) := by
  have he : width = logPrimeMeshStep 0 1 := by
    funext m
    rw [width,buffer_cast]
    simp [logPrimeMeshStep]
  rw [he]
  exact tendsto_logPrimeMeshStep 0 1

def realCap {k : ℕ} (I : Finset (Fin k)) (l u : Point k) (b : ℝ) : ℝ :=
  min (A (∑ i∈I,l i)) (C (∑ i∈I,u i))-b

def qLevel {k : ℕ} (I : Finset (Fin k)) (m : ℕ) (j : Label k m) : ℚ :=
  qVLo (∑ i∈I,lo m j i) (∑ i∈I,hi m j i)-buffer m

theorem qLevel_cast {k : ℕ} (I : Finset (Fin k)) (m : ℕ) (j : Label k m) :
    (qLevel I m j : ℝ) = realCap I (realPoint (lo m j)) (realPoint (hi m j)) (width m) := by
  simp only [qLevel,Rat.cast_sub,cast_qVLo,Rat.cast_sum,width,realCap,realPoint]

theorem qLevel_second (m : ℕ) (j : Label 2 m) : qLevel secondMask m j=level2 m j := by
  simp [qLevel,level2,P4AOriginalBufferedFallbackCaps.table2,secondMask,lo,hi]
theorem qLevel_third (m : ℕ) (j : Label 3 m) : qLevel thirdMask m j=level3 m j := by
  simp [qLevel,level3,P4AOriginalBufferedFallbackCaps.table3,thirdMask,lo,hi]

def lowerGood {k : ℕ} [NeZero k] (I : Finset (Fin k)) (l u : Point k) (b : ℝ) : Prop :=
  C (l 0)<realCap I l u b ∧ (1/2 : ℝ)<realCap I l u b ∧
    (∀ i,prefixSquareExpr u i<realCap I l u b) ∧
    (∀ i∉I,selectedSquareExpr I u i<realCap I l u b)

theorem realCap_diagonal {k : ℕ} (I : Finset (Fin k)) (t : Point k) :
    realCap I t t 0=v (∑ i∈I,t i) := by rw [realCap,sub_zero,←v_eq_min]

theorem continuous_realCap {k : ℕ} (I : Finset (Fin k)) :
    Continuous (fun p : (Point k × Point k) × ℝ => realCap I p.1.1 p.1.2 p.2) := by
  unfold realCap A C
  fun_prop

/-- An actual strict center supplies one radius for BOTH rational
corners and the small rational buffer, including all finite mask gates.
-/
theorem exists_endpoint_radius {k a : ℕ} [NeZero k]
    (I : Finset (Fin k)) (slack : Point k → Point k → Fin a → ℝ)
    (hc : ∀ i,Continuous (fun p : Point k × Point k => slack p.1 p.2 i))
    (t : Point k) (hs : ∀ i,0<slack t t i) (hl : lowerGood I t t 0) :
    ∃ d : ℝ,0<d ∧ ∀ l u : Point k,∀ b : ℝ,
      dist l t<d → dist u t<d → |b|<d →
      (∀ i,0<slack l u i) ∧ lowerGood I l u b := by
  let p0 : (Point k × Point k) × ℝ := ((t,t),0)
  have hcap := continuous_realCap I
  have hsl : ∀ᶠ p : (Point k × Point k) × ℝ in 𝓝 p0,∀ i,0<slack p.1.1 p.1.2 i := by
    apply eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt ((hc i).comp continuous_fst).continuousAt (hs i)
  have hC : Continuous (fun p : (Point k × Point k) × ℝ => C (p.1.1 0)) := by
    unfold C
    fun_prop
  have hold : ∀ᶠ p : (Point k × Point k) × ℝ in 𝓝 p0,
      C (p.1.1 0)<realCap I p.1.1 p.1.2 p.2 :=
    hC.continuousAt.eventually_lt hcap.continuousAt hl.1
  have hhalf : ∀ᶠ p : (Point k × Point k) × ℝ in 𝓝 p0,
      (1/2 : ℝ)<realCap I p.1.1 p.1.2 p.2 :=
    continuousAt_const.eventually_lt hcap.continuousAt hl.2.1
  have hfull : ∀ᶠ p : (Point k × Point k) × ℝ in 𝓝 p0,
      ∀ i,prefixSquareExpr p.1.2 i<realCap I p.1.1 p.1.2 p.2 := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_prefixSquareExpr i).comp (continuous_snd.comp continuous_fst)).continuousAt.eventually_lt
      hcap.continuousAt (hl.2.2.1 i)
  have hsel : ∀ᶠ p : (Point k × Point k) × ℝ in 𝓝 p0,
      ∀ i∉I,selectedSquareExpr I p.1.2 i<realCap I p.1.1 p.1.2 p.2 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i∈I
    · exact Eventually.of_forall (fun _ h => False.elim (h hi))
    · have hci : Continuous (fun p : (Point k × Point k) × ℝ => selectedSquareExpr I p.1.2 i) :=
        (continuous_selectedSquareExpr I i).comp (continuous_snd.comp continuous_fst)
      have hlt : selectedSquareExpr I p0.1.2 i < realCap I p0.1.1 p0.1.2 p0.2 :=
        hl.2.2.2 i hi
      exact (hci.continuousAt.eventually_lt hcap.continuousAt hlt).mono (fun _ h _ => h)
  obtain ⟨d,hd,hball⟩ := Metric.eventually_nhds_iff.mp
    (hsl.and (hold.and (hhalf.and (hfull.and hsel))))
  refine ⟨d,hd,?_⟩
  intro l u b hl' hu' hb
  apply hball (y := ((l,u),b))
  simp only [p0,Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt (max_lt hl' hu') hb

theorem qLevel_upper {k : ℕ} (I : Finset (Fin k)) (m : ℕ) (j : Label k m) :
    qLevel I m j<selectedCapUpper I (299/500) (lo m j) (hi m j) := by
  have hle (i : Fin k) : (lo m j i : ℝ) ≤ (hi m j i : ℝ) := by
    have h1 := congrFun (cast_qLogPrimeMeshLo 0 (19/96) m j) i
    have h2 := congrFun (cast_qLogPrimeMeshHi 0 (19/96) m j) i
    norm_num only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at h1 h2
    rw [lo,hi,h1,h2,logPrimeMeshHi_eq_lo_add_step]
    exact le_add_of_nonneg_right (logPrimeMeshStep_pos (by norm_num) m).le
  have hsum : ((∑ i∈I,lo m j i : ℚ) : ℝ)≤((∑ i∈I,hi m j i : ℚ) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum (fun i _ => hle i)
  have hv := (qVLo_le_v (le_refl ((∑ i∈I,lo m j i : ℚ) : ℝ)) hsum).trans
    (v_le_cap ((∑ i∈I,lo m j i : ℚ) : ℝ))
  have htheta : qVLo (∑ i∈I,lo m j i) (∑ i∈I,hi m j i)<(299/500 : ℚ) := by
    apply (Rat.cast_lt (K := ℝ)).mp
    exact hv.trans_lt (by norm_num [VariableEnvelope.cap])
  have hb := buffer_pos m
  unfold selectedCapUpper qLevel
  exact lt_min (by linarith) (by linarith)

theorem qLevel_capRows {k : ℕ} [NeZero k] (I : Finset (Fin k)) (m : ℕ) (j : Label k m)
    (h : lowerGood I (realPoint (lo m j)) (realPoint (hi m j)) (width m)) :
    capRows I (lo m j) (hi m j) (qLevel I m j) := by
  have hold : qC (lo m j 0)<qLevel I m j := by
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [cast_qC,qLevel_cast]
    exact h.1
  have hhalf : (1/2 : ℚ)<qLevel I m j := by
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [qLevel_cast]
    norm_num
    exact h.2.1
  have hfull (i : Fin k) : prefixSquareExpr (hi m j) i<qLevel I m j := by
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [cast_prefixSquareExpr,qLevel_cast]
    exact h.2.2.1 i
  have hsel (i : Fin k) (hi : i∉I) : selectedSquareExpr I (P4AFallbackCanonicalBanks.hi m j) i<qLevel I m j := by
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [cast_selectedSquareExpr,qLevel_cast]
    exact h.2.2.2 i hi
  refine ⟨?_,qLevel_upper I m j⟩
  apply (Finset.max'_lt_iff _ _).mpr
  intro v hv
  simp only [selectedCapLowerSet,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hv
  rcases hv with rfl | rfl | ⟨i,_,rfl⟩ | ⟨i,hi,rfl⟩
  · exact hold
  · exact hhalf
  · exact hfull i
  · exact hsel i (Finset.mem_sdiff.mp hi).2

/-- Uniform canonical owners on a compact set, before every physical
cutoff or target. The final concrete second/third modules prove these
strict center rows from the actual manuscript trims.
-/
theorem exists_compact_endpoint_cover {k a : ℕ} [NeZero k]
    (I : Finset (Fin k)) (slack : Point k → Point k → Fin a → ℝ)
    (hc : ∀ i,Continuous (fun p : Point k × Point k => slack p.1 p.2 i))
    (K : Set (Point k)) (hK : IsCompact K)
    (hs : ∀ t∈K,∀ i,0<slack t t i) (hl : ∀ t∈K,lowerGood I t t 0) :
    ∃ m0 : ℕ,2≤ m0 ∧ ∀ m : ℕ,m0≤ m → ∀ t∈K,∀ j : Label k m,
      t∈logPrimeMeshCell 0 (19/96) m j →
      (∀ i,0<slack (realPoint (lo m j)) (realPoint (hi m j)) i) ∧
        capRows I (lo m j) (hi m j) (qLevel I m j) := by
  apply exists_uniform_threshold_on_compact_of_local_nhds K hK
    (fun m t => ∀ j : Label k m,t∈logPrimeMeshCell 0 (19/96) m j →
      (∀ i,0<slack (realPoint (lo m j)) (realPoint (hi m j)) i) ∧
        capRows I (lo m j) (hi m j) (qLevel I m j))
  intro t ht
  obtain ⟨d,hd,hedge⟩ := exists_endpoint_radius I slack hc t (hs t ht) (hl t ht)
  have hsmall : ∀ᶠ m : ℕ in atTop,
      logPrimeMeshStep 0 (19/96) m<d/4 ∧ width m<d :=
    ((tendsto_logPrimeMeshStep 0 (19/96)).eventually (gt_mem_nhds (by positivity))).and
      (width_tendsto.eventually (gt_mem_nhds hd))
  obtain ⟨m0,hm0⟩ := eventually_atTop.mp hsmall
  refine ⟨m0,Metric.eventually_nhds_iff.mpr ⟨d/4,by positivity,?_⟩⟩
  intro x hx m hm j hj
  obtain ⟨hlo,hhi⟩ := logPrimeMesh_endpoints_dist_le_step (by norm_num : (0 : ℝ)≤19/96) hj
  have hlx : dist (realPoint (lo m j)) t<d := by
    have he : realPoint (lo m j)=logPrimeMeshLo 0 (19/96) m j := by
      funext i
      change (qLogPrimeMeshLo 0 (19/96) m j i : ℝ) = logPrimeMeshLo 0 (19/96) m j i
      have hh := congrFun (cast_qLogPrimeMeshLo 0 (19/96) m j) i
      norm_num only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at hh
      exact hh
    rw [he]
    exact (dist_triangle _ x t).trans_lt (by linarith [(hm0 m hm).1])
  have hux : dist (realPoint (hi m j)) t<d := by
    have he : realPoint (hi m j)=logPrimeMeshHi 0 (19/96) m j := by
      funext i
      change (qLogPrimeMeshHi 0 (19/96) m j i : ℝ) = logPrimeMeshHi 0 (19/96) m j i
      have hh := congrFun (cast_qLogPrimeMeshHi 0 (19/96) m j) i
      norm_num only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at hh
      exact hh
    rw [he]
    exact (dist_triangle _ x t).trans_lt (by linarith [(hm0 m hm).1])
  have H := hedge _ _ (width m) hlx hux (by simpa only [abs_of_pos (width_pos m)] using (hm0 m hm).2)
  exact ⟨H.1,qLevel_capRows I m j H.2⟩

end
end ImbalancedChen.P4AFallbackCompactEndpointCover

namespace ImbalancedChen.P4AFallbackOriginalCompactTrims
noncomputable section
open scoped Classical BigOperators Topology
open Set Filter VariableEnvelope
open P4AFallbackCanonicalBanks P4AFallbackCompactEndpointCover
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
def qSlacks2 (l u : QPoint 2) : Fin 5 → ℚ :=
  ![l 0-25/128,19/96-u 0,l 1-(2*qC (l 0)-1),l 0-u 1,qC (u 0)-3*u 0]
def slacks2 (l u : Point 2) : Fin 5 → ℝ :=
  ![l 0-25/128,19/96-u 0,l 1-(2*C (l 0)-1),l 0-u 1,C (u 0)-3*u 0]

def qSlacks3 (l u : QPoint 3) : Fin 11 → ℚ :=
  ![l 0-25/128,19/96-u 0,l 2,l 1-u 2,l 1+l 2-(2*qC (l 0)-1),
    l 0-u 1-u 2,18*l 2-5*(u 1+u 2),l 2-5/96,3/16-u 1,
    qC (u 0)-3*u 0,qC (u 0)-u 0-u 1-3*u 2]
def slacks3 (l u : Point 3) : Fin 11 → ℝ :=
  ![l 0-25/128,19/96-u 0,l 2,l 1-u 2,l 1+l 2-(2*C (l 0)-1),
    l 0-u 1-u 2,18*l 2-5*(u 1+u 2),l 2-5/96,3/16-u 1,
    C (u 0)-3*u 0,C (u 0)-u 0-u 1-3*u 2]

theorem corners2_iff (l u : QPoint 2) : corners2 l u ↔ ∀ i,0<qSlacks2 l u i := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩ i
    fin_cases i <;> norm_num [qSlacks2] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    change 0 < l 0-25/128 at h0
    change 0 < 19/96-u 0 at h1
    change 0 < l 1-(2*qC (l 0)-1) at h2
    change 0 < l 0-u 1 at h3
    change 0 < qC (u 0)-3*u 0 at h4
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
theorem corners3_iff (l u : QPoint 3) : corners3 l u ↔ ∀ i,0<qSlacks3 l u i := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ i
    fin_cases i <;> norm_num [qSlacks3] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    have h9 := h 9
    have h10 := h 10
    change 0 < l 0-25/128 at h0
    change 0 < 19/96-u 0 at h1
    change 0 < l 2 at h2
    change 0 < l 1-u 2 at h3
    change 0 < l 1+l 2-(2*qC (l 0)-1) at h4
    change 0 < l 0-u 1-u 2 at h5
    change 0 < 18*l 2-5*(u 1+u 2) at h6
    change 0 < l 2-5/96 at h7
    change 0 < 3/16-u 1 at h8
    change 0 < qC (u 0)-3*u 0 at h9
    change 0 < qC (u 0)-u 0-u 1-3*u 2 at h10
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
theorem slacks2_cast (l u : QPoint 2) (i : Fin 5) :
    slacks2 (realPoint l) (realPoint u) i=(qSlacks2 l u i : ℝ) := by
  fin_cases i <;> simp [slacks2,qSlacks2,realPoint,qC,C] <;> ring
theorem slacks3_cast (l u : QPoint 3) (i : Fin 11) :
    slacks3 (realPoint l) (realPoint u) i=(qSlacks3 l u i : ℝ) := by
  fin_cases i <;> simp [slacks3,qSlacks3,realPoint,qC,C] <;> ring

theorem continuous_slacks2 (i : Fin 5) :
    Continuous (fun p : Point 2 × Point 2 => slacks2 p.1 p.2 i) := by
  fin_cases i <;> simp [slacks2,C] <;> fun_prop
theorem continuous_slacks3 (i : Fin 11) :
    Continuous (fun p : Point 3 × Point 3 => slacks3 p.1 p.2 i) := by
  fin_cases i <;> simp [slacks3,C] <;> fun_prop

theorem second_slacks_pos (t : Point 2) (ht : SecondRegion (t 0) (t 1)) :
    ∀ i,0<slacks2 t t i := by
  have hv := v_eq_C ht.1.le
  have hc := above_mu_old_cap_gt_cube ht.1 ht.2.1
  rcases ht with ⟨hx,hr,hb,ho⟩
  rw [hv] at hc hb
  dsimp only [mu,rho,C] at hx hr hb hc
  intro i
  fin_cases i <;> simp [slacks2,C] <;> linarith

theorem second_lower_good (t : Point 2) (ht : SecondRegion (t 0) (t 1)) :
    lowerGood secondMask t t 0 := by
  have hs := second_initial_physical_gates ht
  have hv := v_eq_C ht.1.le
  have hhalf : (1/2 : ℝ)<v (t 0) := by
    rw [hv]
    dsimp only [C]
    have htop := ht.2.1
    dsimp only [rho] at htop
    linarith
  unfold lowerGood
  rw [realCap_diagonal]
  have hsum : (∑ i∈secondMask,t i)=t 1 := by simp [secondMask]
  rw [hsum]
  refine ⟨by simpa only [←hv] using hs.2.2.2,hhalf.trans hs.2.2.2,?_,?_⟩
  · intro i
    fin_cases i <;> simp [prefixSquareExpr,Fin.sum_univ_two,Finset.sum_filter] <;> linarith [hs.1,hs.2.1,hs.2.2.2]
  · intro i hi
    fin_cases i <;> simp [secondMask,selectedSquareExpr,Fin.sum_univ_two,Finset.sum_filter] at hi ⊢ <;>
      linarith [hs.2.2.1,hs.2.2.2]

theorem third_lower_good (t : Point 3) (ht : ThirdRegion (t 0) (t 1) (t 2)) :
    lowerGood thirdMask t t 0 := by
  have hs := third_initial_physical_gates ht
  have hv := v_eq_C ht.1.le
  have hhalf : (1/2 : ℝ)<v (t 0) := by
    rw [hv]
    dsimp only [C]
    have htop := ht.2.1
    dsimp only [rho] at htop
    linarith
  unfold lowerGood
  rw [realCap_diagonal]
  have hsum : (∑ i∈thirdMask,t i)=t 1+t 2 := by simp [thirdMask]
  rw [hsum]
  refine ⟨by simpa only [←hv] using hs.2.2.2.2.2,hhalf.trans hs.2.2.2.2.2,?_,?_⟩
  · intro i
    fin_cases i <;> simp [prefixSquareExpr,Fin.sum_univ_three,Finset.sum_filter] <;>
      linarith [hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.2.2]
  · intro i hi
    fin_cases i <;> simp [thirdMask,selectedSquareExpr,Fin.sum_univ_three,Finset.sum_filter] at hi ⊢ <;>
      linarith [hs.2.2.2.2.1,hs.2.2.2.2.2]


theorem third_slacks_pos (t : Point 3) (ht : ThirdRegion (t 0) (t 1) (t 2))
    (hw : 5*(t 1+t 2)<18*t 2) : ∀ i,0<slacks3 t t i := by
  have hv := v_eq_C ht.1.le
  have hfirst := above_mu_old_cap_gt_cube ht.1 ht.2.1
  have hthird := (third_initial_physical_gates ht).2.2.2.1
  rcases ht with ⟨hx,hr,hz,hzy,hb,hs,hwlo,hwhi,hcut,hy⟩
  rw [hv] at hfirst hthird hb
  have hs0 : 0<t 1+t 2 := by linarith
  have hwlo' := (le_div_iff₀ hs0).mp hwlo
  have hcut' : (5/96 : ℝ)<t 2 := by
    dsimp only [rho,C] at hr hb
    linarith
  dsimp only [mu,rho,C] at hx hr hb hfirst hthird
  intro i
  fin_cases i <;> simp [slacks3,C] <;> linarith


theorem good2_of_endpoint (m : ℕ) (j : Label 2 m)
    (hs : ∀ i,0<slacks2 (realPoint (lo m j)) (realPoint (hi m j)) i)
    (hc : capRows secondMask (lo m j) (hi m j) (qLevel secondMask m j)) : good2 m j := by
  refine ⟨(corners2_iff _ _).mpr ?_,?_⟩
  · intro i
    have h := hs i
    rw [slacks2_cast] at h
    exact_mod_cast h
  · simpa only [qLevel_second] using hc

theorem good3_of_endpoint (m : ℕ) (j : Label 3 m)
    (hs : ∀ i,0<slacks3 (realPoint (lo m j)) (realPoint (hi m j)) i)
    (hc : capRows thirdMask (lo m j) (hi m j) (qLevel thirdMask m j)) : good3 m j := by
  refine ⟨(corners3_iff _ _).mpr ?_,?_⟩
  · intro i
    have h := hs i
    rw [slacks3_cast] at h
    exact_mod_cast h
  · simpa only [qLevel_third] using hc



/-- One common mesh threshold covers both strict compact manuscript
regions; every actual half-open cell read at that mesh is licensed.
The equality/weak-ratio boundary is deliberately excluded from the
third compact region and must be paid by the original wall reserve. -/
theorem exists_joint_strict_compact_cover
    (K2 : Set (Point 2)) (K3 : Set (Point 3))
    (hK2 : IsCompact K2) (hK3 : IsCompact K3)
    (h2 : ∀ t ∈ K2, SecondRegion (t 0) (t 1))
    (h3 : ∀ t ∈ K3, ThirdRegion (t 0) (t 1) (t 2) ∧
      5*(t 1+t 2)<18*t 2) :
    ∃ m0 : ℕ, 2≤ m0 ∧ ∀ m ≥ m0,
      (∀ t ∈ K2, ∀ j : Label 2 m, t∈logPrimeMeshCell 0 (19/96) m j →
        (bank m).second j = some (level2 m j)) ∧
      (∀ t ∈ K3, ∀ j : Label 3 m, t∈logPrimeMeshCell 0 (19/96) m j →
        (bank m).third j = some (level3 m j)) := by
  obtain ⟨m2,hm2,hc2⟩ := exists_compact_endpoint_cover secondMask slacks2
    continuous_slacks2 K2 hK2 (fun t ht => second_slacks_pos t (h2 t ht))
    (fun t ht => second_lower_good t (h2 t ht))
  obtain ⟨m3,hm3,hc3⟩ := exists_compact_endpoint_cover thirdMask slacks3
    continuous_slacks3 K3 hK3 (fun t ht => third_slacks_pos t (h3 t ht).1 (h3 t ht).2)
    (fun t ht => third_lower_good t (h3 t ht).1)
  refine ⟨max m2 m3,hm2.trans (le_max_left _ _),?_⟩
  intro m hm
  constructor
  · intro t ht j hj
    obtain ⟨hs,hc⟩ := hc2 m ((le_max_left _ _).trans hm) t ht j hj
    exact (second_some_iff m j _).mpr ⟨good2_of_endpoint m j hs hc,rfl⟩
  · intro t ht j hj
    obtain ⟨hs,hc⟩ := hc3 m ((le_max_right _ _).trans hm) t ht j hj
    exact (third_some_iff m j _).mpr ⟨good3_of_endpoint m j hs hc,rfl⟩

end
end ImbalancedChen.P4AFallbackOriginalCompactTrims
