import ImbalancedChen.P5OriginalRestoreLayerLower

/-! F073: the source's eight clipped layers and the directed integer
floor at scale 2^80. The actual finite bank supplies all history and
residual range checks. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Set MeasureTheory Filter
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor

def restoreCap (box : RestoreBox) : ℝ := qCap box (winningCode box)

def layerEdge (box : RestoreBox) (j : ℕ) : ℝ :=
  (qA0 box : ℝ) + (j : ℝ) * ((qA1 box : ℝ) - (qA0 box : ℝ))/8

def layerRegion (box : RestoreBox) (j : Fin 8) : Set (Fin 4 → ℝ) :=
  m800Region box (layerEdge box j.val) (layerEdge box (j.val+1))

private theorem sourceBank_clip (box : RestoreBox) (h : box ∈ sourceBank) :
    (qA0 box : ℝ) < (qA1 box : ℝ) := by
  unfold sourceBank at h
  exact Rat.cast_lt.mpr (Finset.mem_filter.mp h).2.2.2

private theorem sourceBank_lo_pos (box : RestoreBox) (h : box ∈ sourceBank) :
    ∀ i, 0 < m800Lo box i := by
  obtain ⟨ho,hl,_,_⟩ := sourceBank_row box h
  intro i
  have hh : box 3 ≤ box i := ho.antitone (show i ≤ (3:Fin 4) by omega)
  have hm : m800Lo box 3 ≤ m800Lo box i := by
    unfold m800Lo
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by norm_num)
  linarith

private theorem layerEdge_mono (box : RestoreBox) (hb : box ∈ sourceBank) :
    StrictMono (layerEdge box) := by
  intro j k hjk
  have hp := sub_pos.mpr (sourceBank_clip box hb)
  have h : (j:ℝ) < (k:ℝ) := by exact_mod_cast hjk
  unfold layerEdge
  linarith [mul_lt_mul_of_pos_right h hp]

@[simp] theorem layerEdge_zero (box : RestoreBox) :
    layerEdge box 0 = (qA0 box : ℝ) := by simp [layerEdge]

@[simp] theorem layerEdge_eight (box : RestoreBox) :
    layerEdge box 8 = (qA1 box : ℝ) := by
  unfold layerEdge
  norm_num

private theorem layerRegion_subset (box : RestoreBox) (hb : box ∈ sourceBank) (j : Fin 8) :
    layerRegion box j ⊆ m800Region box (qA0 box) (qA1 box) := by
  intro t ht
  obtain ⟨hx,hlo,hhi⟩ := (mem_m800Region _ _ _ _).mp ht
  have hm := (layerEdge_mono box hb).monotone
  apply (mem_m800Region _ _ _ _).mpr
  refine ⟨hx,?_,?_⟩
  · have h := hm (show 0 ≤ j.val by omega)
    rw [layerEdge_zero] at h
    exact h.trans_lt hlo
  · have h := hm (show j.val+1 ≤ 8 by omega)
    rw [layerEdge_eight] at h
    exact hhi.trans_le h

private theorem sourceBank_region_geom (box : RestoreBox) (hb : box ∈ sourceBank) :
    ∀ t ∈ m800Region box (qA0 box) (qA1 box),
      t ∈ logPrimeBox (fun _ => (1/25:ℝ)) (fun _ => (19/125:ℝ)) ∧
      2 ≤ (restoreCap box-∑ i,t i)/t 3 ∧ (restoreCap box-∑ i,t i)/t 3 ≤ 3 := by
  obtain ⟨rho,hr,hrmax,hhist⟩ := sourceBank_common_history
  obtain ⟨ho,hl,hh,_,hc,hfull,hselected,ha0,ha1⟩ := sourceBank_row box hb
  intro t ht
  have hg := m800_region_legal box (qMask (winningCode box)) rho
    (restoreCap box) (qA0 box) (qA1 box) hr.le hrmax ho hl hh (hhist box hb)
    hc hfull hselected ha0 ha1 t ht
  exact ⟨hg.1.1,hg.2.2.2.1.le,hg.2.2.2.2.le⟩

private theorem sourceBank_kernel_integrable (box : RestoreBox) (hb : box ∈ sourceBank) :
    IntegrableOn (restoreKernel (restoreCap box)) (m800Region box (qA0 box) (qA1 box)) := by
  let E := m800Region box (qA0 box) (qA1 box)
  let c := restoreCap box
  have hp := (integrableOn_logPrimeBox_test_cube (by norm_num : (0:ℝ)<1/25)
    (primeTupleMinusProfile (k:=3) c)
    (continuousOn_primeTupleMinusProfile (by norm_num : (0:ℝ)<1/25) c)).mono_set
      (show E ⊆ logPrimeBox (fun _ => (1/25:ℝ)) (fun _ => (19/125:ℝ)) from
        fun t ht => (sourceBank_region_geom box hb t ht).1)
  apply hp.congr_fun _ (measurableSet_primeAffineGateRegion _ _)
  intro t ht
  have hpos (i : Fin 4) : 0 < t i :=
    (sourceBank_lo_pos box hb i).trans (((mem_m800Region _ _ _ _).mp ht).1 i).1
  have hs := (sourceBank_region_geom box hb t ht).2
  have hg : primeTupleOwnCubeForm (k:=3) t ≤ c := by
    have h := (le_div_iff₀ (hpos 3)).mp hs.1
    change (∑ i,t i)+2*t 3 ≤ c
    linarith
  change primeTupleMinusProfile (k:=3) c t * (∏ i,1/t i) = restoreKernel c t
  rw [primeTupleMinusProfile_of_ownCube (k:=3) (hpos 3) hg]
  change (2*Real.exp (-Real.eulerMascheroniConstant)/t 3) *
    MathlibNt.SieveTheory.suzukiContinuousLowerFactor ((c-∑ i,t i)/t 3) *
    (∏ i,1/t i) = restoreKernel c t
  rw [suzukiContinuousLowerFactor_firstInterval_eq _ hs.1 (by linarith [hs.2]),
    Real.exp_neg,Fin.prod_univ_four]
  unfold restoreKernel
  field_simp [ne_of_gt (hpos 0),ne_of_gt (hpos 1),ne_of_gt (hpos 2),ne_of_gt (hpos 3)]
  ring

private theorem layerRegion_disjoint (box : RestoreBox) (hb : box ∈ sourceBank)
    {i j : Fin 8} (hij : i ≠ j) : Disjoint (layerRegion box i) (layerRegion box j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  have h1 := ((mem_m800Region _ _ _ _).mp hi).2
  have h2 := ((mem_m800Region _ _ _ _).mp hj).2
  have hm := (layerEdge_mono box hb).monotone
  rcases lt_or_gt_of_ne hij with h|h
  · have hle := hm (show i.val+1 ≤ j.val by omega)
    linarith [h1.2,h2.1]
  · have hle := hm (show j.val+1 ≤ i.val by omega)
    linarith [h2.2,h1.1]

/-- Only the seven internal affine walls are omitted by the open layer
partition. Their genuine Haar measure is zero. -/
theorem sourceBank_eight_layer_integral (box : RestoreBox) (hb : box ∈ sourceBank) :
    (∫ t in m800Region box (qA0 box) (qA1 box), restoreKernel (restoreCap box) t) =
      ∑ j : Fin 8, ∫ t in layerRegion box j, restoreKernel (restoreCap box) t := by
  have hnull : ∀ᵐ t : Fin 4 → ℝ ∂volume,
      ∀ j : Fin 9, primeTupleOwnCubeForm (k:=3) t ≠ layerEdge box j.val := by
    apply ae_all_iff.mpr
    intro j
    rw [ae_iff]
    simpa only [not_not,← primeOwnCubeLinearForm_apply] using
      affinePrimeWall_volume_zero (primeOwnCubeLinearForm 3) (primeOwnCubeLinearForm_ne_zero 3)
        (layerEdge box j.val)
  have hcover : m800Region box (qA0 box) (qA1 box) =ᵐ[volume]
      ⋃ j : Fin 8, layerRegion box j := by
    filter_upwards [hnull] with t hn
    apply propext
    change t ∈ m800Region box (qA0 box) (qA1 box) ↔ t ∈ ⋃ j : Fin 8, layerRegion box j
    rw [Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨hbox,ha,hb'⟩ := (mem_m800Region _ _ _ _).mp ht
      let A := primeTupleOwnCubeForm (k:=3) t
      have hl : layerEdge box 0 < A := by simpa using ha
      have hu : A < layerEdge box 8 := by simpa using hb'
      have hchoose : ∃ j : Fin 8, layerEdge box j.val < A ∧ A < layerEdge box (j.val+1) := by
        by_contra h
        push Not at h
        have step (j : Fin 8) (hprev : layerEdge box j.val < A) :
            layerEdge box (j.val+1) < A := by
          have hle := h j hprev
          exact lt_of_le_of_ne hle (Ne.symm (hn ⟨j.val+1,by omega⟩))
        have h1 := step 0 hl
        have h2 := step 1 h1
        have h3 := step 2 h2
        have h4 := step 3 h3
        have h5 := step 4 h4
        have h6 := step 5 h5
        have h7 := step 6 h6
        have h8 := step 7 h7
        exact (not_lt_of_ge hu.le) h8
      obtain ⟨j,h1,h2⟩ := hchoose
      exact ⟨j,(mem_m800Region _ _ _ _).mpr ⟨hbox,h1,h2⟩⟩
    · rintro ⟨j,hj⟩
      exact layerRegion_subset box hb j hj
  rw [setIntegral_congr_set hcover]
  have h := integral_biUnion_finset (Finset.univ : Finset (Fin 8))
    (s:=layerRegion box)
    (f:=restoreKernel (restoreCap box))
    (μ:=volume)
    (fun i _ => measurableSet_primeAffineGateRegion _ _)
    (fun i _ j _ hij => layerRegion_disjoint box hb hij)
    (fun i _ => (sourceBank_kernel_integrable box hb).mono_set (layerRegion_subset box hb i))
  simpa only [Finset.mem_univ,Set.iUnion_true] using h

/-- Source's exact final downward integer quotient. The three scaled
coordinate identities are proved by the subsequent integer-source
binding, not replaced with a new integration rule. -/
def restoreLayerFloor (a b V P : ℕ) : ℕ :=
  (800*b*restoreLogFloor a b*2^80*V)/(18*139776^4*a*2^112*P)

theorem restoreLayerFloor_sound (box : RestoreBox) (hb : box ∈ sourceBank)
    (j : Fin 8) (a b V P : ℕ) (hbpos : 0 < b) (ha : 2*b < a) (hP : 0 < P)
    (harg : restoreLayerArg box (restoreCap box) (layerEdge box (j.val+1)) = (a:ℝ)/b)
    (hden : restoreUpperDenom box = (P:ℝ)/(800:ℝ)^5)
    (hvol : volume.real (layerRegion box j) = (V:ℝ)/(72*(111820800:ℝ)^4)) :
    (restoreLayerFloor a b V P : ℝ)/(2^80:ℝ) ≤
      ∫ t in layerRegion box j, restoreKernel (restoreCap box) t := by
  have hp (i : Fin 4) := sourceBank_lo_pos box hb i
  have hu : 0 < m800Hi box 3 := by
    have h := hp 3
    unfold m800Lo m800Hi at *
    linarith
  have hj : layerEdge box (j.val+1) < restoreCap box := by
    have h := (layerEdge_mono box hb).monotone (show j.val+1 ≤ 8 by omega)
    rw [layerEdge_eight] at h
    have hh := (sourceBank_row box hb).2.2.2.2.2.2.2.2
    change (qA1 box : ℝ) ≤ restoreCap box-(13977600:ℝ)⁻¹ at hh
    linarith
  have hbase := m800_layer_integral_lower box (layerEdge box j.val)
    (layerEdge box (j.val+1)) (restoreCap box) hp hj
    (fun t ht => sourceBank_region_geom box hb t (layerRegion_subset box hb j ht))
  change (4*(Real.log (restoreLayerArg box (restoreCap box) (layerEdge box (j.val+1))-1)/restoreLayerArg box (restoreCap box) (layerEdge box (j.val+1)))/restoreUpperDenom box)*volume.real (layerRegion box j) ≤ ∫ t in layerRegion box j, restoreKernel (restoreCap box) t at hbase
  rw [harg,hden,hvol] at hbase
  have hlog := restoreLogFloor_sound a b hbpos ha
  have hbR : (0:ℝ) < b := by exact_mod_cast hbpos
  have haR : (0:ℝ) < a := by exact_mod_cast (show 0<a by omega)
  have hPR : (0:ℝ) < P := by exact_mod_cast hP
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (by positivity : 0≤(a:ℝ)/b)) (by norm_num : (0:ℝ)≤4))
    (by positivity : 0≤(P:ℝ)/(800:ℝ)^5)
  have hnum := mul_le_mul_of_nonneg_right hm (by positivity : 0≤(V:ℝ)/(72*(111820800:ℝ)^4))
  have hfloor : (restoreLayerFloor a b V P:ℝ) ≤
      ((800*b*restoreLogFloor a b*2^80*V:ℕ):ℝ) /
        ((18*139776^4*a*2^112*P:ℕ):ℝ) := Nat.cast_div_le
  have hfloor' := div_le_div_of_nonneg_right hfloor (by positivity : (0:ℝ)≤2^80)
  push_cast at hfloor'
  apply le_trans hfloor'
  apply le_trans _ (hnum.trans hbase)
  -- exact conversion of the two scales: 111820800=800*139776
  field_simp [haR.ne',hbR.ne',hPR.ne']
  ring_nf
  exact le_rfl

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

