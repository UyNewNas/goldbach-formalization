import ImbalancedChen.P5OriginalRestoreSourceBank
import ImbalancedChen.P5OriginalRestoreSlabVolume

/-! The literal four-dimensional m800 restoration certificate volume
and directed layer integrand bound. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
open RestoreSlabVolume

def restoreWeights : Fin 4 → ℝ := ![1,1,1,3]

def restorePoly (x w : ℝ) : ℝ :=
  max x 0 ^ 4 - 3*max (x-w) 0 ^ 4 + 3*max (x-2*w) 0 ^ 4 -
  2*max (x-3*w) 0 ^ 4 + 3*max (x-4*w) 0 ^ 4 -
  3*max (x-5*w) 0 ^ 4 + max (x-6*w) 0 ^ 4

theorem restoreDiff_eq_poly (x w : ℝ) :
    diff 4 x [w,w,w,3*w] = restorePoly x w := by
  unfold restorePoly
  simp only [diff]
  ring_nf

private theorem weighted_sum_eq_cube (t : Fin 4 → ℝ) :
    (∑ i,restoreWeights i*t i) = primeTupleOwnCubeForm (k:=3) t := by
  simp [restoreWeights,Fin.sum_univ_four,primeTupleOwnCubeForm,Fin.last]
  ring

theorem m800_cdf (box : RestoreBox) (s : ℝ) :
    cdf (m800Lo box) (m800Hi box) restoreWeights s =
      restorePoly (s-primeTupleOwnCubeForm (k:=3) (m800Lo box)) (1/800) / 72 := by
  have hw : ∀ i, 0 < restoreWeights i := by
    intro i
    fin_cases i  <;> norm_num [restoreWeights]
  have hb : ∀ i,m800Lo box i ≤ m800Hi box i := by
    intro i
    unfold m800Lo m800Hi
    linarith
  rw [cdf_eq_diff 3 _ _ _ _ hb hw, weighted_sum_eq_cube]
  have hfun : (fun i : Fin 4 => restoreWeights i*(m800Hi box i-m800Lo box i)) =
      ![(1/800:ℝ),1/800,1/800,3*(1/800)] := by
    funext i
    fin_cases i  <;> norm_num [restoreWeights,m800Hi,m800Lo]  <;> ring
  rw [hfun]
  change diff 4 _ [1/800,1/800,1/800,3*(1/800)] /
    (((4:ℕ).factorial:ℝ)*∏ i,restoreWeights i) = _
  rw [restoreDiff_eq_poly]
  have hprod : (∏ i,restoreWeights i) = 3 := by
    rw [Fin.prod_univ_four]
    change (1:ℝ)*1*1*3=3
    norm_num
  rw [hprod]
  norm_num

private theorem m800_cdf_finite (box : RestoreBox) (s : ℝ) :
    volume (region (m800Lo box) (m800Hi box) restoreWeights s)  ≠  ⊤ := by
  have hc : IsCompact {t : Fin 4 → ℝ | ∀ i,t i ∈ Icc (m800Lo box i) (m800Hi box i)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply measure_ne_top_of_subset _ hc.measure_ne_top
  intro t ht i
  exact ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩

/-- Strict internal walls do not alter the actual volume of a layer. -/
theorem m800Region_volume (box : RestoreBox) (a b : ℝ) (hab : a ≤ b) :
    volume.real (m800Region box a b) =
      (restorePoly (b-primeTupleOwnCubeForm (k:=3) (m800Lo box)) (1/800) -
       restorePoly (a-primeTupleOwnCubeForm (k:=3) (m800Lo box)) (1/800))/72 := by
  let C := fun s => region (m800Lo box) (m800Hi box) restoreWeights s
  have hsub : C a ⊆ C b := by
    intro t ht
    exact ⟨ht.1,ht.2.trans_le hab⟩
  have hnull : ∀ᵐ t : Fin 4 → ℝ ∂volume, primeTupleOwnCubeForm (k:=3) t  ≠  a := by
    rw [ae_iff]
    simpa only [not_not,← primeOwnCubeLinearForm_apply] using
      affinePrimeWall_volume_zero (primeOwnCubeLinearForm 3) (primeOwnCubeLinearForm_ne_zero 3) a
  have hae : m800Region box a b =ᵐ[volume] C b \ C a := by
    filter_upwards [hnull] with t ht
    apply propext
    change t ∈ m800Region box a b ↔ t ∈ C b \ C a
    rw [mem_m800Region]
    change ((∀ i, m800Lo box i < t i ∧ t i < m800Hi box i) ∧
      a < primeTupleOwnCubeForm (k:=3) t ∧ primeTupleOwnCubeForm (k:=3) t < b) ↔
        ((∀ i,m800Lo box i < t i ∧ t i < m800Hi box i) ∧ (∑ i,restoreWeights i*t i) < b) ∧
          ¬((∀ i,m800Lo box i < t i ∧ t i < m800Hi box i) ∧ (∑ i,restoreWeights i*t i) < a)
    simp only [weighted_sum_eq_cube]
    constructor
    · rintro ⟨hbox,ha,hb⟩
      exact ⟨⟨hbox,hb⟩,fun h => (not_lt_of_ge ha.le) h.2⟩
    · rintro ⟨⟨hbox,hb⟩,hn⟩
      have ha : a ≤ primeTupleOwnCubeForm (k:=3) t := le_of_not_gt (fun h => hn ⟨hbox,h⟩)
      exact ⟨hbox,lt_of_le_of_ne ha (Ne.symm ht),hb⟩
  calc
    _ = volume.real (C b \ C a) := measureReal_congr hae
    _ = volume.real (C b) - volume.real (C a) :=
      measureReal_sdiff (μ := volume) hsub (region_measurable (m800Lo box) (m800Hi box) restoreWeights a) (m800_cdf_finite box b)
    _ = _ := by
      change volume.real (region (m800Lo box) (m800Hi box) restoreWeights b) -
        volume.real (region (m800Lo box) (m800Hi box) restoreWeights a) = _
      rw [← cdf_eq_volume,← cdf_eq_volume,m800_cdf,m800_cdf]
      ring

/-- The exact source normalization with the integer-layer width w=D'/800. -/
theorem restorePoly_scale (x w d : ℝ) (hd : 0 < d) :
    restorePoly (d*x) (d*w) = d^4*restorePoly x w := by
  unfold restorePoly
  have hm (y : ℝ) : max (d*y) 0 = d*max y 0 := by
    by_cases hy : 0 ≤ y
    · rw [max_eq_left (mul_nonneg hd.le hy),max_eq_left hy]
    · have hy' := le_of_not_ge hy
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd.le hy'),max_eq_right hy',mul_zero]
  have h (k : ℝ) : d*x-k*(d*w)=d*(x-k*w) := by ring
  rw [show d*x-d*w=d*(x-w) by ring,h 2,h 3,h 4,h 5,h 6]
  simp only [hm,mul_pow]
  ring

/-- Original sv:slab-volume, in the exact scaled coordinates used by
the source integer certificate. The denominator 72 is the factorial
24 times the fourth weight 3. -/
theorem m800Region_volume_scaled (box : RestoreBox) (a b D : ℝ)
    (hab : a ≤ b) (hD : 0 < D) :
    volume.real (m800Region box a b) =
      (restorePoly (D*(b-primeTupleOwnCubeForm (k:=3) (m800Lo box))) (D/800) -
       restorePoly (D*(a-primeTupleOwnCubeForm (k:=3) (m800Lo box))) (D/800))/(72*D^4) := by
  rw [m800Region_volume box a b hab]
  have he : D/800=D*(1/800) := by ring
  rw [he,restorePoly_scale _ _ D hD,restorePoly_scale _ _ D hD]
  field_simp [hD.ne']


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

