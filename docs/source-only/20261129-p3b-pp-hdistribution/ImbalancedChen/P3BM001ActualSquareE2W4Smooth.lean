
import ImbalancedChen.P3BM001ActualSquareE2W4Subpower

/-! F041, ana:second-Cauchy: enlarge the positive actual W4 image to
the fixed smooth majorant on each occupied dyadic product block. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041W3ActualF f041RowF from ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041W4Key_nonzero f041RowF_natAbs f041W3Row_magnitude_pos from
  ImbalancedChen.P3BM001ActualSquareE2W4Fiber

abbrev F041W4Block := ℕ × ℕ × ℕ

def f041W4Owner (w : F041W4Key) : F041W4Block :=
  (Nat.log2 w.1, Nat.log2 w.2.1, Nat.log2 w.2.2.natAbs)

def f041W4OccupiedBlocks (a : MediumAtom) (d R S : ℕ) (i : Fin 3) :
    Finset F041W4Block :=
  (f041W4Image a d R S i).image f041W4Owner

private def f041W4SignedBlock (j : ℕ) : Finset ℤ :=
  (Icc (-((2:ℕ)^(j+1):ℤ)) ((2:ℕ)^(j+1):ℤ)).filter
    (fun f => f.natAbs ∈ dyadicCarrier j)

def f041W4SmoothCarrier (p : F041W4Block) : Finset F041W4Key :=
  (smoothMajorantCarrier ((2:ℝ)^p.1) ×ˢ
    (smoothMajorantCarrier ((2:ℝ)^p.2.1) ×ˢ f041W4SignedBlock p.2.2)).filter
      (fun w => w.1.Coprime w.2.1)

def f041W4SmoothWeight (psi : ℝ → ℝ) (p : F041W4Block) (w : F041W4Key) : ℝ :=
  psi ((w.1:ℝ)/((2:ℝ)^p.1)) * psi ((w.2.1:ℝ)/((2:ℝ)^p.2.1))

/-- The actual W4 sum on the full smooth support of an occupied block,
using the same physical inner sum. Both signs of f remain explicit. -/
def f041W4SmoothBlock (a : MediumAtom) (k S : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (psi : ℝ → ℝ)
    (p : F041W4Block) : ℝ :=
  ∑ w ∈ f041W4SmoothCarrier p,
    f041W4SmoothWeight psi p w * ‖f041W4Inner a k S i y p₁ t H w‖^2

private theorem f041W4Image_geometry
    (a : MediumAtom) (d R S : ℕ) (i : Fin 3)
    (hU : 1 ≤ a.U) (hR : 0 < R) (hS : 0 < S)
    (w : F041W4Key) (hw : w ∈ f041W4Image a d R S i) :
    0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2.natAbs ∧ w.1.Coprime w.2.1 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hb,hc⟩ := f041W4Key_nonzero a d (f041W3ActualF a d i) R S hU hR hS v hv
  refine ⟨Nat.pos_of_ne_zero hb,Nat.pos_of_ne_zero hc,?_,?_⟩
  · change 0 < (f041RowF v).natAbs
    rw [f041RowF_natAbs]
    exact f041W3Row_magnitude_pos hv
  · exact (mem_filter.mp hv).2

private theorem f041Dyadic_in_smooth {j n : ℕ} (hn : n ∈ dyadicCarrier j) :
    n ∈ smoothMajorantCarrier ((2:ℝ)^j) := by
  obtain ⟨hl,hu⟩ := dyadicCarrier_real_bounds hn
  have hpow : 0 ≤ (2:ℝ)^j := by positivity
  apply mem_Icc.mpr
  constructor
  · exact Nat.ceil_le.mpr (by linarith)
  · apply Nat.le_floor
    rw [pow_succ] at hu
    linarith

private theorem f041W4Owner_mem_smooth
    (w : F041W4Key) (hb : 0 < w.1) (hc : 0 < w.2.1)
    (hf : 0 < w.2.2.natAbs) (hcop : w.1.Coprime w.2.1) :
    w ∈ f041W4SmoothCarrier (f041W4Owner w) := by
  have hbd := (mem_dyadicCarrier_iff_log2 hb).mpr rfl
  have hcd := (mem_dyadicCarrier_iff_log2 hc).mpr rfl
  have hfd := (mem_dyadicCarrier_iff_log2 hf).mpr rfl
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨f041Dyadic_in_smooth hbd,
    mem_product.mpr ⟨f041Dyadic_in_smooth hcd,?_⟩⟩,hcop⟩
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,hfd⟩
  all_goals
    have hh := (mem_Ico.mp hfd).2
    change w.2.2.natAbs < 2^(Nat.log2 w.2.2.natAbs+1) at hh
    simp only [f041W4Owner]
    omega

private theorem f041W4Owner_weight_ge_one (psi : ℝ → ℝ)
    (hpsi : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → 1 ≤ psi x)
    (w : F041W4Key) (hb : 0 < w.1) (hc : 0 < w.2.1) :
    1 ≤ f041W4SmoothWeight psi (f041W4Owner w) w := by
  have hratio (n : ℕ) (hn : 0 < n) :
      1 ≤ (n:ℝ)/((2:ℝ)^Nat.log2 n) ∧
        (n:ℝ)/((2:ℝ)^Nat.log2 n) ≤ 2 := by
    obtain ⟨hl,hu⟩ := dyadicCarrier_real_bounds ((mem_dyadicCarrier_iff_log2 hn).mpr rfl)
    have hp : 0 < (2:ℝ)^Nat.log2 n := by positivity
    rw [pow_succ] at hu
    exact ⟨(le_div_iff₀ hp).2 (by simpa using hl),
      (div_le_iff₀ hp).2 (by linarith)⟩
  have hb' := hratio w.1 hb
  have hc' := hratio w.2.1 hc
  unfold f041W4SmoothWeight f041W4Owner
  exact one_le_mul_of_one_le_of_one_le (hpsi _ hb'.1 hb'.2) (hpsi _ hc'.1 hc'.2)

/-- Enlargement of a nonnegative square, with an explicit actual owner
partition and one common smooth profile. No free W4 bound is assumed. -/
theorem f041W4Image_le_smoothBlocks
    (a : MediumAtom) (d k R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (psi : ℝ → ℝ) (hpsi0 : ∀ x, 0 ≤ psi x)
    (hpsi : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → 1 ≤ psi x)
    (hU : 1 ≤ a.U) (hR : 0 < R) (hS : 0 < S) :
    (∑ w ∈ f041W4Image a d R S i, ‖f041W4Inner a k S i y p₁ t H w‖^2) ≤
      ∑ p ∈ f041W4OccupiedBlocks a d R S i, f041W4SmoothBlock a k S i y p₁ t H psi p := by
  let E := f041W4Image a d R S i
  let P := f041W4OccupiedBlocks a d R S i
  let J (w : F041W4Key) : ℝ := ‖f041W4Inner a k S i y p₁ t H w‖^2
  have hm : ∀ w ∈ E, f041W4Owner w ∈ P := fun w hw => mem_image_of_mem _ hw
  calc
    _ = ∑ p ∈ P, ∑ w ∈ E.filter (fun w => f041W4Owner w = p), J w :=
      (sum_fiberwise_of_maps_to hm J).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      have hsub : E.filter (fun w => f041W4Owner w = p) ⊆ f041W4SmoothCarrier p := by
        intro w hw
        obtain ⟨hb,hc,hf,hcop⟩ := f041W4Image_geometry a d R S i hU hR hS w (mem_filter.mp hw).1
        rw [← (mem_filter.mp hw).2]
        exact f041W4Owner_mem_smooth w hb hc hf hcop
      calc
        _ ≤ ∑ w ∈ E.filter (fun w => f041W4Owner w = p), f041W4SmoothWeight psi p w * J w := by
          apply sum_le_sum
          intro w hw
          obtain ⟨hb,hc,_,_⟩ := f041W4Image_geometry a d R S i hU hR hS w (mem_filter.mp hw).1
          have h1 := f041W4Owner_weight_ge_one psi hpsi w hb hc
          rw [(mem_filter.mp hw).2] at h1
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f041W4Inner a k S i y p₁ t H w‖)
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro w _ _
          exact mul_nonneg (mul_nonneg (hpsi0 _) (hpsi0 _)) (sq_nonneg _)

/-- Original second Cauchy with the full actual smooth W4 block sum,
before the spectral estimate and global W2 assembly. -/
theorem f041W3FixedBlock_le_smoothW4 {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
      (d k R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
      (psi : ℝ → ℝ) (_hpsi0 : ∀ x, 0 ≤ psi x)
      (_hpsi : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → 1 ≤ psi x)
      (_hR : 0 < R) (_hS : 0 < S)
      (_hRcap : (R:ℝ) ≤ 2*a.Q3) (_hScap : (S:ℝ) ≤ 2*a.Q2),
      f041W3FixedBlock a d k R S i y p₁ t H ≤
        K*a.scale^epsilon * ∑ p ∈ f041W4OccupiedBlocks a d R S i,
          f041W4SmoothBlock a k S i y p₁ t H psi p := by
  obtain ⟨K,hK,hbound⟩ := f041W3FixedBlock_le_subpower_W4Image he
  refine ⟨K,hK,?_⟩
  intro B sigma kappa c0 a ha hσ d k R S i y p₁ t H psi hpsi0 hpsi hR hS hRcap hScap
  have hx : 0 < a.scale := mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  exact (hbound a ha hσ d k R S i y p₁ t H hR hS hRcap hScap).trans
    (mul_le_mul_of_nonneg_left
      (f041W4Image_le_smoothBlocks a d k R S i y p₁ t H psi hpsi0 hpsi ha.1 hR hS)
      (by positivity))

end
end ImbalancedChen.Part3.M001

