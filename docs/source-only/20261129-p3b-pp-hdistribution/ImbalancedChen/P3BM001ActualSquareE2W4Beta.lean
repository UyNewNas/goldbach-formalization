
import ImbalancedChen.P3BM001ActualSquareE2W4Expansion

/-! F041, ana:beta-definition and ana:off-diagonal-kernel.
The original coefficient is grouped in signed (y,z) without b,c.
The zero determinant and nonzero determinant are split only after the
exact positive-square expansion. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private reciprocalAt from ImbalancedChen.Part3E3FixedDTransport
open private f041W4SignedBlock from ImbalancedChen.P3BM001ActualSquareE2W4Smooth

abbrev F041BetaLabel := (ℕ × ℕ) × (ℕ × ℕ) × ℤ
abbrev F041BetaKey := ℤ × ℕ

def f041BetaLabels (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p : F041W4Block) : Finset F041BetaLabel :=
  f041W4Labels a k S i y ×ˢ (f041W4Labels a k S i y ×ˢ f041W4SignedBlock p.2.2)

def f041BetaKey (H : ℝ) (v : F041BetaLabel) : F041BetaKey :=
  (v.2.2*(f041W4H H v.1*v.2.1.1-f041W4H H v.2.1*v.1.1),
    v.2.1.1*v.1.1)

def f041BetaWeight (a : MediumAtom) (S : ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (v : F041BetaLabel) : ℂ :=
  f041W4LabelWeight a S p₁ t H v.1 * star (f041W4LabelWeight a S p₁ t H v.2.1)

def f041ActualBeta (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (z : F041BetaKey) : ℂ :=
  ∑ v ∈ (f041BetaLabels a k S i y p).filter (fun v => f041BetaKey H v = z),
    f041BetaWeight a S p₁ t H v

def f041BetaImage (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) : Finset F041BetaKey :=
  (f041BetaLabels a k S i y p).image (f041BetaKey H)

def f041BetaKernel (a : MediumAtom) (psi : ℝ → ℝ) (p : F041W4Block)
    (z : F041BetaKey) : ℂ :=
  ∑ b ∈ smoothMajorantCarrier ((2:ℝ)^p.1),
    ∑ c ∈ smoothMajorantCarrier ((2:ℝ)^p.2.1),
      if b.Coprime c then
        (f041W4SmoothWeight psi p (b,c,0):ℂ) *
          reciprocalAt c (b*z.2) (a.residue*z.1)
      else 0

/-- Actual normalized weights remain unit bounded on their original labels. -/
private theorem f041W4LabelWeight_norm_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (l : ℕ × ℕ)
    (hl : l ∈ f041W4Labels a k S i y) (hS : 0 < S) :
    ‖f041W4LabelWeight a S p₁ t H l‖ ≤ 1 := by
  have hlo := (mem_Ico.mp (mem_inter.mp (mem_product.mp hl).1).2).1
  unfold f041W4LabelWeight
  split_ifs
  · exact f041W2Lambda_norm_le_one ha p₁ S l.1 (hS.trans_le hlo) hlo t
  · simp

/-- The count is the actual finite beta fibre (including its masked zero
terms), independent of the future Poisson frequency and b,c. -/
theorem f041ActualBeta_norm_le_fibre_card
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block)
    (z : F041BetaKey) (hS : 0 < S) :
    ‖f041ActualBeta a k S i y p₁ t H p z‖ ≤
      (((f041BetaLabels a k S i y p).filter (fun v => f041BetaKey H v = z)).card:ℝ) := by
  unfold f041ActualBeta
  calc
    _ ≤ ∑ v ∈ (f041BetaLabels a k S i y p).filter (fun v => f041BetaKey H v = z),
        ‖f041BetaWeight a S p₁ t H v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ (f041BetaLabels a k S i y p).filter (fun v => f041BetaKey H v = z),
        (1:ℝ) := by
      apply sum_le_sum
      intro v hv
      have hl := mem_product.mp (mem_filter.mp hv).1
      have hl' := (mem_product.mp hl.2).1
      unfold f041BetaWeight
      rw [norm_mul,norm_star]
      simpa only [one_mul] using mul_le_mul
        (f041W4LabelWeight_norm_le ha k S i y p₁ t H _ hl.1 hS)
        (f041W4LabelWeight_norm_le ha k S i y p₁ t H _ hl' hS)
        (norm_nonneg _) zero_le_one
    _ = _ := by simp

private theorem f041W4_sum_carrier_by_f (p : F041W4Block) (G : F041W4Key → ℂ) :
    (∑ w ∈ f041W4SmoothCarrier p,G w) =
      ∑ f ∈ f041W4SignedBlock p.2.2,
        ∑ b ∈ smoothMajorantCarrier ((2:ℝ)^p.1),
          ∑ c ∈ smoothMajorantCarrier ((2:ℝ)^p.2.1),
            if b.Coprime c then G (b,c,f) else 0 := by
  unfold f041W4SmoothCarrier
  rw [sum_filter]
  simp only [sum_product]
  calc
    _ = ∑ b ∈ smoothMajorantCarrier ((2:ℝ)^p.1),
        ∑ f ∈ f041W4SignedBlock p.2.2,
          ∑ c ∈ smoothMajorantCarrier ((2:ℝ)^p.2.1),
            if b.Coprime c then G (b,c,f) else 0 := by
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ = _ := sum_comm

theorem f041W4SmoothBlock_eq_beta_kernel
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (psi : ℝ → ℝ) (p : F041W4Block) :
    (f041W4SmoothBlock a k S i y p₁ t H psi p:ℂ) =
      ∑ z ∈ f041BetaImage a k S i y H p,
        f041ActualBeta a k S i y p₁ t H p z * f041BetaKernel a psi p z := by
  let T := f041BetaLabels a k S i y p
  let Z := f041BetaImage a k S i y H p
  let A := f041BetaWeight a S p₁ t H
  let K := f041BetaKernel a psi p
  have hm : ∀ v ∈ T, f041BetaKey H v ∈ Z := fun v hv => mem_image_of_mem _ hv
  calc
    _ = ∑ v ∈ T, A v * K (f041BetaKey H v) := by
      rw [f041W4SmoothBlock_eq_expansion]
      simp only [T,f041BetaLabels,sum_product]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro l' _
      rw [f041W4_sum_carrier_by_f]
      apply sum_congr rfl
      intro f _
      unfold A K f041BetaWeight f041BetaKernel f041BetaKey
      simp only [mul_sum]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      by_cases hc : b.Coprime c
      · simp only [if_pos hc,f041W4PairTerm,f041W4SmoothWeight]
        ring
      · simp only [if_neg hc,mul_zero]
    _ = ∑ z ∈ Z, ∑ v ∈ T.filter (fun v => f041BetaKey H v = z),
        A v * K (f041BetaKey H v) := (sum_fiberwise_of_maps_to hm _).symm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      unfold f041ActualBeta
      rw [sum_mul]
      apply sum_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]

/-- Diagonal and nonzero beta contributions are disjoint and exact.
No triangle inequality has been applied to the off-diagonal coefficients. -/
theorem f041W4SmoothBlock_eq_diagonal_add_offDiagonal
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (psi : ℝ → ℝ) (p : F041W4Block) :
    (f041W4SmoothBlock a k S i y p₁ t H psi p:ℂ) =
      (∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 = 0),
        f041ActualBeta a k S i y p₁ t H p z * f041BetaKernel a psi p z) +
      ∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 ≠ 0),
        f041ActualBeta a k S i y p₁ t H p z * f041BetaKernel a psi p z := by
  rw [f041W4SmoothBlock_eq_beta_kernel]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem f041BetaKey_zero_iff_diagonal
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) (v : F041BetaLabel)
    (hv : v ∈ f041BetaLabels a k S i y p) :
    (f041BetaKey H v).1 = 0 ↔
      f041W4H H v.1*v.2.1.1 = f041W4H H v.2.1*v.1.1 := by
  have hf := (mem_product.mp (mem_product.mp hv).2).2
  have hf0 : v.2.2 ≠ 0 := by
    have hh := dyadicCarrier_pos (mem_filter.mp hf).2
    exact Int.natAbs_ne_zero.mp hh.ne'
  change v.2.2*(f041W4H H v.1*v.2.1.1-f041W4H H v.2.1*v.1.1) = 0 ↔ _
  simp only [mul_eq_zero, hf0, false_or, sub_eq_zero]

end
end ImbalancedChen.Part3.M001

