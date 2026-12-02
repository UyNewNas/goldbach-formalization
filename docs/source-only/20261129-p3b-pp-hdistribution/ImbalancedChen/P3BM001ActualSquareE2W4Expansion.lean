
import ImbalancedChen.P3BM001ActualSquareE2W4Smooth

/-! F041, ana:W4-expansion. The actual normalized square is expanded
before any norm is taken. The two inverse arguments are transported to
the same modulus c and the product bs1s2. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private reciprocalAt reciprocalAt_eq from ImbalancedChen.Part3E3FixedDTransport
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W2HCarrier from ImbalancedChen.P3BM001ActualSquareE2W2

private theorem f041_char_star {c : ℕ} [NeZero c] (u : ZMod c) :
    star (ZMod.stdAddChar u) = ZMod.stdAddChar (-u) := by
  have hn : ZMod.stdAddChar u ≠ 0 := by
    intro hz
    have h := stdAddChar_norm u
    rw [hz,norm_zero] at h
    norm_num at h
  apply mul_left_cancel₀ hn
  calc
    _ = (1:ℂ) := by rw [← starRingEnd_apply, Complex.mul_conj', stdAddChar_norm]; norm_num
    _ = _ := by rw [← AddChar.map_add_eq_mul, add_neg_cancel]; simp

/-- Both original phases combine into the exact signed difference numerator.
Nonunit arguments vanish consistently, including after the product lift. -/
theorem f041W4Phase_mul_star (b c s₁ s₂ : ℕ) (a f h₁ h₂ : ℤ) (hc : c ≠ 0) :
    reciprocalAt c (b*s₂) (a*h₁*f) *
      star (reciprocalAt c (b*s₁) (a*h₂*f)) =
    reciprocalAt c (b*(s₁*s₂)) (a*f*(h₁*s₁-h₂*s₂)) := by
  let _ : NeZero c := ⟨hc⟩
  simp only [reciprocalAt_eq]
  let u₁ : ZMod c := (b*s₁:ℕ)
  let u₂ : ZMod c := (b*s₂:ℕ)
  let v : ZMod c := (b*(s₁*s₂):ℕ)
  change reciprocalPhase c (a*h₁*f) u₂ *
    star (reciprocalPhase c (a*h₂*f) u₁) =
    reciprocalPhase c (a*f*(h₁*s₁-h₂*s₂)) v
  have h₂v : u₂*(s₁:ZMod c) = v := by dsimp [u₂,v]; push_cast; ring
  have h₁v : u₁*(s₂:ZMod c) = v := by dsimp [u₁,v]; push_cast; ring
  by_cases hv : IsUnit v
  · have hu₁ : IsUnit u₁ := (IsUnit.mul_iff.mp
      (show IsUnit (u₁*(s₂:ZMod c)) by rw [h₁v]; exact hv)).1
    have hu₂ : IsUnit u₂ := (IsUnit.mul_iff.mp
      (show IsUnit (u₂*(s₁:ZMod c)) by rw [h₂v]; exact hv)).1
    have hi₁ : u₁⁻¹ = (s₂:ZMod c)*v⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [← mul_assoc,h₁v,ZMod.mul_inv_of_unit _ hv]
    have hi₂ : u₂⁻¹ = (s₁:ZMod c)*v⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [← mul_assoc,h₂v,ZMod.mul_inv_of_unit _ hv]
    simp only [reciprocalPhase,if_pos hv,if_pos hu₁,if_pos hu₂,f041_char_star,
      ← AddChar.map_add_eq_mul,hi₁,hi₂]
    congr 1
    push_cast
    ring
  · have hnot : ¬ (IsUnit u₁ ∧ IsUnit u₂) := by
      intro h
      have h' : IsUnit (s₂:ZMod c) := by
        have hh := h.2
        dsimp [u₂] at hh
        simp only [Nat.cast_mul, IsUnit.mul_iff] at hh
        exact hh.2
      exact hv (h₁v ▸ (h.1.mul h'))
    by_cases hu₁ : IsUnit u₁
    · have hu₂ : ¬ IsUnit u₂ := fun h => hnot ⟨hu₁,h⟩
      simp only [reciprocalPhase,if_neg hv,if_neg hu₂,zero_mul]
    · simp only [reciprocalPhase,if_neg hv,if_neg hu₁,star_zero,mul_zero]

/-- A physical s label and an original signed-frequency offset. -/
def f041W4Labels (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) : Finset (ℕ × ℕ) :=
  (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S)) ×ˢ f041W2HCarrier a k i y

def f041W4H (H : ℝ) (l : ℕ × ℕ) : ℤ := -(⌊H⌋₊:ℤ)+(l.2:ℤ)

/-- The actual coefficient, independent of b,c,f. The original signed
frequency indicator and the residue coprimality stay in this coefficient. -/
def f041W4LabelWeight (a : MediumAtom) (S : ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (l : ℕ × ℕ) : ℂ :=
  if l.1.Coprime a.residue.natAbs ∧ f041W4H H l ≠ 0 ∧
      |(f041W4H H l:ℝ)| ≤ H then f041W2Lambda a p₁ S t l.1 else 0

theorem f041W4Inner_eq_labelSum
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (w : F041W4Key) (hc : w.2.1 ≠ 0) :
    f041W4Inner a k S i y p₁ t H w =
      ∑ l ∈ f041W4Labels a k S i y, f041W4LabelWeight a S p₁ t H l *
        reciprocalAt w.2.1 (w.1*l.1) (a.residue*f041W4H H l*w.2.2) := by
  let _ : NeZero w.2.1 := ⟨hc⟩
  unfold f041W4Inner f041W4Labels
  rw [sum_product]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro j _
  let h : ℤ := -(⌊H⌋₊:ℤ)+(j:ℤ)
  let L := f041W2Lambda a p₁ S t s
  let P := reciprocalAt w.2.1 (w.1*s) (a.residue*h*w.2.2)
  change (if s.Coprime (a.residue.natAbs*w.2.1) ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H then
      L*P else 0) = (if s.Coprime a.residue.natAbs ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H then
      L else 0)*P
  by_cases hs : s.Coprime w.2.1
  · by_cases hg : s.Coprime a.residue.natAbs ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H
    · have hg' : s.Coprime (a.residue.natAbs*w.2.1) ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H :=
        ⟨Nat.coprime_mul_iff_right.mpr ⟨hg.1,hs⟩,hg.2⟩
      rw [if_pos hg',if_pos hg]
    · have hg' : ¬ (s.Coprime (a.residue.natAbs*w.2.1) ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H) :=
        fun hp => hg ⟨(Nat.coprime_mul_iff_right.mp hp.1).1,hp.2⟩
      rw [if_neg hg',if_neg hg,zero_mul]
  · have hnot : ¬ IsUnit (((w.1*s:ℕ):ZMod w.2.1)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_left]
      exact fun h => hs h.2
    have hp0 : P = 0 := by
      dsimp only [P]
      rw [reciprocalAt_eq,reciprocalPhase,if_neg hnot]
    simp [hp0]

/-- l carries (s2,h1), l' carries (s1,h2), exactly as in the frozen
W4 expansion and beta definition. -/
def f041W4PairTerm (a : MediumAtom) (S : ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (w : F041W4Key)
    (l l' : ℕ × ℕ) : ℂ :=
  f041W4LabelWeight a S p₁ t H l * star (f041W4LabelWeight a S p₁ t H l') *
    reciprocalAt w.2.1 (w.1*(l'.1*l.1))
      (a.residue*w.2.2*(f041W4H H l*l'.1-f041W4H H l'*l.1))

theorem f041W4Inner_norm_sq_eq_expansion
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (w : F041W4Key) (hc : w.2.1 ≠ 0) :
    ((‖f041W4Inner a k S i y p₁ t H w‖^2:ℝ):ℂ) =
      ∑ l ∈ f041W4Labels a k S i y, ∑ l' ∈ f041W4Labels a k S i y,
        f041W4PairTerm a S p₁ t H w l l' := by
  rw [f041W4Inner_eq_labelSum a k S i y p₁ t H w hc,
    complex_norm_sq_sum_eq_double_star]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro l' _
  simp only [star_mul,f041W4PairTerm]
  calc
    _ = (f041W4LabelWeight a S p₁ t H l *
        star (f041W4LabelWeight a S p₁ t H l')) *
      (reciprocalAt w.2.1 (w.1*l.1) (a.residue*f041W4H H l*w.2.2) *
        star (reciprocalAt w.2.1 (w.1*l'.1) (a.residue*f041W4H H l'*w.2.2))) := by ring
    _ = _ := by rw [f041W4Phase_mul_star _ _ _ _ _ _ _ _ hc]

/-- Exact W4 expansion on the full smooth carrier, with the product
weight intact and the label coefficients moved outside the b,c,f sum. -/
theorem f041W4SmoothBlock_eq_expansion
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (psi : ℝ → ℝ) (p : F041W4Block) :
    (f041W4SmoothBlock a k S i y p₁ t H psi p:ℂ) =
      ∑ l ∈ f041W4Labels a k S i y, ∑ l' ∈ f041W4Labels a k S i y,
        ∑ w ∈ f041W4SmoothCarrier p,
          (f041W4SmoothWeight psi p w:ℂ)*f041W4PairTerm a S p₁ t H w l l' := by
  unfold f041W4SmoothBlock
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ w ∈ f041W4SmoothCarrier p,
      ∑ l ∈ f041W4Labels a k S i y, ∑ l' ∈ f041W4Labels a k S i y,
        (f041W4SmoothWeight psi p w:ℂ)*f041W4PairTerm a S p₁ t H w l l' := by
      apply sum_congr rfl
      intro w hw
      have hc : w.2.1 ≠ 0 :=
        (smoothMajorantCarrier_pos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
          (mem_product.mp (mem_product.mp (mem_filter.mp hw).1).2).1).ne'
      rw [Complex.ofReal_mul,f041W4Inner_norm_sq_eq_expansion a k S i y p₁ t H w hc]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_comm]

end
end ImbalancedChen.Part3.M001

