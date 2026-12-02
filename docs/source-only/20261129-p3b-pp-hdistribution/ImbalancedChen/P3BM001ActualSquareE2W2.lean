import ImbalancedChen.P3BM001ActualSquareE2Fourier
import ImbalancedChen.Part3ComplexDispersion

/-! F041, ana:W2-definition. Keep the actual fixed-frequency prefix and
move the first rough denominator into the one-variable inner coefficient.
The original clean gate splits before Cauchy, with no dropped condition. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041Z f041SmoothPairs f041RoughPairs f041Gamma2 f041Gamma3
  f041Gamma2_norm_le_one f041Gamma3_norm_le_one f041UpperWeight f041Core
  f041_sum_rectangle_coord from ImbalancedChen.P3BM001ActualSquareE2Factors
open private reciprocalAt from ImbalancedChen.Part3E3FixedDTransport
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (stdAddChar_norm)

/-- Original clean gate without the frequency and first s-slot conditions.
The fixed frequency 1 in the test is only a way to remove the two
frequency inequalities, not a restriction of the summed frequencies. -/
private def f041W2Gate (a : MediumAtom) (d k sep : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (n₁ n₂ r₁ r₂ s₂ : ℕ) (f : ℤ) : Prop :=
  let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
  qf ∈ Icc (actualSquareE3CellLo a k i (.inl 0)) (y (.inl 0)) ∧
    ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂ ∧
    E3Finite.cleanGate d a.residue 1 (a.U/(Real.log a.scale)^sep)
      qf r₁ (s₂*r₂) n₁ n₂ 1 ∧ n₁ ∈ a.alphaCarrier

private theorem f041_cleanGate_split_frequency
    (a : ℤ) (d q s₁ r₁ s₂ r₂ n₁ n₂ : ℕ) (H T : ℝ) (h : ℤ) :
    E3Finite.cleanGate d a H T q (s₁*r₁) (s₂*r₂) n₁ n₂ h ↔
      E3Finite.cleanGate d a 1 T q r₁ (s₂*r₂) n₁ n₂ 1 ∧
        s₁.Coprime (a.natAbs*n₁*r₂*s₂) ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H := by
  rw [Nat.mul_comm s₁ r₁, Nat.mul_comm s₂ r₂,
    actualE3_cleanGate_factor_s1]
  simp only [E3Finite.cleanGate]
  norm_num
  tauto

/-- The manuscript's S*lambda_s*e(s*xi)/s, with the actual physical
gamma2 coefficient and the already fixed cyclic Fourier frequency. -/
def f041W2Lambda (a : MediumAtom) (p : ℕ × ℕ) (S : ℕ)
    (t : ZMod (f041FourierPeriod a)) (s : ℕ) : ℂ :=
  (S:ℂ) * (f041Gamma2 a p.1 s *
    ZMod.stdAddChar (t * (s : ZMod (f041FourierPeriod a)))) / (s:ℂ)

theorem f041W2Lambda_norm_le_one
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (p : ℕ × ℕ) (S s : ℕ) (hs : 0 < s) (hS : S ≤ s)
    (t : ZMod (f041FourierPeriod a)) :
    ‖f041W2Lambda a p S t s‖ ≤ 1 := by
  rw [f041W2Lambda, norm_div, norm_mul, norm_mul, stdAddChar_norm,
    mul_one, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast hs)).2
  calc
    _ ≤ (S:ℝ)*1 := mul_le_mul_of_nonneg_left
      (f041Gamma2_norm_le_one ha p.1 s) (by positivity)
    _ ≤ (s:ℝ) := by simpa using (show (S:ℝ) ≤ s by exact_mod_cast hS)

/-- Actual outer coefficient at a fixed pair of smooth factorizations.
The second product upper cutoff is still present; the first is now in
the Fourier row coefficient. No h or s1 occurs here. -/
private def f041W2Coeff (a : MediumAtom) (d k sep S b₁ b₂ : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ p₂ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a))
    (n₁ n₂ r₁ r₂ s₂ : ℕ) (f : ℤ) : ℂ :=
  let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
  if p₁.1*p₁.2 = d ∧ f041W2Gate a d k sep i y n₁ n₂ r₁ r₂ s₂ f then
    (f041Gamma3 a p₁.2 r₁ * f041FourierRowCoeff (f041FourierPeriod a) b₁ r₁ t *
      star (f041UpperWeight a d b₂ p₂ (s₂,r₂)) *
      (a.alpha n₁ * star (a.alpha n₂))) / ((S*qf*r₁*(s₂*r₂):ℕ):ℂ)
  else 0

private def f041W2InnerTerm (a : MediumAtom) (p₁ : ℕ × ℕ) (S : ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (n₁ n₂ r₁ r₂ s₂ s₁ : ℕ) (f : ℤ) (j : ℕ) : ℂ :=
  let h : ℤ := -(⌊H⌋₊:ℤ)+(j:ℤ)
  if s₁.Coprime (a.residue.natAbs*n₁*r₂*s₂) ∧ h ≠ 0 ∧ |(h:ℝ)| ≤ H then
    f041W2Lambda a p₁ S t s₁ *
      reciprocalAt (n₁*(s₂*r₂)) (n₂*(s₁*r₁)) (a.residue*h*f)
  else 0

private theorem f041W2_denominator_identity
    (L G C Z A P q r s w S : ℂ) (hS : S ≠ 0) :
    (L*(G*C))*Z*(A/(q*(s*r)*w)*P) =
      (G*C*Z*A/(S*q*r*w))*((S*L/s)*P) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (L*(G*C))*Z*(A*(w⁻¹*(r⁻¹*s⁻¹)*q⁻¹)*P) * (S⁻¹*S) := by
      rw [inv_mul_cancel₀ hS, mul_one]
      ring
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- Exact per-term W2 normalization before rearranging the sums. -/
private theorem f041W2_term_eq
    (a : MediumAtom) (d k sep S b₁ b₂ : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p₁ p₂ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (n₁ n₂ r₁ r₂ s₂ s₁ : ℕ) (f : ℤ) (j : ℕ)
    (hS : 0 < S) (_hs : 0 < s₁) :
    let h : ℤ := -(⌊H⌋₊:ℤ)+(j:ℤ)
    let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
    f041FourierWeight a d b₁ p₁ (s₁,r₁) t *
      star (f041UpperWeight a d b₂ p₂ (s₂,r₂)) *
      (if qf ∈ Icc (actualSquareE3CellLo a k i (.inl 0)) (y (.inl 0)) ∧
        ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂ ∧
        E3Finite.cleanGate d a.residue H (a.U/(Real.log a.scale)^sep)
          qf (s₁*r₁) (s₂*r₂) n₁ n₂ h then
        if n₁ ∈ a.alphaCarrier then
          (a.alpha n₁ * star (a.alpha n₂) / ((qf*(s₁*r₁)*(s₂*r₂):ℕ):ℂ)) *
            reciprocalAt (n₁*(s₂*r₂)) (n₂*(s₁*r₁)) (a.residue*h*f)
        else 0 else 0) =
    f041W2Coeff a d k sep S b₁ b₂ i y p₁ p₂ t n₁ n₂ r₁ r₂ s₂ f *
      f041W2InnerTerm a p₁ S t H n₁ n₂ r₁ r₂ s₂ s₁ f j := by
  dsimp only
  rw [f041_cleanGate_split_frequency]
  unfold f041FourierWeight f041W2Coeff f041W2Gate f041W2InnerTerm
  dsimp only
  let h : ℤ := -(⌊H⌋₊:ℤ)+(j:ℤ)
  let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
  let A := qf ∈ Icc (actualSquareE3CellLo a k i (.inl 0)) (y (.inl 0))
  let B := ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂
  let C := E3Finite.cleanGate d a.residue 1 (a.U/(Real.log a.scale)^sep)
    qf r₁ (s₂*r₂) n₁ n₂ 1
  let D := n₁ ∈ a.alphaCarrier
  let E := s₁.Coprime (a.residue.natAbs*n₁*r₂*s₂)
  let F := h ≠ 0
  let G := |(h:ℝ)| ≤ H
  by_cases hp : p₁.1*p₁.2 = d
  · rw [if_pos hp]
    by_cases ho : A ∧ B ∧ C ∧ D
    · have houter : p₁.1*p₁.2 = d ∧ A ∧ B ∧ C ∧ D :=
        ⟨hp, ho⟩
      rw [if_pos houter]
      by_cases hi : E ∧ F ∧ G
      · have hall : A ∧ B ∧ C ∧ E ∧ F ∧ G :=
          ⟨ho.1,ho.2.1,ho.2.2.1,hi⟩
        rw [if_pos hall, if_pos ho.2.2.2, if_pos hi]
        unfold f041W2Lambda
        simp only [Nat.cast_mul]
        exact f041W2_denominator_identity _ _ _ _ _ _ _ _ _ _ _
          (by exact_mod_cast hS.ne')
      · have hn : ¬ (A ∧ B ∧ C ∧ E ∧ F ∧ G) :=
          fun h => hi h.2.2.2
        rw [if_neg hn, if_neg hi, mul_zero, mul_zero]
    · have hn' : ¬ (p₁.1*p₁.2 = d ∧ A ∧ B ∧ C ∧ D) :=
        fun h => ho h.2
      rw [if_neg hn', zero_mul]
      by_cases hg : A ∧ B ∧ C ∧ E ∧ F ∧ G
      · have hd : ¬ D := fun h => ho ⟨hg.1,hg.2.1,hg.2.2.1,h⟩
        rw [if_pos hg, if_neg hd, mul_zero]
      · rw [if_neg hg, mul_zero]
  · have hn : ¬ (p₁.1*p₁.2 = d ∧ A ∧ B ∧ C ∧ D) := fun h => hp h.1
    rw [if_neg hp, if_neg hn, zero_mul, zero_mul, zero_mul]

private def f041W2OuterRectangle (a : MediumAtom) (k : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) : Finset (E2GridIndex → ℕ) :=
  let lo := actualSquareE3CellLo a k i
  RectangularAbel.rectangle lo
    (Function.update
      (Function.update (Function.update (Function.update y (.inl 0) (lo (.inl 0)))
        (.inl 1) (lo (.inl 1))) (.inl 2) (lo (.inl 2)))
      (.inr ()) (lo (.inr ())))

private def f041W2HCarrier (a : MediumAtom) (k : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) : Finset ℕ :=
  Icc (actualSquareE3CellLo a k i (.inr ())) (y (.inr ()))

private def f041W2FCarrier (a : MediumAtom) (d : ℕ) (i : Fin 3) : Finset ℤ :=
  let F := ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊
  (Icc (-(F:ℤ)) (F:ℤ)).erase 0

/-- Actual normalized inner sum; both original signed-frequency gates
remain inside it. S may be chosen as a rough dyadic lower endpoint. -/
def f041W2Inner (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (n₁ n₂ r₁ r₂ s₂ : ℕ) (f : ℤ) : ℂ :=
  ∑ s₁ ∈ actualRoughSupport (f041Z a) a.Q2,
    ∑ j ∈ f041W2HCarrier a k i y,
      f041W2InnerTerm a p₁ S t H n₁ n₂ r₁ r₂ s₂ s₁ f j

/-- Exact W2 before the later dyadic restriction of each rough slot.
The two smooth factorizations are still actual, independent outer labels. -/
def f041W2Actual (a : MediumAtom) (d k sep S : ℕ) (H : ℝ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ) (t : ZMod (f041FourierPeriod a)) : ℂ :=
  ∑ v ∈ f041W2OuterRectangle a k i y,
    ∑ p₂ ∈ f041SmoothPairs a, ∑ z₂ ∈ f041RoughPairs a,
    ∑ p₁ ∈ f041SmoothPairs a,
    ∑ r₁ ∈ actualRoughSupport (f041Z a) a.Q3,
    ∑ n₂ ∈ a.alphaCarrier, ∑ f ∈ f041W2FCarrier a d i,
      f041W2Coeff a d k sep S b₁ b₂ i y p₁ p₂ t (v (.inl 3)) n₂ r₁ z₂.2 z₂.1 f *
      f041W2Inner a k S i y p₁ t H (v (.inl 3)) n₂ r₁ z₂.2 z₂.1 f

set_option maxHeartbeats 1000000 in
/-- The already verified fixed-frequency Fourier prefix has exactly
the original W2 structure with S/s1 in the inner coefficient.
The common period and all arithmetic masks remain unchanged. -/
theorem actualSquareE3_FourierPrefix_eq_W2
    (a : MediumAtom) (d k sep S : ℕ) (H : ℝ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ) (t : ZMod (f041FourierPeriod a))
    (hS : 0 < S) :
    f041FourierPrefix a d k sep H i y b₁ b₂ t =
      f041W2Actual a d k sep S H i y b₁ b₂ t := by
  let lo := actualSquareE3CellLo a k i
  let q : E2GridIndex := .inl 0
  let w₁ : E2GridIndex := .inl 1
  let w₂ : E2GridIndex := .inl 2
  let hidx : E2GridIndex := .inr ()
  let hi := Function.update (Function.update (Function.update y q (lo q)) w₁ (lo w₁)) w₂ (lo w₂)
  let J := f041W2HCarrier a k i y
  let V := f041W2OuterRectangle a k i y
  let P := f041SmoothPairs a
  let Z := f041RoughPairs a
  let U₁ := actualRoughSupport (f041Z a) a.Q2
  let R₁ := actualRoughSupport (f041Z a) a.Q3
  let N₂ := a.alphaCarrier
  let F := f041W2FCarrier a d i
  unfold f041FourierPrefix
  dsimp only
  rw [f041_sum_rectangle_coord lo hi hidx]
  have hJ : Icc (lo hidx) (hi hidx) = J := by rfl
  rw [hJ]
  change (∑ v ∈ V, ∑ j ∈ J, ∑ p₂ ∈ P, ∑ z₂ ∈ Z, ∑ p₁ ∈ P,
    ∑ z₁ ∈ Z, _) = f041W2Actual a d k sep S H i y b₁ b₂ t
  unfold f041W2Actual f041W2Inner
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₂ _
  rw [sum_comm]
  apply sum_congr rfl
  intro z₂ _
  rw [sum_comm]
  apply sum_congr rfl
  intro p₁ _
  have hz : Z = U₁ ×ˢ R₁ := rfl
  rw [hz]
  simp only [sum_product]
  -- Bring the right side to the left side's order j,s1,r1,n2,f.
  conv_rhs => simp only [mul_sum]
  let g (r n : ℕ) (f : ℤ) (s j : ℕ) :=
    f041W2Coeff a d k sep S b₁ b₂ i y p₁ p₂ t (v (.inl 3)) n r z₂.2 z₂.1 f *
      f041W2InnerTerm a p₁ S t H (v (.inl 3)) n r z₂.2 z₂.1 s f j
  change _ = ∑ r ∈ R₁, ∑ n ∈ N₂, ∑ f ∈ F, ∑ s ∈ U₁, ∑ j ∈ J, g r n f s j
  simp_rw [sum_comm (s := F) (t := U₁)]
  simp_rw [sum_comm (s := N₂) (t := U₁)]
  rw [sum_comm (s := R₁) (t := U₁)]
  simp_rw [sum_comm (s := F) (t := J)]
  simp_rw [sum_comm (s := N₂) (t := J)]
  simp_rw [sum_comm (s := R₁) (t := J)]
  rw [sum_comm (s := U₁) (t := J)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro s₁ hs
  apply sum_congr rfl
  intro r₁ _
  unfold f041Core
  dsimp only
  simp only [Function.update_self]
  rw [mul_sum]
  apply sum_congr rfl
  intro n₂ _
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  exact f041W2_term_eq a d k sep S b₁ b₂ i y p₁ p₂ t H
    (v (.inl 3)) n₂ r₁ z₂.2 z₂.1 s₁ f j hS
    (mem_Icc.mp (mem_filter.mp hs).1).1

end
end ImbalancedChen.Part3.M001

