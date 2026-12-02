import ImbalancedChen.P3BM001ActualSquareE2W2

/-! Actual outer support and denominator budget for ana:first-Cauchy.
No outer arithmetic restriction has yet been discarded. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041W2Gate f041W2Coeff f041W2FCarrier f041W2HCarrier
  f041W2OuterRectangle f041W2InnerTerm from ImbalancedChen.P3BM001ActualSquareE2W2
open private f041Z f041Gamma2_norm_le_one f041Gamma3_norm_le_one
  f041Gamma2 f041Gamma3 f041UpperWeight from ImbalancedChen.P3BM001ActualSquareE2Factors

/-- The recovered q_f identity implies the actual W3 congruence with
modulus d*|f|, retaining the sign of f before this implication. -/
theorem f041W2Gate_modEq
    (a : MediumAtom) (d k sep : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (n₁ n₂ r₁ r₂ s₂ : ℕ) (f : ℤ)
    (hg : f041W2Gate a d k sep i y n₁ n₂ r₁ r₂ s₂ f) :
    Nat.ModEq (d*f.natAbs) n₁ n₂ := by
  let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
  have he : ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂ := hg.2.1
  have ha := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
  have hn : d*f.natAbs ∣ ((n₁:ℤ)-n₂).natAbs :=
    ⟨qf, by rw [← ha]; ring⟩
  have hi : ((d*f.natAbs:ℕ):ℤ) ∣ (n₁:ℤ)-n₂ :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hn)
  apply Nat.modEq_iff_dvd.mpr
  simpa only [neg_sub] using dvd_neg.mpr hi

/-- On an occupied outer row the modulus and reciprocal numerator in
W3 are coprime; this uses the actual clean gate, not a free phase. -/
theorem f041W2Gate_coprime
    (a : MediumAtom) (d k sep : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (n₁ n₂ r₁ r₂ s₂ : ℕ) (f : ℤ)
    (hg : f041W2Gate a d k sep i y n₁ n₂ r₁ r₂ s₂ f) :
    (n₂*r₁).Coprime (n₁*(s₂*r₂)) := by
  have hc := hg.2.2.1
  simp only [E3Finite.cleanGate, Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right] at hc ⊢
  aesop (add safe forward [Nat.Coprime.symm])

private theorem f041_upper_weight_norm_le_one
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d b : ℕ) (p z : ℕ × ℕ) :
    ‖f041UpperWeight a d b p z‖ ≤ 1 := by
  unfold f041UpperWeight
  split_ifs
  · rw [norm_mul]
    simpa only [one_mul] using mul_le_mul
      (f041Gamma2_norm_le_one ha p.1 z.1)
      (f041Gamma3_norm_le_one ha p.2 z.2) (norm_nonneg _) zero_le_one
  · simp

/-- Exact actual outer coefficient budget on a fixed common rough
block with lower endpoints R,S and q0. All norm bounds are supplied
by the physical admissibility and common Fourier envelope. -/
theorem f041W2Coeff_norm_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep S b₁ b₂ Q R : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ p₂ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a))
    (n₁ n₂ r₁ r₂ s₂ : ℕ) (f : ℤ)
    (hn₂ : n₂ ∈ a.alphaCarrier)
    (hS : 0 < S) (hQ : 0 < Q) (hR : 0 < R)
    (hq : Q ≤ actualSquareE3CellLo a k i (.inl 0))
    (hr₁ : R ≤ r₁) (hr₂ : R ≤ r₂) (hs₂ : S ≤ s₂) :
    ‖f041W2Coeff a d k sep S b₁ b₂ i y p₁ p₂ t n₁ n₂ r₁ r₂ s₂ f‖ ≤
      1 / ((S*Q*R*(S*R):ℕ):ℝ) := by
  let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
  unfold f041W2Coeff
  dsimp only
  split_ifs with hg
  · have hqf : Q ≤ qf := hq.trans (mem_Icc.mp hg.2.1).1
    have hn₁ : n₁ ∈ a.alphaCarrier := hg.2.2.2.2
    have ha0 := ha
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hα,_⟩ := ha0
    have hN : 2 ≤ f041FourierPeriod a := by unfold f041FourierPeriod; omega
    have h₁ := f041Gamma3_norm_le_one ha p₁.2 r₁
    have h₂ := f041FourierRowCoeff_norm_le hN b₁ r₁ t
    have h₃ := f041_upper_weight_norm_le_one ha d b₂ p₂ (s₂,r₂)
    have h₄ := hα n₁ hn₁
    have h₅ := hα n₂ hn₂
    rw [norm_div, Complex.norm_natCast]
    have hnum : ‖f041Gamma3 a p₁.2 r₁ * f041FourierRowCoeff (f041FourierPeriod a) b₁ r₁ t *
      star (f041UpperWeight a d b₂ p₂ (s₂,r₂)) * (a.alpha n₁ * star (a.alpha n₂))‖ ≤ 1 := by
      simp only [norm_mul, norm_star]
      calc
        _ ≤ (1:ℝ)*1*1*(1*1) := by gcongr
        _ = _ := by norm_num
    have hden : S*Q*R*(S*R) ≤ S*qf*r₁*(s₂*r₂) := by gcongr
    have hdenpos : 0 < S*Q*R*(S*R) := by positivity
    have hdenpos' : 0 < (S*Q*R*(S*R):ℕ) := hdenpos
    calc
      _ ≤ 1 / ((S*qf*r₁*(s₂*r₂):ℕ):ℝ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hdenpos')
        (by exact_mod_cast hden)
  · rw [norm_zero]
    positivity

end
end ImbalancedChen.Part3.M001

