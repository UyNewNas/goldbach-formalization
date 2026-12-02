import ImbalancedChen.P3BM001ActualSquareE2W3Count

/-!
F041, frozen ana:first-Cauchy, on the four literal rough-owner intervals.
The two r intervals and two s intervals remain independent. The outer
coefficient and inner sum are the existing actual W2 objects, with S1
normalization. No polarization or equality of rough supports is assumed.
The global actual-prefix-to-owned-block identity is a separate obligation.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private f041CongFamily f041W3ActualF f041W2BlockCoeff from
  ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041W2Coeff f041W2Gate from
  ImbalancedChen.P3BM001ActualSquareE2W2
open private f041Gamma3 f041Gamma3_norm_le_one f041UpperWeight from
  ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041_upper_weight_norm_le_one from
  ImbalancedChen.P3BM001ActualSquareE2W2Cauchy

/-- The literal signed, congruent W3 rows on independent outer rough
intervals. Reciprocal coprimality is retained in the finite carrier. -/
def f041W3RectangularRows (a : MediumAtom) (d F R1 R2 S2 : ℕ) :
    Finset F041W3Row :=
  ((f041CongFamily (factorCarrier a.U) d F) ×ˢ
    ((Ico R1 (2*R1) ×ˢ (Ico R2 (2*R2) ×ˢ Ico S2 (2*S2))) ×ˢ
      (univ : Finset Bool))).filter
      (fun v => (v.1.2.2*v.2.1.1).Coprime
        (v.1.2.1*(v.2.1.2.2*v.2.1.2.1)))

theorem f041W3RectangularRows_same
    (a : MediumAtom) (d F R S : ℕ) :
    f041W3RectangularRows a d F R R S = f041W3Rows a d F R S := rfl

/-- Finite row count before the physical logarithmic budget. -/
theorem f041W3RectangularRows_card_le
    (a : MediumAtom) (d F R1 R2 S2 : ℕ) (hd : 0 < d) :
    ((f041W3RectangularRows a d F R1 R2 S2).card:ℝ) ≤
      2*(⌊2*a.U⌋₊+1:ℝ)*
        ((⌊2*a.U⌋₊+1:ℝ)*(1+Real.log (F+1))+F)*R1*R2*S2 := by
  let M := ⌊2*a.U⌋₊
  have hN : factorCarrier a.U ⊆ range (M+1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have hcard := f041CongFamily_card_le (factorCarrier a.U) M d F hd hN
  have hr1 : (Ico R1 (2*R1)).card = R1 := by rw [Nat.card_Ico]; omega
  have hr2 : (Ico R2 (2*R2)).card = R2 := by rw [Nat.card_Ico]; omega
  have hs2 : (Ico S2 (2*S2)).card = S2 := by rw [Nat.card_Ico]; omega
  unfold f041W3RectangularRows
  calc
    _ ≤ ((f041CongFamily (factorCarrier a.U) d F).card:ℝ)*
        ((R1:ℝ)*(R2*S2)*2) := by
      have h := card_filter_le
        ((f041CongFamily (factorCarrier a.U) d F) ×ˢ
          ((Ico R1 (2*R1) ×ˢ (Ico R2 (2*R2) ×ˢ Ico S2 (2*S2))) ×ˢ
            (univ : Finset Bool)))
        (fun v : F041W3Row => (v.1.2.2*v.2.1.1).Coprime
          (v.1.2.1*(v.2.1.2.2*v.2.1.2.1)))
      simp only [card_product, hr1, hr2, hs2, card_univ, Fintype.card_bool] at h
      exact_mod_cast h
    _ ≤ ((M+1:ℝ)*((M+1:ℝ)*(1+Real.log (F+1))+F))*
        ((R1:ℝ)*(R2*S2)*2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by dsimp [M]; ring

/-- The actual signed spacing range and physical medium scale pay the
same constant 132 for independent R1,R2,S2 intervals. -/
theorem f041W3RectangularRows_actual_card_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d R1 R2 S2 : ℕ) (i : Fin 3) (hd : 0 < d) :
    ((f041W3RectangularRows a d (f041W3ActualF a d i) R1 R2 S2).card:ℝ) ≤
      132*a.U^2*R1*R2*S2*Real.log a.scale := by
  obtain ⟨hU,hV,hQ,_,_,hx,_⟩ := ha
  let F : ℕ := f041W3ActualF a d i
  have hcell : (1/2:ℝ) ≤ actualSquareE3CellQScale a i := by
    fin_cases i <;> simp [actualSquareE3CellQScale] <;> linarith
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hden : (1/2:ℝ) ≤ actualSquareE3CellQScale a i*(d:ℝ) := by
    calc
      _ ≤ actualSquareE3CellQScale a i := hcell
      _ = actualSquareE3CellQScale a i*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd1 (by linarith)
  have hdenpos : 0 < actualSquareE3CellQScale a i*(d:ℝ) := by linarith
  have hU0 : 0 ≤ a.U := by linarith
  have hF : (F:ℝ) ≤ 4*a.U := by
    dsimp [F,f041W3ActualF]
    refine (Nat.floor_le (div_nonneg (by positivity) hdenpos.le)).trans ?_
    apply (div_le_iff₀ hdenpos).2
    nlinarith [mul_nonneg hU0
      (show 0 ≤ actualSquareE3CellQScale a i*(d:ℝ)-1/2 by linarith)]
  have hM : (⌊2*a.U⌋₊:ℝ)+1 ≤ 3*a.U := by
    have hh := Nat.floor_le (show 0 ≤ 2*a.U by positivity)
    linarith
  have hscale : a.U ≤ a.scale := by
    unfold MediumAtom.scale
    nlinarith [mul_nonneg hU0 (show 0 ≤ a.V-1 by linarith)]
  have hlog1 : 1 ≤ Real.log a.scale := by
    have hh := Real.log_le_log (Real.exp_pos (Real.exp 1)) hx.le
    rw [Real.log_exp] at hh
    exact (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)).trans hh
  have hlogF : 1+Real.log ((F:ℝ)+1) ≤ 6*Real.log a.scale := by
    have hh := Real.log_le_log (show 0 < (F:ℝ)+1 by positivity)
      (show (F:ℝ)+1 ≤ 5*a.scale by linarith)
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0)
      (ne_of_gt (show 0 < a.scale by linarith))] at hh
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ))
    linarith
  have hF' : (F:ℝ) ≤ 4*a.U*Real.log a.scale := by
    calc
      _ ≤ 4*a.U := hF
      _ = 4*a.U*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog1 (by positivity)
  change ((f041W3RectangularRows a d F R1 R2 S2).card:ℝ) ≤ _
  calc
    _ ≤ 2*(⌊2*a.U⌋₊+1:ℝ)*
        ((⌊2*a.U⌋₊+1:ℝ)*(1+Real.log ((F:ℝ)+1))+F)*R1*R2*S2 :=
      f041W3RectangularRows_card_le a d F R1 R2 S2 hd
    _ ≤ 2*(3*a.U)*((3*a.U)*(6*Real.log a.scale)+
        4*a.U*Real.log a.scale)*R1*R2*S2 := by
      have hl : 0 ≤ Real.log ((F:ℝ)+1) := Real.log_nonneg
        (by have h : 0 ≤ (F:ℝ) := Nat.cast_nonneg _; linarith)
      gcongr
    _ = _ := by ring

/-- The original W2 coefficient on independent lower rough endpoints.
Both smooth factor labels, the second product upper cutoff and the full
outer clean gate remain part of the actual coefficient. -/
theorem f041W2Coeff_rectangular_norm_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep S1 b1 b2 Q R1 R2 S2 : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p1 p2 : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a))
    (n1 n2 r1 r2 s2 : ℕ) (f : ℤ)
    (hn2 : n2 ∈ a.alphaCarrier)
    (hS1 : 0 < S1) (hQ : 0 < Q) (hR1 : 0 < R1)
    (hR2 : 0 < R2) (hS2 : 0 < S2)
    (hq : Q ≤ actualSquareE3CellLo a k i (.inl 0))
    (hr1 : R1 ≤ r1) (hr2 : R2 ≤ r2) (hs2 : S2 ≤ s2) :
    ‖f041W2Coeff a d k sep S1 b1 b2 i y p1 p2 t n1 n2 r1 r2 s2 f‖ ≤
      1 / ((S1*Q*R1*(S2*R2):ℕ):ℝ) := by
  let qf := ((n1:ℤ)-n2).natAbs/(d*f.natAbs)
  unfold f041W2Coeff
  dsimp only
  split_ifs with hg
  · have hqf : Q ≤ qf := hq.trans (mem_Icc.mp hg.2.1).1
    have hn1 : n1 ∈ a.alphaCarrier := hg.2.2.2.2
    have ha0 := ha
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hα,_⟩ := ha0
    have hN : 2 ≤ f041FourierPeriod a := by unfold f041FourierPeriod; omega
    have h1 := f041Gamma3_norm_le_one ha p1.2 r1
    have h2 := f041FourierRowCoeff_norm_le hN b1 r1 t
    have h3 := f041_upper_weight_norm_le_one ha d b2 p2 (s2,r2)
    have h4 := hα n1 hn1
    have h5 := hα n2 hn2
    rw [norm_div, Complex.norm_natCast]
    have hnum : ‖f041Gamma3 a p1.2 r1 *
        f041FourierRowCoeff (f041FourierPeriod a) b1 r1 t *
        star (f041UpperWeight a d b2 p2 (s2,r2)) *
        (a.alpha n1 * star (a.alpha n2))‖ ≤ (1:ℝ) := by
      simp only [norm_mul, norm_star]
      calc
        _ ≤ (1:ℝ)*1*1*(1*1) := by gcongr
        _ = _ := by norm_num
    have hden : S1*Q*R1*(S2*R2) ≤ S1*qf*r1*(s2*r2) := by gcongr
    have hdenpos : 0 < S1*Q*R1*(S2*R2) := by positivity
    calc
      _ ≤ 1 / ((S1*qf*r1*(s2*r2):ℕ):ℝ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le
        (by exact_mod_cast hdenpos) (by exact_mod_cast hden)
  · rw [norm_zero]
    positivity

/-- The actual four-owner W2 sum after extension to the signed,
congruent, coprime carrier. The inner normalization and s1 interval use
S1; the other three rough intervals are independent. -/
def f041W2RectangularBlock (a : MediumAtom)
    (d k sep R1 R2 S1 S2 b1 b2 : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p1 p2 : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (C : Finset (ℕ × ℕ)) : ℂ :=
  ∑ v ∈ f041W3RectangularRows a d (f041W3ActualF a d i) R1 R2 S2,
    f041W2BlockCoeff a d k sep S1 b1 b2 i y p1 p2 t C v *
      f041W3BlockInner a k S1 i y p1 t H v

def f041W3RectangularBlock (a : MediumAtom) (d k R1 R2 S1 S2 : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p1 : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) : ℝ :=
  ∑ v ∈ f041W3RectangularRows a d (f041W3ActualF a d i) R1 R2 S2,
    ‖f041W3BlockInner a k S1 i y p1 t H v‖^2

theorem f041W2RectangularBlock_same
    (a : MediumAtom) (d k sep R S b1 b2 : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p1 p2 : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (C : Finset (ℕ × ℕ)) :
    f041W2RectangularBlock a d k sep R R S S b1 b2 i y p1 p2 t H C =
      f041W2FixedBlock a d k sep R S b1 b2 i y p1 p2 t H C := rfl

private theorem f041W2RectangularBlockCoeff_norm_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep R1 R2 S1 S2 Q b1 b2 : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p1 p2 : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (C : Finset (ℕ × ℕ)) (v : F041W3Row)
    (hv : v ∈ f041W3RectangularRows a d (f041W3ActualF a d i) R1 R2 S2)
    (hS1 : 0 < S1) (hQ : 0 < Q) (hR1 : 0 < R1)
    (hR2 : 0 < R2) (hS2 : 0 < S2)
    (hq : Q ≤ actualSquareE3CellLo a k i (.inl 0)) :
    ‖f041W2BlockCoeff a d k sep S1 b1 b2 i y p1 p2 t C v‖ ≤
      1 / ((S1*Q*R1*(S2*R2):ℕ):ℝ) := by
  have hv' := (mem_product.mp (mem_filter.mp hv).1).2
  have hr := (mem_product.mp hv').1
  have hr1 := (mem_Ico.mp (mem_product.mp hr).1).1
  have hr2 := (mem_Ico.mp (mem_product.mp (mem_product.mp hr).2).1).1
  have hs2 := (mem_Ico.mp (mem_product.mp (mem_product.mp hr).2).2).1
  unfold f041W2BlockCoeff
  split_ifs with h
  · exact f041W2Coeff_rectangular_norm_le ha d k sep S1 b1 b2 Q R1 R2 S2
      i y p1 p2 t v.1.2.1 v.1.2.2 v.2.1.1 v.2.1.2.1 v.2.1.2.2 _
      h.1 hS1 hQ hR1 hR2 hS2 hq hr1 hr2 hs2
  · rw [norm_zero]
    positivity

/-- The first Cauchy inequality for the literal four rough-owner block.
This does not identify the two r owners or the two s owners. -/
theorem f041W2RectangularBlock_first_cauchy
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep R1 R2 S1 S2 Q b1 b2 : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (p1 p2 : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (C : Finset (ℕ × ℕ))
    (hd : 0 < d) (hS1 : 0 < S1) (hQ : 0 < Q)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hS2 : 0 < S2)
    (hq : Q ≤ actualSquareE3CellLo a k i (.inl 0)) :
    ‖f041W2RectangularBlock a d k sep R1 R2 S1 S2 b1 b2 i y p1 p2 t H C‖^2 ≤
      (132*a.U^2*Real.log a.scale/
        ((Q:ℝ)^2*(R1:ℝ)*R2*(S1:ℝ)^2*S2)) *
        f041W3RectangularBlock a d k R1 R2 S1 S2 i y p1 t H := by
  let E := f041W3RectangularRows a d (f041W3ActualF a d i) R1 R2 S2
  let A := f041W2BlockCoeff a d k sep S1 b1 b2 i y p1 p2 t C
  let I := f041W3BlockInner a k S1 i y p1 t H
  let D : ℝ := ((S1*Q*R1*(S2*R2):ℕ):ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hsum : (∑ v ∈ E, ‖A v‖^2) ≤ (E.card:ℝ)*(1/D)^2 := by
    calc
      _ ≤ ∑ _v ∈ E, (1/D)^2 := by
        apply sum_le_sum
        intro v hv
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
          (f041W2RectangularBlockCoeff_norm_le ha d k sep R1 R2 S1 S2 Q b1 b2
            i y p1 p2 t C v hv hS1 hQ hR1 hR2 hS2 hq)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcount : (E.card:ℝ) ≤ 132*a.U^2*R1*R2*S2*Real.log a.scale :=
    f041W3RectangularRows_actual_card_le ha d R1 R2 S2 i hd
  have hQ0 : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hR10 : (R1:ℝ) ≠ 0 := by exact_mod_cast hR1.ne'
  have hR20 : (R2:ℝ) ≠ 0 := by exact_mod_cast hR2.ne'
  have hS10 : (S1:ℝ) ≠ 0 := by exact_mod_cast hS1.ne'
  have hS20 : (S2:ℝ) ≠ 0 := by exact_mod_cast hS2.ne'
  have hbudget : (132*a.U^2*R1*R2*S2*Real.log a.scale)*(1/D)^2 =
      132*a.U^2*Real.log a.scale/
        ((Q:ℝ)^2*(R1:ℝ)*R2*(S1:ℝ)^2*S2) := by
    dsimp [D]
    push_cast
    field_simp [hQ0,hR10,hR20,hS10,hS20]
  have hinner : 0 ≤ ∑ v ∈ E, ‖I v‖^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  change ‖∑ v ∈ E, A v*I v‖^2 ≤ _ * (∑ v ∈ E, ‖I v‖^2)
  calc
    _ ≤ (∑ v ∈ E, ‖A v‖^2) * (∑ v ∈ E, ‖I v‖^2) :=
      ImbalancedChen.Part3.complex_finset_cauchy_norm_sq E A I
    _ ≤ ((E.card:ℝ)*(1/D)^2) * (∑ v ∈ E, ‖I v‖^2) :=
      mul_le_mul_of_nonneg_right hsum hinner
    _ ≤ ((132*a.U^2*R1*R2*S2*Real.log a.scale)*(1/D)^2) *
        (∑ v ∈ E, ‖I v‖^2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) hinner
    _ = _ := by rw [hbudget]

#print axioms f041W3RectangularRows_actual_card_le
#print axioms f041W2Coeff_rectangular_norm_le
#print axioms f041W2RectangularBlock_first_cauchy
end
end ImbalancedChen.Part3.M001

