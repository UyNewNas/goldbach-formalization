import ImbalancedChen.P3BM001ActualSquareE2W2Cauchy
import Mathlib.Data.Int.CardIntervalMod

/-! F041, ana:first-Cauchy: count the literal congruent outer pairs
before dropping their congruence. The two signs are separate labels. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open IntervalHarmonicPairBoundSourceOnly (reciprocal_sum_le_one_add_log)
open private f041W2FCarrier from ImbalancedChen.P3BM001ActualSquareE2W2

private def f041CongPairs (N : Finset ℕ) (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  N.sigma (fun n₁ => N.filter (fun n₂ => Nat.ModEq m n₂ n₁))

private theorem f041_congr_fibre_card_le (M m n : ℕ) (hm : 0 < m)
    (N : Finset ℕ) (hN : N ⊆ range (M+1)) :
    ((N.filter (fun v => Nat.ModEq m v n)).card : ℝ) ≤ (M+1:ℕ)/ (m:ℝ) + 1 := by
  have hcard : (N.filter (fun v => Nat.ModEq m v n)).card ≤ (M+1)/m+1 := by
    calc
      _ ≤ ((range (M+1)).filter (fun v => Nat.ModEq m v n)).card :=
        card_le_card (filter_subset_filter _ hN)
      _ ≤ _ := by
        rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (M+1) hm n]
        split_ifs <;> omega
  calc
    _ ≤ (((M+1)/m:ℕ):ℝ)+1 := by exact_mod_cast hcard
    _ ≤ _ := add_le_add Nat.cast_div_le le_rfl

private theorem f041_congr_pairs_card_le (M m : ℕ) (hm : 0 < m)
    (N : Finset ℕ) (hN : N ⊆ range (M+1)) :
    ((f041CongPairs N m).card : ℝ) ≤
      (M+1:ℝ)*((M+1:ℝ)/(m:ℝ)+1) := by
  have hcard : (N.card:ℝ) ≤ M+1 := by
    exact_mod_cast (card_le_card hN).trans_eq (card_range (M+1))
  rw [f041CongPairs, card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ n ∈ N, ((M+1:ℝ)/(m:ℝ)+1) := by
      apply sum_le_sum
      intro n _
      simpa only [Nat.cast_add, Nat.cast_one] using f041_congr_fibre_card_le M m n hm N hN
    _ = (N.card:ℝ)*((M+1:ℝ)/(m:ℝ)+1) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The signed f label is the positive magnitude and an independent sign.
The n-pair fibre keeps the d*|f| congruence. -/
private def f041CongFamily (N : Finset ℕ) (d F : ℕ) :
    Finset (Σ _ : ℕ, (Σ _ : ℕ, ℕ)) :=
  (Icc 1 F).sigma (fun j => f041CongPairs N (d*j))

theorem f041CongFamily_card_le
    (N : Finset ℕ) (M d F : ℕ) (hd : 0 < d)
    (hN : N ⊆ range (M+1)) :
    ((f041CongFamily N d F).card:ℝ) ≤
      (M+1:ℝ)*((M+1:ℝ)*(1+Real.log (F+1))+F) := by
  have hsum : (∑ j ∈ Icc 1 F, 1/(j:ℝ)) ≤ 1+Real.log (F+1) := by
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      reciprocal_sum_le_one_add_log (F+1)
  rw [f041CongFamily, card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ Icc 1 F, (M+1:ℝ)*((M+1:ℝ)/(j:ℝ)+1) := by
      apply sum_le_sum
      intro j hj
      have hj0 : 0 < j := (mem_Icc.mp hj).1
      refine (f041_congr_pairs_card_le M (d*j) (Nat.mul_pos hd hj0) N hN).trans ?_
      have hjd : (j:ℝ) ≤ ((d*j:ℕ):ℝ) := by
        exact_mod_cast (show j ≤ d*j by nlinarith)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_left (show 0 ≤ (M+1:ℝ) by positivity)
          (by exact_mod_cast hj0) hjd) le_rfl) (by positivity)
    _ = (M+1:ℝ)*((M+1:ℝ)*(∑ j ∈ Icc 1 F, 1/(j:ℝ))+F) := by
      rw [mul_sum, mul_add, mul_sum]
      simp only [mul_add, sum_add_distrib, mul_one, sum_const, nsmul_eq_mul,
        Nat.card_Icc, Nat.add_sub_cancel]
      congr 1
      · apply sum_congr rfl
        intro j _
        ring
      · ring
    _ ≤ _ := by gcongr

abbrev F041W3Row := (Σ _ : ℕ, (Σ _ : ℕ, ℕ)) × (ℕ × ℕ × ℕ) × Bool

private def f041RowF (v : F041W3Row) : ℤ :=
  if v.2.2 then (v.1.1:ℤ) else -(v.1.1:ℤ)

/-- Literal enlarged W3 outer carrier on one rough dyadic block.
The sign, congruence and reciprocal coprimality remain present. -/
def f041W3Rows (a : MediumAtom) (d F R S : ℕ) : Finset F041W3Row :=
  ((f041CongFamily (factorCarrier a.U) d F) ×ˢ
    ((Ico R (2*R) ×ˢ (Ico R (2*R) ×ˢ Ico S (2*S))) ×ˢ (univ : Finset Bool))).filter
      (fun v => (v.1.2.2*v.2.1.1).Coprime (v.1.2.1*(v.2.1.2.2*v.2.1.2.1)))

/-- The exact finite count prior to spending the physical log budget. -/
theorem f041W3Rows_card_le
    (a : MediumAtom) (d F R S : ℕ) (hd : 0 < d) :
    ((f041W3Rows a d F R S).card:ℝ) ≤
      2*(⌊2*a.U⌋₊+1:ℝ)*((⌊2*a.U⌋₊+1:ℝ)*(1+Real.log (F+1))+F)*R^2*S := by
  let M := ⌊2*a.U⌋₊
  have hN : factorCarrier a.U ⊆ range (M+1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have hcard := f041CongFamily_card_le (factorCarrier a.U) M d F hd hN
  have hr : (Ico R (2*R)).card = R := by rw [Nat.card_Ico]; omega
  have hs : (Ico S (2*S)).card = S := by rw [Nat.card_Ico]; omega
  unfold f041W3Rows
  calc
    _ ≤ (((f041CongFamily (factorCarrier a.U) d F).card:ℝ)*R*(R*S)*2) := by
      have h := card_filter_le ((f041CongFamily (factorCarrier a.U) d F) ×ˢ
        ((Ico R (2*R) ×ˢ (Ico R (2*R) ×ˢ Ico S (2*S))) ×ˢ (univ : Finset Bool)))
        (fun v : F041W3Row => (v.1.2.2*v.2.1.1).Coprime (v.1.2.1*(v.2.1.2.2*v.2.1.2.1)))
      simp only [card_product, hr, hs, card_univ, Fintype.card_bool] at h
      calc
        _ ≤ ((f041CongFamily (factorCarrier a.U) d F).card:ℝ)*((R:ℝ)*(R*S)*2) := by exact_mod_cast h
        _ = _ := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (R:ℝ)))
        (by positivity : 0 ≤ (R:ℝ)*S)) (by norm_num : 0 ≤ (2:ℝ))).trans_eq ?_
      dsimp [M]
      ring

/-- F041: spend the actual medium scale budget, including the half-Q1 cell.
This retains the full signed f carrier; no short-spacing term is dropped. -/
theorem f041W3Rows_actual_card_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d R S : ℕ) (i : Fin 3) (hd : 0 < d) :
    ((f041W3Rows a d ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊ R S).card:ℝ) ≤
      132 * a.U^2 * R^2 * S * Real.log a.scale := by
  obtain ⟨hU,hV,hQ,_,_,hx,_⟩ := ha
  let F : ℕ := ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊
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
    dsimp [F]
    refine (Nat.floor_le (div_nonneg (by positivity) hdenpos.le)).trans ?_
    apply (div_le_iff₀ hdenpos).2
    nlinarith [mul_nonneg hU0 (show 0 ≤ actualSquareE3CellQScale a i*(d:ℝ)-1/2 by linarith)]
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
  change ((f041W3Rows a d F R S).card:ℝ) ≤ _
  calc
    _ ≤ 2*(⌊2*a.U⌋₊+1:ℝ)*((⌊2*a.U⌋₊+1:ℝ)*(1+Real.log ((F:ℝ)+1))+F)*R^2*S :=
      f041W3Rows_card_le a d F R S hd
    _ ≤ 2*(3*a.U)*((3*a.U)*(6*Real.log a.scale)+4*a.U*Real.log a.scale)*R^2*S := by
      have hl : 0 ≤ Real.log ((F:ℝ)+1) := Real.log_nonneg (by have h : 0 ≤ (F:ℝ) := Nat.cast_nonneg _; linarith)
      gcongr
    _ = _ := by ring

open private f041W2Coeff f041W2HCarrier f041W2InnerTerm f041W2OuterRectangle from
  ImbalancedChen.P3BM001ActualSquareE2W2
open private f041Z f041RoughPairs from ImbalancedChen.P3BM001ActualSquareE2Factors

private def f041W3ActualF (a : MediumAtom) (d : ℕ) (i : Fin 3) : ℕ :=
  ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊

/-- Original outer coefficient, restricted to a fixed rough dyadic block
and a fixed outer class, extended by zero to the W3 carrier. The original
prefix rectangle, both factor labels and second product cut are retained. -/
private def f041W2BlockCoeff (a : MediumAtom) (d k sep S b₁ b₂ : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ p₂ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (C : Finset (ℕ × ℕ)) (v : F041W3Row) : ℂ :=
  if v.1.2.2 ∈ a.alphaCarrier ∧
    Function.update (actualSquareE3CellLo a k i) (.inl 3) v.1.2.1 ∈
      f041W2OuterRectangle a k i y ∧
    v.2.1.1 ∈ actualRoughSupport (f041Z a) a.Q3 ∧
    (v.2.1.2.2,v.2.1.2.1) ∈ f041RoughPairs a ∧
    (v.1.2.1*(v.2.1.2.2*v.2.1.2.1),v.1.2.2) ∈ C then
    f041W2Coeff a d k sep S b₁ b₂ i y p₁ p₂ t v.1.2.1 v.1.2.2
      v.2.1.1 v.2.1.2.1 v.2.1.2.2 (f041RowF v)
  else 0

/-- Actual normalized inner sum on the s1 block. The original frequency
and clean gates are inside the sum before taking its square. -/
def f041W3BlockInner (a : MediumAtom) (k S : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (v : F041W3Row) : ℂ :=
  ∑ s₁ ∈ (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S)),
    ∑ j ∈ f041W2HCarrier a k i y,
      f041W2InnerTerm a p₁ S t H v.1.2.1 v.1.2.2 v.2.1.1
        v.2.1.2.1 v.2.1.2.2 s₁ (f041RowF v) j

def f041W2FixedBlock (a : MediumAtom) (d k sep R S b₁ b₂ : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ p₂ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (C : Finset (ℕ × ℕ)) : ℂ :=
  ∑ v ∈ f041W3Rows a d (f041W3ActualF a d i) R S,
    f041W2BlockCoeff a d k sep S b₁ b₂ i y p₁ p₂ t C v *
      f041W3BlockInner a k S i y p₁ t H v

def f041W3FixedBlock (a : MediumAtom) (d k R S : ℕ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) : ℝ :=
  ∑ v ∈ f041W3Rows a d (f041W3ActualF a d i) R S,
    ‖f041W3BlockInner a k S i y p₁ t H v‖^2

private theorem f041W2BlockCoeff_norm_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep R S Q b₁ b₂ : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ p₂ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a))
    (C : Finset (ℕ × ℕ)) (v : F041W3Row)
    (hv : v ∈ f041W3Rows a d (f041W3ActualF a d i) R S)
    (hS : 0 < S) (hQ : 0 < Q) (hR : 0 < R)
    (hq : Q ≤ actualSquareE3CellLo a k i (.inl 0)) :
    ‖f041W2BlockCoeff a d k sep S b₁ b₂ i y p₁ p₂ t C v‖ ≤
      1 / ((S*Q*R*(S*R):ℕ):ℝ) := by
  have hv' := (mem_product.mp (mem_filter.mp hv).1).2
  have hr := (mem_product.mp hv').1
  have hr₁ := (mem_Ico.mp (mem_product.mp hr).1).1
  have hr₂ := (mem_Ico.mp (mem_product.mp (mem_product.mp hr).2).1).1
  have hs₂ := (mem_Ico.mp (mem_product.mp (mem_product.mp hr).2).2).1
  unfold f041W2BlockCoeff
  split_ifs with h
  · exact f041W2Coeff_norm_le ha d k sep S b₁ b₂ Q R i y p₁ p₂ t
      v.1.2.1 v.1.2.2 v.2.1.1 v.2.1.2.1 v.2.1.2.2 (f041RowF v)
      h.1 hS hQ hR hq hr₁ hr₂ hs₂
  · rw [norm_zero]
    positivity

/-- F041 first Cauchy on the fixed rough block with its actual weights,
after zero extension to the enlarged signed, congruent, coprime carrier.
The remaining global block/class reindexing is separate. -/
theorem f041W2FixedBlock_first_cauchy
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d k sep R S Q b₁ b₂ : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ p₂ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (C : Finset (ℕ × ℕ)) (hd : 0 < d)
    (hS : 0 < S) (hQ : 0 < Q) (hR : 0 < R)
    (hq : Q ≤ actualSquareE3CellLo a k i (.inl 0)) :
    ‖f041W2FixedBlock a d k sep R S b₁ b₂ i y p₁ p₂ t H C‖^2 ≤
      (132*a.U^2*Real.log a.scale/((Q:ℝ)^2*(R:ℝ)^2*(S:ℝ)^3)) *
        f041W3FixedBlock a d k R S i y p₁ t H := by
  let E := f041W3Rows a d (f041W3ActualF a d i) R S
  let A := f041W2BlockCoeff a d k sep S b₁ b₂ i y p₁ p₂ t C
  let I := f041W3BlockInner a k S i y p₁ t H
  let D : ℝ := ((S*Q*R*(S*R):ℕ):ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hsum : (∑ v ∈ E, ‖A v‖^2) ≤ (E.card:ℝ)*(1/D)^2 := by
    calc
      _ ≤ ∑ _v ∈ E, (1/D)^2 := by
        apply sum_le_sum
        intro v hv
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
          (f041W2BlockCoeff_norm_le ha d k sep R S Q b₁ b₂ i y p₁ p₂ t C v hv hS hQ hR hq)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcount : (E.card:ℝ) ≤ 132*a.U^2*R^2*S*Real.log a.scale :=
    f041W3Rows_actual_card_le ha d R S i hd
  have hQ0 : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hR0 : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hS0 : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hbudget : (132*a.U^2*R^2*S*Real.log a.scale)*(1/D)^2 =
      132*a.U^2*Real.log a.scale/((Q:ℝ)^2*(R:ℝ)^2*(S:ℝ)^3) := by
    dsimp [D]
    push_cast
    field_simp [hQ0,hR0,hS0]
  have hinner : 0 ≤ ∑ v ∈ E, ‖I v‖^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  change ‖∑ v ∈ E, A v*I v‖^2 ≤ _ * (∑ v ∈ E, ‖I v‖^2)
  calc
    _ ≤ (∑ v ∈ E, ‖A v‖^2) * (∑ v ∈ E, ‖I v‖^2) :=
      ImbalancedChen.Part3.complex_finset_cauchy_norm_sq E A I
    _ ≤ ((E.card:ℝ)*(1/D)^2) * (∑ v ∈ E, ‖I v‖^2) :=
      mul_le_mul_of_nonneg_right hsum hinner
    _ ≤ ((132*a.U^2*R^2*S*Real.log a.scale)*(1/D)^2) *
        (∑ v ∈ E, ‖I v‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) hinner
    _ = _ := by rw [hbudget]

end
end ImbalancedChen.Part3.M001

