import ImbalancedChen.P3BM001ActualSquareE2W4Fiber
import ImbalancedChen.P3BM001ResidueSubpower

/-! F041, ana:second-Cauchy: pay the literal product-fibre weight at the
actual polynomial scales of occupied rough blocks. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private f041W3ActualF f041CongFamily f041CongPairs from
  ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041W4Key_nonzero from ImbalancedChen.P3BM001ActualSquareE2W4Fiber
open private residueSubpower_fouvryTau_le_const_rpow from
  ImbalancedChen.P3BM001ResidueSubpower
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors

private theorem f041W4Key_bounds
    (a : MediumAtom) (d F R S : ℕ) (hU : 1 ≤ a.U)
    (v : F041W3Row) (hv : v ∈ f041W3Rows a d F R S) :
    ((f041W4Key v).1:ℝ) ≤ 4*a.U*R ∧
      ((f041W4Key v).2.1:ℝ) ≤ 8*a.U*R*S := by
  have hp := mem_product.mp (mem_filter.mp hv).1
  have hn := mem_sigma.mp (mem_sigma.mp hp.1).2
  have hn₁ : (v.1.2.1:ℝ) ≤ 2*a.U :=
    (show (v.1.2.1:ℝ) ≤ (⌊2*a.U⌋₊:ℝ) by exact_mod_cast (mem_Icc.mp hn.1).2).trans
      (Nat.floor_le (by linarith))
  have hn₂ : (v.1.2.2:ℝ) ≤ 2*a.U :=
    (show (v.1.2.2:ℝ) ≤ (⌊2*a.U⌋₊:ℝ) by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hn.2).1).2).trans
      (Nat.floor_le (by linarith))
  have hr := mem_product.mp (mem_product.mp hp.2).1
  have hr₁ : (v.2.1.1:ℝ) ≤ 2*R := by exact_mod_cast (mem_Ico.mp hr.1).2.le
  have hr₂ : (v.2.1.2.1:ℝ) ≤ 2*R := by
    exact_mod_cast (mem_Ico.mp (mem_product.mp hr.2).1).2.le
  have hs₂ : (v.2.1.2.2:ℝ) ≤ 2*S := by
    exact_mod_cast (mem_Ico.mp (mem_product.mp hr.2).2).2.le
  change ((v.1.2.2*v.2.1.1:ℕ):ℝ) ≤ _ ∧
    ((v.1.2.1*(v.2.1.2.2*v.2.1.2.1):ℕ):ℝ) ≤ _
  push_cast
  constructor
  · calc
      _ ≤ (2*a.U)*(2*R) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (2*a.U)*((2*S)*(2*R)) := by gcongr
      _ = _ := by ring

/-- Actual occupied rough blocks have lower endpoints at most the original
physical caps, not arbitrary polynomial-scale hypotheses. -/
theorem f041OccupiedRoughBlock_cap (a : MediumAtom) (R S : ℕ)
    (hR : (actualRoughSupport (f041Z a) a.Q3 ∩ Ico R (2*R)).Nonempty)
    (hS : (actualRoughSupport (f041Z a) a.Q2 ∩ Ico S (2*S)).Nonempty) :
    (R:ℝ) ≤ 2*a.Q3 ∧ (S:ℝ) ≤ 2*a.Q2 := by
  obtain ⟨r,hr⟩ := hR
  obtain ⟨s,hs⟩ := hS
  have hr' := mem_inter.mp hr
  have hs' := mem_inter.mp hs
  have hr0 : 0 ≤ 2*a.Q3 := by
    have h : 1 ≤ ⌊2*a.Q3⌋₊ := (mem_Icc.mp (mem_filter.mp hr'.1).1).1.trans
      (mem_Icc.mp (mem_filter.mp hr'.1).1).2
    exact (by norm_num : (0:ℝ) ≤ 1).trans (Nat.floor_pos.mp (by omega : 0 < ⌊2*a.Q3⌋₊))
  have hs0 : 0 ≤ 2*a.Q2 := by
    have h : 1 ≤ ⌊2*a.Q2⌋₊ := (mem_Icc.mp (mem_filter.mp hs'.1).1).1.trans
      (mem_Icc.mp (mem_filter.mp hs'.1).1).2
    exact (by norm_num : (0:ℝ) ≤ 1).trans (Nat.floor_pos.mp (by omega : 0 < ⌊2*a.Q2⌋₊))
  constructor
  · calc
      (R:ℝ) ≤ r := by exact_mod_cast (mem_Ico.mp hr'.2).1
      _ ≤ (⌊2*a.Q3⌋₊:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hr'.1).1).2
      _ ≤ _ := Nat.floor_le hr0
  · calc
      (S:ℝ) ≤ s := by exact_mod_cast (mem_Ico.mp hs'.2).1
      _ ≤ (⌊2*a.Q2⌋₊:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hs'.1).1).2
      _ ≤ _ := Nat.floor_le hs0

private theorem f041W4Image_scale_cap
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (hσ : 0 < sigma)
    (d R S : ℕ) (i : Fin 3)
    (hRcap : (R:ℝ) ≤ 2*a.Q3) (hScap : (S:ℝ) ≤ 2*a.Q2)
    (w : F041W4Key) (hw : w ∈ f041W4Image a d R S i) :
    (w.1:ℝ) ≤ 32*a.scale^3 ∧ (w.2.1:ℝ) ≤ 32*a.scale^3 := by
  obtain ⟨hU,hV,_,hQ2,hQ3,_,_,_,_,hg,_⟩ := ha
  have hx : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    nlinarith [mul_nonneg (show 0 ≤ a.U-1 by linarith) (show 0 ≤ a.V-1 by linarith)]
  have hUx : a.U ≤ a.scale := by
    unfold MediumAtom.scale
    nlinarith [mul_nonneg (show 0 ≤ a.U by linarith) (show 0 ≤ a.V-1 by linarith)]
  have hprod : a.U^2*a.Q2*a.Q3^2 ≤ a.scale := by
    refine hg.le.trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show 1-8*sigma ≤ 1 by linarith)
  have hq2 : a.Q2 ≤ a.scale := by
    calc
      a.Q2 = (1:ℝ)^2*a.Q2*1^2 := by ring
      _ ≤ a.U^2*a.Q2*a.Q3^2 := by gcongr
      _ ≤ _ := hprod
  have hq3 : a.Q3 ≤ a.scale := by
    calc
      a.Q3 ≤ a.Q3^2 := by nlinarith [mul_nonneg (show 0 ≤ a.Q3 by linarith) (show 0 ≤ a.Q3-1 by linarith)]
      _ = (1:ℝ)^2*1*a.Q3^2 := by ring
      _ ≤ a.U^2*a.Q2*a.Q3^2 := by gcongr
      _ ≤ _ := hprod
  have hRx : (R:ℝ) ≤ 2*a.scale := hRcap.trans (by linarith)
  have hSx : (S:ℝ) ≤ 2*a.scale := hScap.trans (by linarith)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨hb,hc⟩ := f041W4Key_bounds a d (f041W3ActualF a d i) R S hU v hv
  constructor
  · calc
      _ ≤ 4*a.U*R := hb
      _ ≤ 4*a.scale*(2*a.scale) := by gcongr
      _ ≤ 32*a.scale^3 := by nlinarith [mul_nonneg (sq_nonneg a.scale) (show 0 ≤ a.scale-1 by linarith)]
  · calc
      _ ≤ 8*a.U*R*S := hc
      _ ≤ 8*a.scale*(2*a.scale)*(2*a.scale) := by gcongr
      _ = _ := by ring

/-- Uniform x^epsilon payment of the actual W3 fibre multiplicities before
the final dyadic/majorant W4 enlargement. The constant is independent of
the atom, cell, physical block and inner-frequency parameters. -/
theorem f041W3FixedBlock_le_subpower_W4Image {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
      (d k R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
      (_hR : 0 < R) (_hS : 0 < S)
      (_hRcap : (R:ℝ) ≤ 2*a.Q3) (_hScap : (S:ℝ) ≤ 2*a.Q2),
      f041W3FixedBlock a d k R S i y p₁ t H ≤
        K*a.scale^epsilon * ∑ w ∈ f041W4Image a d R S i,
          ‖f041W4Inner a k S i y p₁ t H w‖^2 := by
  let eta := epsilon/6
  have heta : 0 < eta := by dsimp [eta]; linarith
  obtain ⟨K2,hK2,hτ2⟩ := residueSubpower_fouvryTau_le_const_rpow (k:=2) (by omega) heta
  obtain ⟨K3,hK3,hτ3⟩ := residueSubpower_fouvryTau_le_const_rpow (k:=3) (by omega) heta
  refine ⟨K2*K3*(32:ℝ)^(eta+eta),by positivity,?_⟩
  intro B sigma kappa c0 a ha hσ d k R S i y p₁ t H hR hS hRcap hScap
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  have hpow : (32*a.scale^3)^eta * (32*a.scale^3)^eta =
      (32:ℝ)^(eta+eta)*a.scale^epsilon := by
    rw [← Real.rpow_add (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
    rw [← Real.rpow_natCast a.scale 3, ← Real.rpow_mul hx.le]
    congr 1
    dsimp [eta]
    ring
  calc
    _ ≤ ∑ w ∈ f041W4Image a d R S i,
        (w.1.divisors.card:ℝ)*(fouvryTau 3 w.2.1:ℝ)*
          ‖f041W4Inner a k S i y p₁ t H w‖^2 :=
      f041W3FixedBlock_le_weighted_W4Image a d k R S i y p₁ t H ha.1 hR hS
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro w hw
      obtain ⟨v,hv,heq⟩ := mem_image.mp hw
      have hpos := f041W4Key_nonzero a d (f041W3ActualF a d i) R S ha.1 hR hS v hv
      rw [heq] at hpos
      obtain ⟨hb,hc⟩ := f041W4Image_scale_cap ha hσ d R S i hRcap hScap w hw
      have hb' := hτ2 w.1 (Nat.pos_of_ne_zero hpos.1)
      rw [fouvryTau_two] at hb'
      have hc' := hτ3 w.2.1 (Nat.pos_of_ne_zero hpos.2)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ (K2*(w.1:ℝ)^eta)*(K3*(w.2.1:ℝ)^eta) := by gcongr
        _ ≤ (K2*(32*a.scale^3)^eta)*(K3*(32*a.scale^3)^eta) := by
          gcongr
        _ = K2*K3*((32*a.scale^3)^eta*(32*a.scale^3)^eta) := by ring
        _ = _ := by rw [hpow]; ring

end
end ImbalancedChen.Part3.M001
