import ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
import ImbalancedChen.P3BM001ActualSquareE2ScaleSubstitution
import ImbalancedChen.Part3NonresonantManuscriptCostAlgebra

/-!
F041, frozen 1106 ana:norm-insertion and the diagonal normalization
after ana:ratio-table. Consume the literal beta and W4 diagonal at the
actual cutoff; all polynomial caps and the short-height case are proved
upstream. The occupied product witness remains explicit, so this does
not assert the still open global endpoint/polarization assembly.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041W4Key_bounds from ImbalancedChen.P3BM001ActualSquareE2W4Subpower
open private f041W4Image_geometry from ImbalancedChen.P3BM001ActualSquareE2W4Smooth
open private f041W3ActualF from ImbalancedChen.P3BM001ActualSquareE2W3Count
open private f041ScaleBlock_bounds from ImbalancedChen.P3BM001ActualSquareE2ScaleSubstitution
open ImbalancedChen.Part3NonresonantManuscriptCostAlgebra
  (prefactorSq diagonalCost D0 completed_diagonal_normalization)

/-- Actual dyadic B,C endpoints inherit their physical row bounds. -/
private theorem f041OccupiedW4_BC_cap
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (d R S : ℕ) (i : Fin 3) (hR : 0 < R) (hS : 0 < S)
    (p : F041W4Block) (hp : p ∈ f041W4OccupiedBlocks a d R S i) :
    (2:ℝ)^p.1 ≤ 4*a.U*R ∧ (2:ℝ)^p.2.1 ≤ 8*a.U*R*S := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨hb,hc,_,_⟩ := f041W4Image_geometry a d R S i ha.1 hR hS w hw
  obtain ⟨v,hv,hvw⟩ := mem_image.mp hw
  have hbound := f041W4Key_bounds a d (f041W3ActualF a d i) R S ha.1 v hv
  rw [hvw] at hbound
  exact ⟨(dyadicCarrier_real_bounds ((mem_dyadicCarrier_iff_log2 hb).mpr rfl)).1.trans hbound.1,
    (dyadicCarrier_real_bounds ((mem_dyadicCarrier_iff_log2 hc).mpr rfl)).1.trans hbound.2⟩

/-- Frozen norm insertion for the literal nonzero-difference beta.
The constant and threshold precede every moving atom and all labels.
The nu=1 instance is the total nonzero coefficient norm. -/
theorem f041ActualBeta_normInsertion {epsilon sigma : ℝ}
    (he : 0 < epsilon) (hσ : 0 < sigma) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {kappa c0 : ℝ} (a : MediumAtom)
        (_ha : MediumAdmissible B sigma kappa c0 a)
        (j k d R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
        (t : ZMod (f041FourierPeriod a)) (p : F041W4Block) (nu : ℕ)
        (_hblock : f041ScaleBlock a j k d R S)
        (_hp : p ∈ f041W4OccupiedBlocks a d R S i)
        (_hnu : 0 < nu) (_hlarge : x0 ≤ a.scale),
      f041ActualBetaL2 a k S i y p₁ t (actualSquareE2Cutoff a j k) p nu ≤
        K*a.scale^epsilon*(actualSquareE2Cutoff a j k*S)^2*(2:ℝ)^p.2.2/(nu:ℝ) := by
  obtain ⟨K,hK,hbeta⟩ := f041ActualBetaL2_physical_subpower he
  obtain ⟨x0,hx0,hratio⟩ := f041ActualCutoff_ratio_lt_one hσ
  refine ⟨2*K,by positivity,x0,hx0,?_⟩
  intro B kappa c0 a ha j k d R S i y p₁ t p nu hblock hp hnu hlarge
  have ⟨hj,hk⟩ := f041ScaleBlock_indexBounds a j k d R S hblock
  have hblock_copy := hblock
  obtain ⟨hd,_,s,hs,r,hr,_⟩ := hblock_copy
  have hh := hbeta a ha hσ j k d R S i y p₁ t p nu hj hk
    (dyadicCarrier_pos hd) ⟨r,hr⟩ ⟨s,hs⟩ hp hnu
  have hratio' : 1+actualSquareE2Cutoff a j k/(S:ℝ) ≤ 2 := by
    have h := hratio a ha j k d R S hblock hlarge
    linarith
  have hx : 0 < a.scale := mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  calc
    _ ≤ K*a.scale^epsilon*(1+actualSquareE2Cutoff a j k/S)*
        (actualSquareE2Cutoff a j k*S)^2*(2:ℝ)^p.2.2/(nu:ℝ) := hh
    _ ≤ K*a.scale^epsilon*2*(actualSquareE2Cutoff a j k*S)^2*(2:ℝ)^p.2.2/(nu:ℝ) := by
      gcongr
    _ = _ := by ring

/-- The actual diagonal reaches exactly the manuscript's squared D0
normalization. The endpoint constants 4,4,8 are retained in the uniform
constant, and the two epsilon budgets are spent only once. -/
theorem f041ActualW4Diagonal_normalized {epsilon M : ℝ}
    (he : 0 < epsilon) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
        (_ha : MediumAdmissible B sigma kappa c0 a) (_hσ : 0 < sigma)
        (j k d R S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
        (t : ZMod (f041FourierPeriod a)) (psi : ℝ → ℝ) (p : F041W4Block)
        (_hblock : f041ScaleBlock a j k d R S)
        (_hp : p ∈ f041W4OccupiedBlocks a d R S i)
        (_hpsi : ∀ u : ℝ, |psi u| ≤ M) (_hlarge : x0 ≤ a.scale),
      prefactorSq a.U a.Q1 R S *
        ‖f041ActualW4Diagonal a k S i y p₁ t (actualSquareE2Cutoff a j k) psi p‖ ≤
        K*a.scale^epsilon*(a.U^2/a.Q1)^2*f041D0 a R S := by
  have hehalf : 0 < epsilon/2 := by positivity
  obtain ⟨K,hK,hdiag⟩ := f041ActualW4Diagonal_physical_subpower hehalf hM
  obtain ⟨x0,hx0,hcut⟩ := f041ActualCutoff_scaleSubstitution hehalf
  refine ⟨128*K,by positivity,x0,hx0,?_⟩
  intro B sigma kappa c0 a ha hσ j k d R S i y p₁ t psi p hblock hp hpsi hlarge
  have ⟨hj,hk⟩ := f041ScaleBlock_indexBounds a j k d R S hblock
  have ⟨hR,hS,_,_,_,_⟩ := f041ScaleBlock_bounds a j k d R S hblock
  have hblock_copy := hblock
  obtain ⟨hd,_,s,hs,r,hr,_⟩ := hblock_copy
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hQ : 0 < a.Q1 := zero_lt_one.trans_le ha.2.2.1
  have hx : 0 < a.scale := mul_pos hU hV
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hb := hdiag a ha hσ j k d R S i y p₁ t psi p hj hk
    (dyadicCarrier_pos hd) ⟨r,hr⟩ ⟨s,hs⟩ hp hpsi
  have hH := (hcut a ha j k d R S hblock hlarge).1
  have hH0 : 0 ≤ f041H0 a R S := by unfold f041H0; positivity
  have hHpos : 0 < actualSquareE2Cutoff a j k :=
    (f041ActualSquareE2Cutoff_polyCap ha hσ hj hk).1
  obtain ⟨hBc,hCc⟩ := f041OccupiedW4_BC_cap ha d R S i hR hS p hp
  have hFc := f041OccupiedW4_frequency_cap ha d R S i (dyadicCarrier_pos hd) p hp
  have hexp : a.scale^(epsilon/2)*a.scale^(epsilon/2) = a.scale^epsilon := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hraw :
      ‖f041ActualW4Diagonal a k S i y p₁ t (actualSquareE2Cutoff a j k) psi p‖ ≤
        (128*K)*a.scale^epsilon*diagonalCost a.U a.V a.Q1 R S := by
    calc
      _ ≤ K*a.scale^(epsilon/2)*actualSquareE2Cutoff a j k*(S:ℝ)*
          (2:ℝ)^p.1*(2:ℝ)^p.2.2*(2:ℝ)^p.2.1 := hb
      _ ≤ K*a.scale^(epsilon/2)*(a.scale^(epsilon/2)*f041H0 a R S)*(S:ℝ)*
          (4*a.U*R)*(4*a.U/a.Q1)*(8*a.U*R*S) := by gcongr
      _ = (128*K)*(a.scale^(epsilon/2)*a.scale^(epsilon/2))*
          diagonalCost a.U a.V a.Q1 R S := by unfold f041H0 diagonalCost; ring
      _ = _ := by rw [hexp]
  have hpre : 0 ≤ prefactorSq a.U a.Q1 R S := by unfold prefactorSq; positivity
  calc
    _ ≤ prefactorSq a.U a.Q1 R S *
        ((128*K)*a.scale^epsilon*diagonalCost a.U a.V a.Q1 R S) :=
      mul_le_mul_of_nonneg_left hraw hpre
    _ = (128*K)*a.scale^epsilon*
        (prefactorSq a.U a.Q1 R S*diagonalCost a.U a.V a.Q1 R S) := by ring
    _ = _ := by
      rw [completed_diagonal_normalization hU hV hQ hR' hS']
      simp only [D0,f041D0,MediumAtom.scale,mul_assoc]

#print axioms f041ActualBeta_normInsertion
#print axioms f041ActualW4Diagonal_normalized
end
end ImbalancedChen.Part3.M001

