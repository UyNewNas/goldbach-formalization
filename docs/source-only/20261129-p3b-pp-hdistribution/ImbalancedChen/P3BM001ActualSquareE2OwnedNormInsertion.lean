import ImbalancedChen.P3BM001ActualSquareE2OwnedScale
import ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
import ImbalancedChen.P3BM001ActualSquareE2RectangularDiagonal

/-!
F041, frozen ana:norm-insertion. The actual rectangular W4 expansion
requires the literal beta packet norms. First pay H/S1 directly from
the original occupied Lambda and the actual nonzero W2 slice. The
independent owners are preserved; no same-product scale witness is used.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter
open scoped BigOperators
open private f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors

/-- On the actual nonzero independent-owner slice, the physical H/S1
ratio is uniformly below one. This is the remaining factor in the
literal multiplicity bound required by the returned spectral polynomial. -/
theorem f041W2RoughSlice_cutoff_ratio_lt_one {sigma : ℝ} (hσ : 0 < sigma) :
    ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {kappa c0 : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B sigma kappa c0 a)
        {j d k sep w : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {b1 b2 : ℕ} {t : ZMod (f041FourierPeriod a)} {p1 p2 u1 u2 : ℕ × ℕ}
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0) (_hlarge : x0 ≤ a.scale)
        (_h : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b1 b2 t p1 p2 u1 u2 ≠ 0),
      actualSquareE2Cutoff a j k / ((2^u1.1:ℕ):ℝ) < 1 := by
  obtain ⟨x1,hx1,hsub⟩ := f041W2RoughSlice_cutoff_scaleSubstitution hσ
  obtain ⟨x2,hx2⟩ := ((tendsto_rpow_atTop (show 0 < 8*sigma by positivity)).eventually_gt_atTop
    (8:ℝ)).exists_forall_of_atTop
  refine ⟨max x1 x2,hx1.trans_le (le_max_left _ _),?_⟩
  intro B kappa c0 a ha j d k sep w i y b1 b2 t p1 p2 u1 u2 hd hw hLam hlarge hSlice
  have hx : 0 < a.scale := mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  have hU : 0 < a.U := zero_lt_one.trans_le ha.1
  have hV : 0 < a.V := zero_lt_one.trans_le ha.2.1
  have hS : 0 < (2:ℕ)^u1.1 := by positivity
  have hq : a.Q1/a.U ≤ a.scale^(-sigma) :=
    (div_le_iff₀ hU).mpr (by simpa only [mul_comm] using ha.2.2.2.2.2.2.2.2.1.le)
  obtain ⟨z1,hz1,_,_,_,_⟩ := f041W2RoughSlice_nonzero_factors hSlice
  obtain ⟨hs,hr⟩ := mem_product.mp hz1
  have hcap := f041OccupiedRoughBlock_cap a (2^u1.2) (2^u1.1)
    ⟨z1.2,by simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hr⟩
    ⟨z1.1,by simpa only [dyadicCarrier,pow_succ,Nat.mul_comm] using hs⟩
  obtain ⟨hRcap,hScap⟩ := hcap
  have hD : f041D0 a (2^u1.2) (2^u1.1) ≤ 8*a.scale^(-8*sigma) := by
    have hgeom := ha.2.2.2.2.2.2.2.2.2.1
    have hp : a.scale^(1-8*sigma)/a.scale = a.scale^(-8*sigma) := by
      rw [show 1-8*sigma = -8*sigma+1 by ring,Real.rpow_add hx,Real.rpow_one]
      field_simp
    unfold f041D0
    calc
      _ ≤ a.U^2*(2*a.Q3)^2*(2*a.Q2)/a.scale := by gcongr
      _ = 8*(a.U^2*a.Q2*a.Q3^2/a.scale) := by ring
      _ ≤ 8*(a.scale^(1-8*sigma)/a.scale) := by gcongr
      _ = _ := by rw [hp]
  have hD0 : 0 ≤ f041D0 a (2^u1.2) (2^u1.1) := by
    unfold f041D0
    positivity
  have hH := (hsub ha hd hw hLam ((le_max_left _ _).trans hlarge) hSlice).1
  have hsmall : 8*a.scale^(-8*sigma) < 1 := by
    have hh := hx2 a.scale ((le_max_right _ _).trans hlarge)
    rw [show -8*sigma = -(8*sigma) by ring,Real.rpow_neg hx.le]
    exact (div_lt_one (Real.rpow_pos_of_pos hx _)).mpr hh
  calc
    _ ≤ (a.scale^sigma*f041H0 a (2^u1.2) (2^u1.1))/((2^u1.1:ℕ):ℝ) :=
      div_le_div_of_nonneg_right hH (by positivity)
    _ = a.scale^sigma*(a.Q1/a.U)*f041D0 a (2^u1.2) (2^u1.1) := by
      rw [mul_div_assoc,f041H0_div_S hU hV _ _ hS]
      ring
    _ ≤ a.scale^sigma*a.scale^(-sigma)*(8*a.scale^(-8*sigma)) := by gcongr
    _ = 8*a.scale^(-8*sigma) := by rw [← Real.rpow_add hx]; simp
    _ < _ := hsmall

/-- Frozen norm insertion for the actual beta on the occupied rectangular
W4 blocks. The original Lambda and actual slice discharge all polynomial
scale and H/S1 hypotheses; no unit-height premise is left to the caller. -/
theorem f041ActualBeta_rectangular_normInsertion {epsilon sigma : ℝ}
    (he : 0 < epsilon) (hσ : 0 < sigma) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ {B : ℕ} {kappa c0 : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B sigma kappa c0 a)
        {j k d w sep b1 b2 : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p1 p2 u1 u2 : ℕ × ℕ}
        (p : F041W4Block) (nu : ℕ)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b1 b2 t p1 p2 u1 u2 ≠ 0)
        (_hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u1.2) (2^u2.2) (2^u2.1) i)
        (_hnu : 0 < nu) (_hlarge : x0 ≤ a.scale),
      f041ActualBetaL2 a k (2^u1.1) i y p1 t (actualSquareE2Cutoff a j k) p nu ≤
        K*a.scale^epsilon*(actualSquareE2Cutoff a j k*((2^u1.1:ℕ):ℝ))^2*
          (2:ℝ)^p.2.2/(nu:ℝ) := by
  obtain ⟨K,hK,hraw⟩ := f041ActualBetaL2_subpower he (by norm_num : (0:ℝ) < 32)
  obtain ⟨x0,hx0,hratio⟩ := f041W2RoughSlice_cutoff_ratio_lt_one hσ
  refine ⟨2*K,by positivity,x0,hx0,?_⟩
  intro B kappa c0 a ha j k d w sep b1 b2 i y t p1 p2 u1 u2
    p nu hd hw hLam hSlice hp hnu hlarge
  obtain ⟨hx,hS,hH,hSc,hHc,hFc,_⟩ :=
    f041Rectangular_physicalCaps ha hσ hd hw hLam hSlice hp
  by_cases hH1 : 1 ≤ actualSquareE2Cutoff a j k
  · have hbound := hraw a ha k (2^u1.1) i y p1 t
      (actualSquareE2Cutoff a j k) p nu hS hH1 hnu hx hSc hHc hFc
    have htwo : 1+actualSquareE2Cutoff a j k/((2^u1.1:ℕ):ℝ) ≤ 2 := by
      have hh := hratio ha hd hw hLam hlarge hSlice
      linarith
    calc
      _ ≤ K*a.scale^epsilon*(1+actualSquareE2Cutoff a j k/((2^u1.1:ℕ):ℝ))*
          (actualSquareE2Cutoff a j k*((2^u1.1:ℕ):ℝ))^2*(2:ℝ)^p.2.2/(nu:ℝ) := hbound
      _ ≤ K*a.scale^epsilon*2*
          (actualSquareE2Cutoff a j k*((2^u1.1:ℕ):ℝ))^2*(2:ℝ)^p.2.2/(nu:ℝ) := by gcongr
      _ = _ := by ring
  · rw [f041ActualBetaL2_eq_zero_of_lt_one a k (2^u1.1) i y p1 t
      (actualSquareE2Cutoff a j k) p nu (lt_of_not_ge hH1)]
    positivity

#print axioms f041W2RoughSlice_cutoff_ratio_lt_one
#print axioms f041ActualBeta_rectangular_normInsertion
end
end ImbalancedChen.Part3.M001
