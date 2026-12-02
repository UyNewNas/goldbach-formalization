
import ImbalancedChen.P3BM001ActualSquareE2W4Multiplicity

/-! F041, ana:multiplicity-bound: spend the finite divisor and harmonic
cost on the polynomial scale premise of the original lemma. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open ImbalancedChen.Part3.LichtmanSignedDifferenceMultiplicity
  (divisorMaximum supportCap)

/-- The original polynomial-scale cost, uniform in all tuple lengths.
The fixed exponent L is chosen before x,S,H,F. -/
theorem f041MultiplicityCost_subpower {epsilon L : ℝ} (he : 0 < epsilon) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ x S H F : ℝ,
      1 ≤ x → 1 ≤ S → 1 ≤ H → 1 ≤ F →
      S ≤ x^L → H ≤ x^L → F ≤ x^L →
      (divisorMaximum S H F:ℝ)^5*(harmonic (Nat.floor (2*S)):ℝ) ≤ C*x^epsilon := by
  let delta := epsilon/(4*L)
  have hd : 0 < delta := by dsimp [delta]; positivity
  obtain ⟨K,hK,hKbound⟩ := divisor_pow_subpower 5 hd
  refine ⟨K*(9:ℝ)^delta*(1+(2:ℝ)^delta/delta),by positivity,?_⟩
  intro x S H F hx hS hH hF hs hh hf
  let T := x^L
  have hx0 : 0 ≤ x := by linarith
  have hT : 1 ≤ T := Real.one_le_rpow hx hL.le
  have hT0 : 0 ≤ T := by linarith
  have hmax : max (4*S^2) (8*F*H*S) ≤ 8*T^3 := by
    apply max_le
    · calc
        _ ≤ 4*T^2 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg T) (show 0 ≤ T-1 by linarith)]
    · calc
        _ ≤ 8*T*T*T := by gcongr
        _ = _ := by ring
  have hcap : (supportCap S H F:ℝ) ≤ 9*T^3 := by
    unfold supportCap
    have hp := Nat.ceil_lt_add_one (show 0 ≤ max (4*S^2) (8*F*H*S) by positivity)
    have hT3 : 1 ≤ T^3 := one_le_pow₀ hT
    linarith
  have hcap1 : 1 ≤ supportCap S H F := by
    have h : (1:ℝ) ≤ (supportCap S H F:ℝ) := by
      calc
        _ ≤ 4*S^2 := by nlinarith [sq_nonneg (S-1)]
        _ ≤ max (4*S^2) (8*F*H*S) := le_max_left _ _
        _ ≤ _ := Nat.le_ceil _
    exact_mod_cast h
  obtain ⟨n,hn,hdmax⟩ := exists_mem_eq_sup (Icc 1 (supportCap S H F))
    ⟨1,mem_Icc.mpr ⟨le_rfl,hcap1⟩⟩ (fun n : ℕ => n.divisors.card)
  have hnp : 0 < n := (mem_Icc.mp hn).1
  have hncap : (n:ℝ) ≤ 9*T^3 :=
    (show (n:ℝ) ≤ (supportCap S H F:ℝ) by exact_mod_cast (mem_Icc.mp hn).2).trans hcap
  have hD : (divisorMaximum S H F:ℝ)^5 ≤
      K*(9:ℝ)^delta*x^(L*(3*delta)) := by
    unfold divisorMaximum
    rw [hdmax]
    calc
      _ ≤ K*(n:ℝ)^delta := hKbound n hnp
      _ ≤ K*(9*T^3)^delta := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast T 3, ← Real.rpow_mul hT0]
        dsimp only [T]
        rw [← Real.rpow_mul hx0]
        ring
  have hJ : (harmonic (Nat.floor (2*S)):ℝ) ≤
      (1+(2:ℝ)^delta/delta)*x^(L*delta) := by
    have hp : 1 ≤ x^(L*delta) := Real.one_le_rpow hx (by positivity)
    calc
      _ ≤ 1+Real.log (2*S) := harmonic_floor_le_one_add_log _ (by linarith)
      _ ≤ 1+(2*S)^delta/delta := add_le_add le_rfl (Real.log_le_rpow_div (show 0 ≤ 2*S by positivity) hd)
      _ ≤ 1+(2*T)^delta/delta := by gcongr
      _ = 1+(2:ℝ)^delta/delta*x^(L*delta) := by
        rw [Real.mul_rpow (by norm_num) hT0]
        dsimp only [T]
        rw [← Real.rpow_mul hx0]
        ring
      _ ≤ _ := by nlinarith
  have hJ0 : 0 ≤ (harmonic (Nat.floor (2*S)):ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact sum_nonneg (fun _ _ => by positivity)
  calc
    _ ≤ (K*(9:ℝ)^delta*x^(L*(3*delta)))*
        ((1+(2:ℝ)^delta/delta)*x^(L*delta)) :=
      mul_le_mul hD hJ hJ0 (by positivity)
    _ = K*(9:ℝ)^delta*(1+(2:ℝ)^delta/delta)*
        (x^(L*(3*delta))*x^(L*delta)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by linarith : 0 < x)]
      have heq : L*(3*delta)+L*delta = epsilon := by
        dsimp [delta]
        field_simp [hL.ne']
        ring
      rw [heq]

/-- The original multiplicity-bound applied to the literal beta of W4.
Polynomial-scale caps are precisely the source lemma's premise; the
remaining physical H and occupied-block scale assembly is separate. -/
theorem f041ActualBetaL2_subpower {epsilon L : ℝ} (he : 0 < epsilon) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a)
      (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
      (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block)
      (nu : ℕ) (_hS : 0 < S) (_hH : 1 ≤ H) (_hnu : 0 < nu)
      (_hx : 1 ≤ a.scale) (_hSx : (S:ℝ) ≤ a.scale^L)
      (_hHx : H ≤ a.scale^L) (_hFx : (2:ℝ)^p.2.2 ≤ a.scale^L),
      f041ActualBetaL2 a k S i y p₁ t H p nu ≤
        K*a.scale^epsilon*(1+H/S)*(H*S)^2*((2:ℝ)^p.2.2)/(nu:ℝ) := by
  obtain ⟨C,hC,hcost⟩ := f041MultiplicityCost_subpower he hL
  refine ⟨2304*C,by positivity,?_⟩
  intro B sigma kappa c0 a ha k S i y p₁ t H p nu hS hH hnu hx hSx hHx hFx
  have h := (f041ActualBetaL2_bound ha k S i y p₁ t H p nu hS hH hnu).1
  have hc := hcost a.scale S H ((2:ℝ)^p.2.2) hx (by exact_mod_cast hS) hH
    (one_le_pow₀ (by norm_num)) hSx hHx hFx
  calc
    _ ≤ _ := h
    _ = 2304*((divisorMaximum S H ((2:ℝ)^p.2.2):ℝ)^5*
        (harmonic (Nat.floor (2*(S:ℝ))):ℝ))*
        ((1+H/S)*(H*S)^2*((2:ℝ)^p.2.2)/(nu:ℝ)) := by ring
    _ ≤ 2304*(C*a.scale^epsilon)*
        ((1+H/S)*(H*S)^2*((2:ℝ)^p.2.2)/(nu:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001

