import ImbalancedChen.P3BM001ActualSmoothTail
import ImbalancedChen.P3BM001ActualSmoothTailPrimitiveMoment
import ImbalancedChen.P3BM001ActualMeanBudget
import ImbalancedChen.P3BM001ExactProductPayment
import Batteries.Tactic.OpenPrivate

/-!
The original physical smooth-tail discrepancy is paid by its primitive
progression divisor moment and then by the reciprocal-divisor Rankin sum.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private mean_one_div_totient_le from ImbalancedChen.P3BM001ActualMeanBudget

private abbrev smoothTailTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => smoothTailTau

/-- The original absolute smooth-tail error reduces to its actual
reciprocal-divisor modulus sum once the primitive progression is paid.
This retains the exact z and y cutoffs, with a divisor exponent three. -/
theorem exists_actualSmoothTail_norm_le_rankin_sum
    (B : ℕ) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ, ∀ᶠ x : ℝ in atTop,
      ∀ (kappa c0 : ℝ) (a : MediumAtom), a.scale = x → MediumAdmissible B sigma kappa c0 a →
        let z := x^(1 / (Real.log (Real.log x))^3)
        let y := x^(1 / Real.log (Real.log x))
        ‖smoothTailSignedError a z y‖ ≤
          C*x*(Real.log x)^E *
          ∑ ell ∈ (Ioc 0 (Nat.floor x)).filter (fun ell : ℕ => y < (smoothPart z ell : ℝ)),
            τ ell^3/(ell:ℝ) := by
  let delta := min sigma (1/2:ℝ)
  have hdelta : 0 < delta := lt_min hsigma (by norm_num)
  have hdelta1 : delta ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨CP,hCP,EP,hPrimitive⟩ := exists_smoothTailPrimitiveDivisorMoment (B+1) hdelta hdelta1
  let EM : ℕ := 2^(B+1)-1
  let CM : ℝ := 4*(2+Real.log 4)^EM
  let E := max EP EM
  have hlog4 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have hCM : 0 < CM := by dsimp only [CM]; positivity
  have hgrow : ∀ᶠ x : ℝ in atTop, 8 ≤ x^(8*sigma) :=
    (tendsto_rpow_atTop (by positivity : 0 < 8*sigma)).eventually_ge_atTop 8
  refine ⟨CP+CM, add_pos hCP hCM, E, ?_⟩
  filter_upwards [hPrimitive,hgrow,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)] with x hAP h8 hx hl
  intro kappa c0 a hax hAdm
  let z := x^(1 / (Real.log (Real.log x))^3)
  let y := x^(1 / Real.log (Real.log x))
  let l := Real.log x
  let Q := smoothTailModulusCarrier a z y
  let P := (Ioc 0 (Nat.floor x)).filter (fun ell : ℕ => y < (smoothPart z ell : ℝ))
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have h4x : 1 ≤ 4*x := by linarith
  have hQ₁ := hAdm.2.2.1
  have hQ₂ := hAdm.2.2.2.1
  have hQ₃ := hAdm.2.2.2.2.1
  have hmean0 : (∑ v ∈ smoothTailProductWindow a, τ v^(B+1)) ≤
      (4*x)*(1+Real.log (4*x))^EM := by
    simpa only [smoothTailProductWindow,hax,EM,fouvryTau_two] using
      sum_fouvryTau_pow_le_real (k := 2) (by decide : 1 ≤ (2:ℕ)) (B+1) h4x
  have hlog4x : 0 ≤ Real.log (4*x) := Real.log_nonneg h4x
  have hlogInflate : 1+Real.log (4*x) ≤ (2+Real.log 4)*l := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    calc
      _ = (1+Real.log 4)+l := by dsimp only [l]; ring
      _ ≤ (1+Real.log 4)*l+l :=
        add_le_add (le_mul_of_one_le_right (by positivity) hl) le_rfl
      _ = _ := by ring
  have hmean : (∑ v ∈ smoothTailProductWindow a, τ v^(B+1)) ≤ CM*x*l^E := by
    calc
      _ ≤ (4*x)*(1+Real.log (4*x))^EM := hmean0
      _ ≤ (4*x)*((2+Real.log 4)*l)^EM :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogInflate EM) (by positivity)
      _ = CM*x*l^EM := by rw [mul_pow]; dsimp only [CM]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_right EP EM)) (by positivity)
  have hcap (ell : ℕ) (h : ell ∈ Q) : (ell : ℝ) ≤ x^(1-delta) := by
    have hg := mediumAdmissible_factorProduct_le_scale_pow a hAdm
    have hg' : a.Q1*a.Q2*a.Q3 ≤ x^(1-9*sigma) := by simpa only [hax] using hg
    have hp : ell ≤ Nat.floor (8*a.Q1*a.Q2*a.Q3) := (mem_Ioc.mp (mem_filter.mp h).1).2
    calc
      _ ≤ (Nat.floor (8*a.Q1*a.Q2*a.Q3) : ℝ) := by exact_mod_cast hp
      _ ≤ 8*a.Q1*a.Q2*a.Q3 := Nat.floor_le (by positivity)
      _ = 8*(a.Q1*a.Q2*a.Q3) := by ring
      _ ≤ 8*x^(1-9*sigma) := mul_le_mul_of_nonneg_left hg' (by norm_num)
      _ ≤ x^(8*sigma)*x^(1-9*sigma) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = x^(1-sigma) := by
        rw [← Real.rpow_add hx0,show 8*sigma+(1-9*sigma)=1-sigma by ring]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [min_le_left sigma (1/2:ℝ)])
  have hsub : Q ⊆ P := by
    intro ell hℓ
    have hpos := (mem_Ioc.mp (mem_filter.mp hℓ).1).1
    have hxcap : x^(1-delta) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1-delta ≤ (1:ℝ))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos, Nat.le_floor ((hcap ell hℓ).trans hxcap)⟩,
      (mem_filter.mp hℓ).2.1⟩
  have hterm (ell : ℕ) (hellQ : ell ∈ Q) :
      τ ell^2 * ‖a.discrepancy ell‖ ≤
        (CP+CM)*x*l^E*(τ ell^3/(ell:ℝ)) := by
    have hell : 0 < ell := (mem_Ioc.mp (mem_filter.mp hellQ).1).1
    have hres := (mem_filter.mp hellQ).2.2
    have htau : 1 ≤ τ ell := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hell.ne'⟩)
    have hphi : 1/(ell.totient:ℝ) ≤ τ ell/(ell:ℝ) := mean_one_div_totient_le hell
    have hProg :
        (∑ v ∈ (smoothTailProductWindow a).filter
          (fun v : ℕ => Int.ModEq (ell:ℤ) (v:ℤ) a.residue), τ v^(B+1)) ≤
          CP*(x/(ell:ℝ))*l^E := by
      calc
        _ ≤ CP*(x/(ell:ℝ))*l^EP := by
          simpa only [smoothTailProductWindow,hax,l] using hAP ell a.residue hell (hcap ell hellQ) hres
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hl (le_max_left EP EM)) (by positivity)
    calc
      _ ≤ τ ell^2 *
          ((∑ v ∈ (smoothTailProductWindow a).filter
            (fun v : ℕ => Int.ModEq (ell:ℤ) (v:ℤ) a.residue), τ v^(B+1)) +
            (1/(ell.totient:ℝ)) * ∑ v ∈ smoothTailProductWindow a, τ v^(B+1)) :=
        mul_le_mul_of_nonneg_left
          (actualDiscrepancy_norm_le_smoothTailProductMoments a ell hAdm) (sq_nonneg _)
      _ ≤ τ ell^2 * (CP*(x/(ell:ℝ))*l^E + (τ ell/(ell:ℝ))*(CM*x*l^E)) :=
        mul_le_mul_of_nonneg_left (add_le_add hProg
          (mul_le_mul hphi hmean (sum_nonneg fun _ _ => by positivity) (by positivity))) (sq_nonneg _)
      _ ≤ τ ell^2 * ((CP*(x/(ell:ℝ))*l^E)*τ ell + (τ ell/(ell:ℝ))*(CM*x*l^E)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (by positivity) htau) le_rfl)
          (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ ell ∈ Q, τ ell^2 * ‖a.discrepancy ell‖ :=
      smoothTailSignedError_norm_le_modulus_sum a z y hAdm
    _ ≤ ∑ ell ∈ Q, (CP+CM)*x*l^E*(τ ell^3/(ell:ℝ)) := sum_le_sum hterm
    _ = (CP+CM)*x*l^E*∑ ell ∈ Q, τ ell^3/(ell:ℝ) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)

end
end ImbalancedChen.Part3.M001
