import ImbalancedChen.P3BActualHighNearMode
import ImbalancedChen.P3BShiftedAbsoluteMoment

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open P3BShiftedAbsoluteMoment
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators

/-- Literal high-amplitude beta part; all other original atom fields unchanged. -/
def highBetaAtom (d : MediumAtom) (T : ℝ) : MediumAtom :=
  { d with beta := fun m => if T < ‖d.beta m‖ then d.beta m else 0 }

def farProductSet (d : MediumAtom) (N W : ℕ) : Finset ℕ :=
  ((d.alphaCarrier ×ˢ d.betaCarrier).image (fun p => p.1*p.2)).filter
    (fun x => W < Nat.dist x N)

def highFarBetaProduct (R N q W : ℕ) (d : MediumAtom) (T : ℝ) : ℂ :=
  ∑ x ∈ farProductSet d N W,
    actualProductCoefficient (highBetaAtom d T) x * highProductKernel R N q x

private theorem highBetaCoefficient_norm_le (d : MediumAtom) (x : ℕ) (T : ℝ)
    (hx : 0 < x) (hT : 0 < T)
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^11) :
    ‖actualProductCoefficient (highBetaAtom d T) x‖ ≤
      (x.divisors.card : ℝ)^23 / T := by
  let a := highBetaAtom d T
  have ha' : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1 := ha
  have hb' : ∀ m ∈ a.betaCarrier, ‖a.beta m‖ ≤ (m.divisors.card : ℝ)^11 := by
    intro m hm
    change ‖if T < ‖d.beta m‖ then d.beta m else 0‖ ≤ _
    split_ifs
    · exact hb m hm
    · simp
  have h0 := actualProductCoefficient_norm_le a x hx ha' hb'
  by_cases h : T < (x.divisors.card : ℝ)^11
  · refine h0.trans ?_
    apply (le_div_iff₀ hT).mpr
    calc
      _ ≤ (x.divisors.card : ℝ)^12 * (x.divisors.card : ℝ)^11 :=
        mul_le_mul_of_nonneg_left h.le (by positivity)
      _ = _ := by rw [← pow_add]
  · have hz : actualProductCoefficient a x = 0 := by
      unfold actualProductCoefficient
      apply sum_eq_zero
      intro n hn
      apply sum_eq_zero
      intro m hm
      obtain ⟨hm, he⟩ := mem_filter.mp hm
      have hdiv : m.divisors ⊆ x.divisors := by
        intro t ht
        exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ht).1.trans
          ⟨n, by rw [mul_comm]; exact he.symm⟩,hx.ne'⟩
      have hdc : (m.divisors.card : ℝ) ≤ x.divisors.card := by exact_mod_cast card_le_card hdiv
      have hmT := (hb m hm).trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdc 11).trans (le_of_not_gt h))
      change d.alpha n * (if T < ‖d.beta m‖ then d.beta m else 0) = 0
      rw [if_neg (not_lt_of_ge hmT),mul_zero]
    rw [hz,norm_zero]
    positivity

private theorem productDist_eq (N x : ℕ) :
    ((N:ℤ)-(x:ℤ)).natAbs = Nat.dist x N := by
  change _ = x - N + (N - x)
  omega

def farBetaMomentExponent : ℕ := 2^46

set_option maxHeartbeats 1000000 in
/-- Pay the manuscript's beta truncation in the original high-conductor
projection, retaining the actual product support and nonzero difference. -/
theorem highFarBetaProduct_pool_le (R N Q W Y : ℕ) (d : MediumAtom) (T : ℝ)
    (hR : 1 ≤ R) (hT : 0 < T) (hY : 1 ≤ Y) (hNY : N ≤ Y)
    (hS : farProductSet d N W ⊆ Icc 1 Y)
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^11) :
    (∑ q ∈ Icc 1 Q, ‖highFarBetaProduct R N q W d T‖) ≤
      (3*(Y:ℝ)*(1+Real.log (Y:ℝ))^farBetaMomentExponent*conductorHarmonicFactor Q^4)/T := by
  let S := farProductSet d N W
  let g (x : ℕ) : ℝ := (x.divisors.card:ℝ)^23
  let k (x : ℕ) : ℝ := ((Nat.dist x N).divisors.card:ℝ)
  let L := 1+Real.log (Y:ℝ)
  let H := conductorHarmonicFactor Q
  have hL : 1 ≤ L := by
    dsimp [L]
    have h := Real.log_nonneg (show 1 ≤ (Y:ℝ) by exact_mod_cast hY)
    linarith
  have hI : Icc 1 Y = Ioc 0 Y := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  have hne (x : ℕ) (hx : x ∈ S) : x ≠ N := by
    have hh := (mem_filter.mp hx).2
    intro he
    subst x
    simp [Nat.dist] at hh
  have hC : (∑ x ∈ S, g x^2) ≤ (Y:ℝ)*L^(farBetaMomentExponent-1) := by
    calc
      _ ≤ ∑ x ∈ Icc 1 Y, (x.divisors.card:ℝ)^46 := by
        simp only [g,←pow_mul,Nat.reduceMul]
        exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [hI]
        simpa only [L,Nat.floor_natCast,fouvryTau_two,farBetaMomentExponent] using
          sum_fouvryTau_pow_le_real (k:=2) (by norm_num) 46 (show 1 ≤ (Y:ℝ) by exact_mod_cast hY)
  have hK : (∑ x ∈ S, k x^2) ≤ 2*((Y:ℝ)*L^3) := by
    have hS' : S.erase N = S := erase_eq_of_notMem (fun hx => hne N hx rfl)
    have h := sum_dist_divisor_pow_le S N Y 2 hY (fun x hx => by
      have := (mem_Icc.mp (hS hx)).2
      change x-N+(N-x) ≤ Y
      omega)
    rw [hS'] at h
    norm_num at h
    exact h
  have hMixed : (∑ x ∈ S, g x*k x) ≤ 3*(Y:ℝ)*L^farBetaMomentExponent := by
    calc
      _ ≤ ∑ x ∈ S, (g x^2+k x^2) := by
        apply sum_le_sum
        intro x _
        nlinarith [sq_nonneg (g x-k x),sq_nonneg (g x),sq_nonneg (k x)]
      _ = _ := by rw [sum_add_distrib]
      _ ≤ (Y:ℝ)*L^(farBetaMomentExponent-1)+2*((Y:ℝ)*L^3) := add_le_add hC hK
      _ ≤ _ := by
        have h1 : L^(farBetaMomentExponent-1) ≤ L^farBetaMomentExponent := pow_le_pow_right₀ hL (by decide)
        have h2 : L^(3:ℕ) ≤ L^farBetaMomentExponent := pow_le_pow_right₀ hL (by decide)
        calc
          _ ≤ (Y:ℝ)*L^farBetaMomentExponent + 2*((Y:ℝ)*L^farBetaMomentExponent) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Y))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Y)) (by norm_num))
          _ = _ := by ring
  unfold highFarBetaProduct
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ x ∈ S,
        ‖actualProductCoefficient (highBetaAtom d T) x‖ * ‖highProductKernel R N q x‖ := by
      apply sum_le_sum
      intro q _
      simpa only [norm_mul] using (norm_sum_le S
        (fun x => actualProductCoefficient (highBetaAtom d T) x * highProductKernel R N q x))
    _ = ∑ x ∈ S, ‖actualProductCoefficient (highBetaAtom d T) x‖ *
        ∑ q ∈ Icc 1 Q, ‖highProductKernel R N q x‖ := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ x ∈ S, (g x/T)*(k x*H^4) := by
      apply sum_le_sum
      intro x hx
      have hp := (mem_Icc.mp (hS hx)).1
      have hh := highProductKernel_pool_le R N x Q hR (hne x hx)
      rw [productDist_eq] at hh
      exact mul_le_mul (highBetaCoefficient_norm_le d x T hp hT ha hb)
        hh (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = (∑ x ∈ S, g x*k x)*H^4/T := by
      rw [sum_mul, sum_div]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMixed (by positivity)) hT.le

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
