import ImbalancedChen.P3BM001ActualSquareCommonAlpha
import Batteries.Tactic.OpenPrivate

/-!
# The outside-common-modulus rough-prime rejection

The two signed shifts keep the same common large divisor. That divisor
increases the modulus of the second alpha's congruence. Counting that
class and grouping the true product fibres leaves a ninth shifted
divisor moment.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset Filter Asymptotics
open scoped BigOperators Topology

open private square_common_alpha_class_card_le from ImbalancedChen.P3BM001ActualSquareCommonAlphaCount
open private squareCommon_qd_divisor_sum_le from ImbalancedChen.P3BM001ActualSquareCommonAlpha
open private rejected_product_mem_window from ImbalancedChen.P3BM001ActualCrossRejection

private abbrev outsideTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => outsideTau

private abbrev outsideShift (a : MediumAtom) (v : ℕ) : ℕ := (a.residue - (v : ℤ)).natAbs

private abbrev outsideScale (a : MediumAtom) : ℝ :=
  a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)

/-- The common large prime in the shifted products, with its strengthened
alpha congruence. Both shifts are evaluated on the original product. -/
def squareRoughOutsideKeep (a : MediumAtom) (ell n₁ n₂ m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ outsideScale a < (p : ℝ) ∧
    p ∣ outsideShift a (n₁*m) ∧ p ∣ outsideShift a (n₂*m) ∧
    Nat.ModEq (ell*p) n₁ n₂

theorem squareRoughOutsideKeep_comm (a : MediumAtom) (ell n₁ n₂ m : ℕ) :
    squareRoughOutsideKeep a ell n₁ n₂ m ↔ squareRoughOutsideKeep a ell n₂ n₁ m := by
  constructor <;> rintro ⟨p, hp, hz, hp₁, hp₂, hclass⟩ <;>
    exact ⟨p, hp, hz, hp₂, hp₁, hclass.symm⟩

/-- The shifted energy for the symmetric outside-common-modulus
rejection. The signed-to-energy bound contributes an external factor two. -/
def squareRoughOutside_shiftedEnergy (a : MediumAtom) (j : ℕ) : ℝ :=
  ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
    ∑ n₁ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
      let W := outsideShift a (n₁*m)
      if W ≠ 0 ∧ q*d ∣ W then
        τ d^2 * τ W^4 *
          ((a.alphaCarrier.filter
            (fun n₂ => Nat.ModEq (q*d) n₁ n₂ ∧ squareRoughOutsideKeep a (q*d) n₁ n₂ m)).card : ℝ)
      else 0

private theorem squareRoughOutside_count_le (a : MediumAtom) (ell n₁ m : ℕ)
    (hU : 1 ≤ a.U) (hell : 0 < ell) (hz : 0 < outsideScale a)
    (hW : outsideShift a (n₁*m) ≠ 0) :
    ((a.alphaCarrier.filter (fun n₂ =>
        Nat.ModEq ell n₁ n₂ ∧ squareRoughOutsideKeep a ell n₁ n₂ m)).card : ℝ) ≤
      τ (outsideShift a (n₁*m)) * (2*a.U / ((ell : ℝ) * outsideScale a) + 1) := by
  let W := outsideShift a (n₁*m)
  let P := W.primeFactors.filter (fun p : ℕ => outsideScale a < (p : ℝ))
  let C (p : ℕ) := a.alphaCarrier.filter (fun n₂ => Nat.ModEq (ell*p) n₁ n₂)
  let N := a.alphaCarrier.filter (fun n₂ =>
    Nat.ModEq ell n₁ n₂ ∧ squareRoughOutsideKeep a ell n₁ n₂ m)
  have hcover : N ⊆ P.biUnion C := by
    intro n₂ hn₂
    obtain ⟨hn, _, p, hp, hpz, hpW, _, hclass⟩ := mem_filter.mp hn₂
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpW, hW⟩, hpz⟩,
      mem_filter.mpr ⟨hn, hclass⟩⟩
  have hcard : N.card ≤ ∑ p ∈ P, (C p).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hP : (P.card : ℝ) ≤ τ W := by
    have hsub : P ⊆ W.divisors := by
      unfold P
      rw [Nat.primeFactors_eq_to_filter_divisors_prime]
      exact (filter_subset _ _).trans (filter_subset _ _)
    exact_mod_cast card_le_card hsub
  let K := 2*a.U / ((ell : ℝ) * outsideScale a) + 1
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have h2U : 0 ≤ 2*a.U := by linarith
  have hK : 0 ≤ K := add_nonneg (div_nonneg h2U (mul_nonneg hellR.le hz.le)) zero_le_one
  change (N.card : ℝ) ≤ τ W * K
  calc
    _ ≤ ∑ p ∈ P, ((C p).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _p ∈ P, K := by
      apply sum_le_sum
      intro p hp
      have hp' := mem_filter.mp hp
      have hp0 := (Nat.mem_primeFactors.mp hp'.1).1.pos
      refine (square_common_alpha_class_card_le a (ell*p) n₁ hU
        (Nat.mul_pos hell hp0)).trans ?_
      change 2*a.U / ((ell*p : ℕ) : ℝ) + 1 ≤ 2*a.U / ((ell : ℝ)*outsideScale a) + 1
      rw [Nat.cast_mul]
      exact add_le_add (div_le_div_of_nonneg_left h2U (mul_pos hellR hz)
        (mul_le_mul_of_nonneg_left hp'.2.le hellR.le)) le_rfl
    _ = (P.card : ℝ) * K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hP hK

private theorem squareRoughOutside_product_weight_le (a : MediumAtom) (hU : 1 ≤ a.U)
    (hV : 1 ≤ a.V) (f : ℕ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ n ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V, f (n*m)) ≤
      ∑ v ∈ Ioc 0 (Nat.floor (5*a.scale)), τ v * f v := by
  let T := a.alphaCarrier ×ˢ smoothMajorantCarrier a.V
  let V := Ioc 0 (Nat.floor (5*a.scale))
  let g (nm : ℕ × ℕ) := nm.1 * nm.2
  have hmap : ∀ nm ∈ T, g nm ∈ V := by
    intro nm hnm
    obtain ⟨hn,hm⟩ := mem_product.mp hnm
    exact rejected_product_mem_window a hU hV hn hm
  have hc (v : ℕ) (hv : v ∈ V) : ((T.filter (fun t => g t = v)).card : ℝ) ≤ τ v := by
    have hsub : T.filter (fun t => g t = v) ⊆ v.divisorsAntidiagonal := by
      intro nm hn
      exact Nat.mem_divisorsAntidiagonal.mpr
        ⟨(mem_filter.mp hn).2, (mem_Ioc.mp hv).1.ne'⟩
    have hcard : v.divisorsAntidiagonal.card = v.divisors.card := by
      rw [← Nat.map_div_right_divisors]
      exact card_map _
    exact_mod_cast (card_le_card hsub).trans_eq hcard
  calc
    _ = ∑ nm ∈ T, f (g nm) := by simp only [T, g, sum_product]
    _ = ∑ v ∈ V, ∑ nm ∈ T.filter (fun t => g t = v), f (g nm) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      have hconst : (∑ nm ∈ T.filter (fun t => g t = v), f (g nm)) =
          ((T.filter (fun t => g t = v)).card : ℝ) * f v := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro nm hn
        rw [(mem_filter.mp hn).2]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (hc v hv) (hf v)

/-- The exact shifted ninth-moment payment for the outside rough
branch, before the occupied block's scale margins are applied. -/
theorem squareRoughOutside_shiftedEnergy_le (a : MediumAtom) (j : ℕ)
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) (hQ : 1 ≤ a.Q1) (hz : 0 < outsideScale a) :
    squareRoughOutside_shiftedEnergy a j ≤
      (4*a.U / (a.Q1*(2 : ℝ)^j*outsideScale a) + 1) *
        ∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v : ℤ) ≠ a.residue),
          τ v * τ (outsideShift a v)^9 := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let S := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let Y := a.Q1 * (2 : ℝ)^j
  let z := outsideScale a
  let K := 4*a.U/(Y*z)+1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let G (q d n m : ℕ) : ℝ :=
    let w := outsideShift a (n*m)
    if w ≠ 0 ∧ q*d ∣ w then τ d^2 * τ w^5 else 0
  have hrow (q d n m : ℕ) (hq : q ∈ Q) (hd : d ∈ D) :
      (if outsideShift a (n*m) ≠ 0 ∧ q*d ∣ outsideShift a (n*m) then
          τ d^2 * τ (outsideShift a (n*m))^4 *
            ((S.filter (fun n₂ => Nat.ModEq (q*d) n n₂ ∧
              squareRoughOutsideKeep a (q*d) n n₂ m)).card : ℝ)
        else 0) ≤ K * G q d n m := by
    let w := outsideShift a (n*m)
    by_cases h : w ≠ 0 ∧ q*d ∣ w
    · have hq' := (mem_filter.mp hq).1
      have hell := Nat.mul_pos (smoothMajorantCarrier_pos hQ hq') (dyadicCarrier_pos hd)
      have hgeom : Y/2 ≤ ((q*d : ℕ) : ℝ) :=
        (smoothMajorant_dyadic_product_bounds hQ hq' hd).1
      have hden : (Y*z)/2 ≤ (((q*d : ℕ) : ℝ)*z) := by
        calc
          _ = (Y/2)*z := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hgeom hz.le
      have hfrac : 2*a.U/(((q*d : ℕ) : ℝ)*z)+1 ≤ K := by
        dsimp only [K]
        refine add_le_add ?_ le_rfl
        calc
          _ ≤ 2*a.U/((Y*z)/2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = _ := by rw [div_div_eq_mul_div]; ring
      have hCount : ((S.filter (fun n₂ => Nat.ModEq (q*d) n n₂ ∧
          squareRoughOutsideKeep a (q*d) n n₂ m)).card : ℝ) ≤ τ w * K :=
        (squareRoughOutside_count_le a (q*d) n m hU hell hz h.1).trans
          (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _))
      change (if w ≠ 0 ∧ q*d ∣ w then _ else (0 : ℝ)) ≤
        K * (if w ≠ 0 ∧ q*d ∣ w then τ d^2 * τ w^5 else 0)
      rw [if_pos h, if_pos h]
      exact (mul_le_mul_of_nonneg_left hCount (by positivity)).trans_eq (by ring)
    · change (if w ≠ 0 ∧ q*d ∣ w then _ else (0 : ℝ)) ≤
        K * (if w ≠ 0 ∧ q*d ∣ w then τ d^2 * τ w^5 else 0)
      rw [if_neg h, if_neg h, mul_zero]
  let F (v : ℕ) : ℝ := if outsideShift a v ≠ 0 then τ (outsideShift a v)^9 else 0
  have hF (v : ℕ) : 0 ≤ F v := by unfold F; split_ifs <;> positivity
  have hcollapse (n m : ℕ) : (∑ q ∈ Q, ∑ d ∈ D, G q d n m) ≤ F (n*m) := by
    let w := outsideShift a (n*m)
    by_cases hw : w ≠ 0
    · have hEq : (∑ q ∈ Q, ∑ d ∈ D, G q d n m) =
          (∑ q ∈ Q, ∑ d ∈ D, if q*d ∣ w then τ d^2 else 0) * τ w^5 := by
        simp only [sum_mul]
        refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => ?_
        change (if w ≠ 0 ∧ q*d ∣ w then τ d^2 * τ w^5 else 0) =
          (if q*d ∣ w then τ d^2 else 0) * τ w^5
        by_cases hd : q*d ∣ w
        · have hh : w ≠ 0 ∧ q*d ∣ w := ⟨hw, hd⟩
          simp only [if_pos hh, if_pos hd]
        · simp only [if_neg hd, if_neg (fun h : w ≠ 0 ∧ q*d ∣ w => hd h.2), zero_mul]
      rw [hEq]
      change _ ≤ if w ≠ 0 then τ w^9 else 0
      rw [if_pos hw]
      exact (mul_le_mul_of_nonneg_right (squareCommon_qd_divisor_sum_le Q D hw)
        (by positivity)).trans_eq (by ring)
    · have hzero : w = 0 := not_not.mp hw
      change (∑ q ∈ Q, ∑ d ∈ D, if w ≠ 0 ∧ q*d ∣ w then τ d^2 * τ w^5 else 0) ≤
        if w ≠ 0 then τ w^9 else 0
      simp only [hzero, ne_eq, not_true_eq_false, false_and, if_false, sum_const_zero, le_refl]
  calc
    squareRoughOutside_shiftedEnergy a j ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ n ∈ S, ∑ m ∈ M,
        K * G q d n m :=
      sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun n _ =>
        sum_le_sum fun m _ => hrow q d n m hq hd
    _ = K * (∑ q ∈ Q, ∑ d ∈ D, ∑ n ∈ S, ∑ m ∈ M, G q d n m) := by
      simp only [mul_sum]
    _ = K * (∑ n ∈ S, ∑ m ∈ M, ∑ q ∈ Q, ∑ d ∈ D, G q d n m) := by
      apply congrArg (K * ·)
      calc
        _ = ∑ qd ∈ Q ×ˢ D, ∑ nm ∈ S ×ˢ M, G qd.1 qd.2 nm.1 nm.2 := by
          simp only [sum_product]
        _ = ∑ nm ∈ S ×ˢ M, ∑ qd ∈ Q ×ˢ D, G qd.1 qd.2 nm.1 nm.2 := sum_comm
        _ = _ := by simp only [sum_product]
    _ ≤ K * (∑ n ∈ S, ∑ m ∈ M, F (n*m)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => sum_le_sum fun m _ => hcollapse n m) hK
    _ ≤ K * (∑ v ∈ Ioc 0 (Nat.floor (5*a.scale)), τ v * F v) :=
      mul_le_mul_of_nonneg_left (squareRoughOutside_product_weight_le a hU hV F hF) hK
    _ = _ := by
      apply congrArg (K * ·)
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      have he : outsideShift a v ≠ 0 ↔ (v : ℤ) ≠ a.residue := by
        simp only [outsideShift, Int.natAbs_ne_zero, sub_ne_zero, ne_comm]
      by_cases hv : (v : ℤ) ≠ a.residue
      · simp only [F, if_pos hv, if_pos (he.mpr hv)]
      · simp only [F, if_neg hv, if_neg (fun h => hv (he.mp h)), mul_zero]

/-- The outside-common-modulus energy has arbitrary logarithmic saving
on occupied actual dyadic blocks. The constants are fixed before the
medium atom and the two dyadic indices. -/
theorem exists_squareRoughOutside_shiftedEnergy_log_saving (sigma kappa : ℝ)
    (hsigma : 0 < sigma) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
      a.scale = x → MediumAdmissible B sigma kappa c0 a → ∀ j k : ℕ,
      (∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0) →
        squareRoughOutside_shiftedEnergy a j ≤
          C * a.V * a.U^2 / (a.Q1 * (2 : ℝ)^j * (Real.log x)^A) := by
  obtain ⟨C, hC, E, hMoment⟩ := eventually_mixedShiftedDivisorMoment_offDiagonal_le (1+kappa) 9
  have hdelta := half_pos hsigma
  have hsmall : (fun x : ℝ => (Real.log x)^(E+A)) =o[atTop] (fun x => x^(sigma/2)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop ((E+A : ℕ) : ℝ) hdelta
  refine ⟨5*C, by positivity, ?_⟩
  filter_upwards [hMoment, eventually_roughCutoff_ceil_sub_one_ge_log_pow (E+A),
    hsmall.bound (by norm_num : (0:ℝ) < 1), eventually_e1SplitScale_reserve hsigma,
    eventually_ge_atTop (2 : ℝ)] with x hM hZ hSmall hReserve hx
  intro B c0 a hax hAdm j k hOcc
  let l := Real.log x
  let L := l^(E+A)
  let z := outsideScale a
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  let Y := a.Q1 * (2 : ℝ)^j
  have hx0 : 0 < x := by linarith
  have hl : 0 < l := Real.log_pos (by linarith)
  have hL : 0 < L := pow_pos hl _
  have hU := hAdm.1
  have hV := hAdm.2.1
  have hQ := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hz : 0 < z := Real.rpow_pos_of_pos (by simpa only [hax] using hx0) _
  have hZ' : L ≤ z := by
    have h := Nat.ceil_lt_add_one hz.le
    have hp : L ≤ (Nat.ceil z : ℝ) - 1 := by simpa only [z, outsideScale, hax] using hZ
    linarith
  have hSmall' : L ≤ x^(sigma/2) := by
    simpa only [L, l, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le (E+A)),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hSmall
  have hDsmall : (2 : ℝ)^j ≤ x^(sigma/2) :=
    (actualBlock_scale_bounds a z y j k hAdm.2.2.2.1 hAdm.2.2.2.2.1 hOcc).1.trans
      (by simpa only [y, hax] using hReserve.1)
  have hfirst : a.Q1 ≤ a.U * x^(-sigma) := by
    obtain ⟨_, _, _, _, _, _, _, _, hfirst, _⟩ := hAdm
    simpa only [hax] using hfirst.le
  have hYsmall : Y ≤ a.U * x^(-(sigma/2)) := by
    dsimp only [Y]
    calc
      _ ≤ (a.U*x^(-sigma))*x^(sigma/2) :=
        mul_le_mul hfirst hDsmall (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
  have hYL : Y*L ≤ a.U := by
    calc
      _ ≤ (a.U*x^(-(sigma/2)))*x^(sigma/2) :=
        mul_le_mul hYsmall hSmall' hL.le (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; simp
  have hfrac : 4*a.U/(Y*z)+1 ≤ 5*(a.U/(Y*L)) := by
    have hden : Y*L ≤ Y*z := mul_le_mul_of_nonneg_left hZ' hY.le
    have hunit : 1 ≤ a.U/(Y*L) := (le_div_iff₀ (mul_pos hY hL)).mpr
      (by simpa only [one_mul] using hYL)
    calc
      _ ≤ 4*a.U/(Y*L)+1 :=
        add_le_add (div_le_div_of_nonneg_left (by positivity) (mul_pos hY hL) hden) le_rfl
      _ ≤ 4*a.U/(Y*L)+a.U/(Y*L) := add_le_add le_rfl hunit
      _ = _ := by ring
  have hres : (a.residue.natAbs : ℝ) ≤ x^(1+kappa) := by
    obtain ⟨_, _, _, _, _, _, _, hres, _⟩ := hAdm
    simpa only [hax] using hres
  have hMom :
      (∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v : ℤ) ≠ a.residue),
        τ v * τ (outsideShift a v)^9) ≤ C*x*l^E := by
    simpa only [hax, l] using hM a.residue hres
  refine (squareRoughOutside_shiftedEnergy_le a j hU hV hQ hz).trans ?_
  change (4*a.U/(Y*z)+1) * _ ≤ _
  calc
    _ ≤ (5*(a.U/(Y*L))) * (C*x*l^E) :=
      mul_le_mul hfrac hMom (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by
      have hphys : x = a.U * a.V := by simpa only [MediumAtom.scale] using hax.symm
      change _ = 5*C*a.V*a.U^2/(Y*l^A)
      dsimp only [L]
      rw [pow_add, hphys]
      field_simp [hY.ne', hl.ne']

end

end ImbalancedChen.Part3.M001
