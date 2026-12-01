import ImbalancedChen.P3BM001ActualSquareCommonAlphaCount
import ImbalancedChen.P3BM001ActualSquareNear
import ImbalancedChen.P3BM001ActualSquareNearMoment
import ImbalancedChen.P3BM001FiniteZeroFrequency
import ImbalancedChen.Part3E1MediumCaps

/-!
# The physical common-alpha deletion of the original S3'

The energy estimate uses the two nonzero signed shifts. The common prime
forces the other alpha label into a progression modulo ell*p, while the
original primitive first modulus remains in place.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter Asymptotics
open scoped BigOperators Topology

private abbrev commonAlphaTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => commonAlphaTau

private abbrev commonAlphaShift (a : MediumAtom) (v : ℕ) : ℕ :=
  (a.residue - (v : ℤ)).natAbs

private theorem squareCommon_qd_divisor_sum_le (Q D : Finset ℕ) {w : ℕ} (hw : w ≠ 0) :
    (∑ q ∈ Q, ∑ d ∈ D, if q * d ∣ w then τ d^2 else 0) ≤ τ w^4 := by
  let P := (Q ×ˢ D).filter fun qd => qd.1 * qd.2 ∣ w
  let G := w.divisors ×ˢ w.divisors
  have hsub : P ⊆ G := by
    intro p hp
    have hpd := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hpd, hw⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hpd, hw⟩⟩
  have ht : ∀ t ∈ P, τ t.2 ≤ τ w := by
    intro t ht
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hw
      (Nat.dvd_of_mem_divisors (mem_product.mp (hsub ht)).2))
  calc
    _ = ∑ t ∈ P, τ t.2^2 := by simp only [P, sum_filter, sum_product]
    _ ≤ ∑ _t ∈ P, τ w^2 := sum_le_sum fun t ht' =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (ht t ht') 2
    _ = (P.card : ℝ) * τ w^2 := by simp
    _ ≤ (G.card : ℝ) * τ w^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (sq_nonneg _)
    _ = _ := by simp only [G, card_product, Nat.cast_mul]; ring

private theorem squareCommon_product_weight_le (a : MediumAtom) (hU : 1 ≤ a.U)
    (hV : 1 ≤ a.V) (f : ℕ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ n ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V, τ n * f (n*m)) ≤
      ∑ v ∈ Ioc 0 (Nat.floor (5 * a.scale)), τ v^2 * f v := by
  let T := a.alphaCarrier ×ˢ smoothMajorantCarrier a.V
  let V := Ioc 0 (Nat.floor (5 * a.scale))
  let g (nm : ℕ × ℕ) := nm.1 * nm.2
  have hmap : ∀ nm ∈ T, g nm ∈ V := by
    intro nm hnm
    obtain ⟨hn, hm⟩ := mem_product.mp hnm
    have hn' : nm.1 ∈ factorCarrier a.U := (mem_filter.mp hn).1
    have hnlo : 0 < nm.1 := by
      have hlo := hU.trans (e1FactorCarrier_bounds (zero_le_one.trans hU) hn').1
      exact_mod_cast (zero_lt_one.trans_le hlo)
    have hmlo := smoothMajorantCarrier_pos hV hm
    apply mem_Ioc.mpr
    refine ⟨Nat.mul_pos hnlo hmlo, Nat.le_floor ?_⟩
    simp only [g, Nat.cast_mul]
    calc
      _ ≤ (2 * a.U) * (5 * a.V / 2) := mul_le_mul
        (e1FactorCarrier_bounds (zero_le_one.trans hU) hn').2
        (smoothMajorantCarrier_bounds hV hm).2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by unfold MediumAtom.scale; ring
  have hsub (v : ℕ) (hv : v ∈ V) :
      T.filter (fun t => g t = v) ⊆ v.divisorsAntidiagonal := fun t ht =>
    Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp ht).2, (mem_Ioc.mp hv).1.ne'⟩
  calc
    _ = ∑ t ∈ T, τ t.1 * f (g t) := by simp only [T, g, sum_product]
    _ = ∑ v ∈ V, ∑ t ∈ T.filter (fun t => g t = v), τ t.1 * f (g t) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ v ∈ V, τ v^2 * f v := by
      apply sum_le_sum
      intro v hv
      have hcard : (v.divisorsAntidiagonal.card : ℝ) = τ v := by
        rw [← Nat.map_div_right_divisors]
        simp only [card_map]
      calc
        _ ≤ ∑ t ∈ T.filter (fun t => g t = v), τ v * f v := by
          apply sum_le_sum
          intro t ht
          have hd : t.1 ∣ v := ⟨t.2, (mem_filter.mp ht).2.symm⟩
          have htau : τ t.1 ≤ τ v := by
            exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (mem_Ioc.mp hv).1.ne' hd)
          rw [(mem_filter.mp ht).2]
          exact mul_le_mul_of_nonneg_right htau (hf v)
        _ = ((T.filter (fun t => g t = v)).card : ℝ) * (τ v * f v) := by simp
        _ ≤ (v.divisorsAntidiagonal.card : ℝ) * (τ v * f v) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (hsub v hv))
            (mul_nonneg (Nat.cast_nonneg _) (hf v))
        _ = _ := by rw [hcard]; ring

/-- The physical common-alpha deletion in the exact signed S3' partition. -/
def actualSquareCommonAlphaRejected (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℂ :=
  actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
    squareDeletedPair a ell r s n₁ n₂ m ∧ (ell*r).Coprime s ∧ ¬n₁.Coprime n₂)

/-- The common large prime of the original two alpha labels. -/
def squareCommonAlphaKeep (z : ℝ) (n₁ n₂ : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ z < (p : ℝ) ∧ p ∣ n₁ ∧ p ∣ n₂

/-- Pay the weighted shifted energy for common-alpha pairs. The source
requires a primitive first alpha label for the exact ell*p class count. -/
theorem actualSquareCommonAlpha_shiftedEnergy_le (a : MediumAtom) (j e : ℕ) {z : ℝ}
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) (hQ : 1 ≤ a.Q1) (hz : 0 < z) :
    (∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
      ∑ n ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
        if n.Coprime (q*d) ∧ commonAlphaShift a (n*m) ≠ 0 ∧ q*d ∣ commonAlphaShift a (n*m) then
          τ d^2 * τ (commonAlphaShift a (n*m))^e *
            ((a.alphaCarrier.filter (fun n₂ => Nat.ModEq (q*d) n n₂ ∧
              squareCommonAlphaKeep z n n₂)).card : ℝ)
        else 0) ≤
      (4*a.U / (a.Q1*(2 : ℝ)^j*z) + 1) *
        ∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v : ℤ) ≠ a.residue),
          τ v^2 * τ (commonAlphaShift a v)^(e+4) := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let S := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let Y := a.Q1 * (2 : ℝ)^j
  let K := 4*a.U/(Y*z)+1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let V (n m : ℕ) : ℝ := τ n * (τ (commonAlphaShift a (n*m))^e * K)
  let G (q d n m : ℕ) : ℝ :=
    if commonAlphaShift a (n*m) ≠ 0 ∧ q*d ∣ commonAlphaShift a (n*m)
      then τ d^2 * V n m else 0
  have hrow (q d n m : ℕ) (hq : q ∈ Q) (hd : d ∈ D) (hn : n ∈ S) :
      (if n.Coprime (q*d) ∧ commonAlphaShift a (n*m) ≠ 0 ∧ q*d ∣ commonAlphaShift a (n*m) then
          τ d^2 * τ (commonAlphaShift a (n*m))^e *
            ((S.filter (fun n₂ => Nat.ModEq (q*d) n n₂ ∧ squareCommonAlphaKeep z n n₂)).card : ℝ)
        else 0) ≤ G q d n m := by
    by_cases h : n.Coprime (q*d) ∧ commonAlphaShift a (n*m) ≠ 0 ∧ q*d ∣ commonAlphaShift a (n*m)
    · simp only [G, if_pos h, if_pos h.2]
      have hq' := (mem_filter.mp hq).1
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
          _ = _ := by
            rw [div_div_eq_mul_div]
            ring
      have hcount : ((S.filter (fun n₂ =>
          Nat.ModEq (q*d) n n₂ ∧ squareCommonAlphaKeep z n n₂)).card : ℝ) ≤ τ n * K :=
        (squareCommonAlpha_count_le a (q*d) n hU hell hn h.1 hz).trans
          (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _))
      calc
        _ ≤ τ d^2 * τ (commonAlphaShift a (n*m))^e * (τ n * K) :=
          mul_le_mul_of_nonneg_left hcount (by positivity)
        _ = _ := by dsimp only [V]; ring
    · rw [if_neg h]
      dsimp only [G]
      split_ifs
      · dsimp only [V]
        positivity
      · exact le_rfl
  let W (v : ℕ) : ℝ := if commonAlphaShift a v ≠ 0 then τ (commonAlphaShift a v)^(e+4) else 0
  have hW (v : ℕ) : 0 ≤ W v := by
    unfold W
    split_ifs <;> positivity
  have hcollapse (n m : ℕ) :
      (∑ q ∈ Q, ∑ d ∈ D, G q d n m) ≤ K * (τ n * W (n*m)) := by
    let w := commonAlphaShift a (n*m)
    by_cases hw : w ≠ 0
    · have hEq : (∑ q ∈ Q, ∑ d ∈ D, G q d n m) =
          (∑ q ∈ Q, ∑ d ∈ D, if q*d ∣ w then τ d^2 else 0) * V n m := by
        simp only [sum_mul]
        refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => ?_
        dsimp only [G]
        by_cases hd : q*d ∣ w
        · have hh : commonAlphaShift a (n*m) ≠ 0 ∧ q*d ∣ commonAlphaShift a (n*m) := ⟨hw, hd⟩
          simp only [if_pos hh, if_pos hd]
        · have hh : ¬ (commonAlphaShift a (n*m) ≠ 0 ∧ q*d ∣ commonAlphaShift a (n*m)) :=
            fun h => hd h.2
          simp only [if_neg hh, if_neg hd, zero_mul]
      rw [hEq]
      calc
        _ ≤ τ w^4 * V n m :=
          mul_le_mul_of_nonneg_right (squareCommon_qd_divisor_sum_le Q D hw) (by
            dsimp only [V]
            positivity)
        _ = _ := by
          dsimp only [V, W]
          rw [if_pos hw, pow_add]
          ring
    · have hWzero : commonAlphaShift a (n*m) = 0 := not_not.mp hw
      simp only [G, W, hWzero, ne_eq, not_true_eq_false, false_and, if_false,
        sum_const_zero, mul_zero, le_refl]
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ n ∈ S, ∑ m ∈ M, G q d n m :=
      sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun n hn =>
        sum_le_sum fun m _ => hrow q d n m hq hd hn
    _ = ∑ t ∈ (Q ×ˢ D) ×ˢ (S ×ˢ M), G t.1.1 t.1.2 t.2.1 t.2.2 := by
      simp only [sum_product]
    _ = ∑ n ∈ S, ∑ m ∈ M, ∑ q ∈ Q, ∑ d ∈ D, G q d n m := by
      rw [sum_product, sum_comm]
      simp only [sum_product]
    _ ≤ ∑ n ∈ S, ∑ m ∈ M, K * (τ n * W (n*m)) :=
      sum_le_sum fun n _ => sum_le_sum fun m _ => hcollapse n m
    _ = K * ∑ n ∈ S, ∑ m ∈ M, τ n * W (n*m) := by simp only [mul_sum]
    _ ≤ K * ∑ v ∈ Ioc 0 (Nat.floor (5*a.scale)), τ v^2 * W v :=
      mul_le_mul_of_nonneg_left (squareCommon_product_weight_le a hU hV W hW) hK
    _ = _ := by
      congr 1
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      have he : commonAlphaShift a v ≠ 0 ↔ (v : ℤ) ≠ a.residue := by
        simp only [commonAlphaShift, Int.natAbs_ne_zero, sub_ne_zero, ne_comm]
      by_cases hv : (v : ℤ) ≠ a.residue
      · simp only [W, if_pos hv, if_pos (he.mpr hv)]
      · simp only [W, if_neg hv, if_neg (fun h => hv (he.mp h)), mul_zero]

private theorem squareCommon_mem_filter_iff {S : Finset ℕ} {P : ℕ → Prop} {n : ℕ}
    {dec : DecidablePred P} :
    n ∈ @Finset.filter ℕ P dec S ↔ n ∈ S ∧ P n := by
  let _ : DecidablePred P := dec
  exact mem_filter

/-- Bound the actual common-alpha deletion by an unmodulated mixed
divisor moment on the true positive product window. -/
theorem actualSquareCommonAlphaRejected_norm_le_moment
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hpsi : ∀ t, |psi t| ≤ 1) :
    let z := a.scale ^ (1 / (Real.log (Real.log a.scale))^3)
    ‖actualSquareCommonAlphaRejected a j k psi‖ ≤
      2 * ((4*a.U / (a.Q1*(2 : ℝ)^j*z) + 1) *
        ∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v : ℤ) ≠ a.residue),
          τ v^2 * τ (commonAlphaShift a v)^8) := by
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale))^3)
  let gate (ell r s n₁ n₂ m : ℕ) :=
    squareDeletedPair a ell r s n₁ n₂ m ∧ (ell*r).Coprime s ∧ ¬n₁.Coprime n₂
  let gate' (ell r s n₁ n₂ m : ℕ) :=
    gate ell r s n₁ n₂ m ∧ n₁ ∈ a.alphaCarrier ∧ a.alpha n₁ ≠ 0
  let keep (ell n₁ n₂ _m : ℕ) :=
    n₁.Coprime ell ∧ n₂.Coprime ell ∧ squareCommonAlphaKeep z n₁ n₂
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hz : 0 < z := by dsimp only [z, MediumAtom.scale]; positivity
  have hstrength :
      actualSquareCommonAlphaRejected a j k psi = actualDyadicSquareSum a j k psi gate' := by
    unfold actualSquareCommonAlphaRejected actualDyadicSquareSum
    refine sum_congr rfl fun q _ => sum_congr rfl fun d _ =>
      sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
      sum_congr rfl fun n₁ hn₁ => sum_congr rfl fun n₂ _ => ?_
    by_cases hnz : a.alpha n₁ = 0
    · simp only [squareWeight, hnz, mul_zero, zero_mul]
    · apply congrArg (squareWeight a q d r s n₁ n₂ psi * ·)
      refine sum_congr rfl fun m _ => ?_
      by_cases h : gate (q*d) r s n₁ n₂ m
      · have hh : gate' (q*d) r s n₁ n₂ m := ⟨h, hn₁, hnz⟩
        rw [if_pos hh]
        exact if_pos (show squareDeletedPair a (q*d) r s n₁ n₂ m ∧
          (q*d*r).Coprime s ∧ ¬n₁.Coprime n₂ from h)
      · have hh : ¬ gate' (q*d) r s n₁ n₂ m := fun hp => h hp.1
        rw [if_neg hh]
        exact if_neg (show ¬ (squareDeletedPair a (q*d) r s n₁ n₂ m ∧
          (q*d*r).Coprime s ∧ ¬n₁.Coprime n₂) from h)
  have hgate (ell r s n₁ n₂ m : ℕ) (h : gate' ell r s n₁ n₂ m) :
      squareDeletedPair a ell r s n₁ n₂ m ∧ keep ell n₁ n₂ m := by
    have hrough : ∀ n ∈ a.alphaCarrier, a.alpha n ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ := hAdm
      exact hr
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd
      (show n₁.gcd n₂ ≠ 1 from h.1.2.2)
    have hp₁ := hpdiv.trans (Nat.gcd_dvd_left n₁ n₂)
    have hp₂ := hpdiv.trans (Nat.gcd_dvd_right n₁ n₂)
    refine ⟨h.1.1, ?_⟩
    exact ⟨(Nat.coprime_mul_iff_right.mp h.1.1.1.1.1).1,
      (Nat.coprime_mul_iff_right.mp h.1.1.2.1.1).1,
      p, hp, hrough n₁ h.2.1 h.2.2 p hp hp₁, hp₁, hp₂⟩
  have hsym (ell n₁ n₂ m : ℕ) : keep ell n₁ n₂ m ↔ keep ell n₂ n₁ m := by
    have hs (u v : ℕ) (h : keep ell u v m) : keep ell v u m := by
      obtain ⟨hu,hv,p,hp,hbig,hpu,hpv⟩ := h
      exact ⟨hv,hu,p,hp,hbig,hpv,hpu⟩
    exact ⟨hs _ _, hs _ _⟩
  have henergy := actualDyadicSquareSum_norm_le_shiftedEnergy a j k hAdm psi hpsi gate' keep hgate hsym
  change ‖actualSquareCommonAlphaRejected a j k psi‖ ≤ _
  rw [hstrength]
  refine henergy.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (actualSquareCommonAlpha_shiftedEnergy_le a j 4 hU hV hQ hz)
  refine sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun n _ => sum_le_sum fun m _ => ?_
  dsimp only
  let W := commonAlphaShift a (n*m)
  by_cases hW : W ≠ 0 ∧ q*d ∣ W
  · by_cases hn : n.Coprime (q*d)
    · have hh : n.Coprime (q*d) ∧ W ≠ 0 ∧ q*d ∣ W := ⟨hn, hW⟩
      rw [if_pos hW, if_pos hh]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro n₂ hn₂
      obtain ⟨hmem, hsame, _, _, hprime⟩ := squareCommon_mem_filter_iff.mp hn₂
      exact squareCommon_mem_filter_iff.mpr ⟨hmem, hsame, hprime⟩
    · have hh : ¬ (n.Coprime (q*d) ∧ W ≠ 0 ∧ q*d ∣ W) := fun h => hn h.1
      rw [if_pos hW, if_neg hh]
      calc
        _ ≤ (τ d^2 * τ W^4) * (0 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Nat.cast_zero]
          apply Nat.cast_le.mpr
          change _ ≤ (∅ : Finset ℕ).card
          apply card_le_card
          intro n₂ hn₂
          exact (hn (squareCommon_mem_filter_iff.mp hn₂).2.2.1).elim
        _ = _ := by rw [mul_zero]
  · have hh : ¬ (n.Coprime (q*d) ∧ W ≠ 0 ∧ q*d ∣ W) := fun h => hW h.2
    rw [if_neg hW, if_neg hh]

/-- The common-alpha physical deletion has arbitrary logarithmic saving
on the original primitive smooth first-modulus carrier. -/
theorem exists_actualSquareCommonAlphaRejected_fixedCutoff_log_saving (sigma kappa : ℝ)
    (hsigma : 0 < sigma) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
      a.scale = x → MediumAdmissible B sigma kappa c0 a →
      ∀ j k : ℕ,
        ‖actualSquareCommonAlphaRejected a j k GevreyCutoff.cutoff‖ ≤
          C * a.V * a.U^2 / (a.Q1 * (2 : ℝ)^j * (Real.log x)^A) := by
  obtain ⟨C, hC, E, hMoment⟩ :=
    eventually_mixedShiftedDivisorPowers_offDiagonal_le (1+kappa) 2 8
  have hdelta := half_pos hsigma
  have hsmall : (fun x : ℝ => (Real.log x)^(E+A)) =o[atTop] (fun x => x^(sigma/2)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop ((E+A : ℕ) : ℝ) hdelta
  refine ⟨10*C, by positivity, ?_⟩
  filter_upwards [hMoment, eventually_roughCutoff_ceil_sub_one_ge_log_pow (E+A),
    hsmall.bound (by norm_num : (0:ℝ) < 1), eventually_e1SplitScale_reserve hsigma,
    eventually_ge_atTop (2 : ℝ)] with x hM hZ hSmall hReserve hx
  intro B c0 a hax hAdm j k
  let psi := GevreyCutoff.cutoff
  have hpsi (t : ℝ) : |psi t| ≤ 1 := by
    have ht := GevreyCutoff.cutoff_mem_Icc t
    simpa only [psi, abs_of_nonneg ht.1] using ht.2
  let l := Real.log x
  let L := l^(E+A)
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale))^3)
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
    have hp : L ≤ (Nat.ceil z : ℝ) - 1 := by simpa only [z, hax] using hZ
    linarith
  have hSmall' : L ≤ x^(sigma/2) := by
    simpa only [L, l, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le (E+A)),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hSmall
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0
  · have hDsmall : (2 : ℝ)^j ≤ x^(sigma/2) :=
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
    have hfrac : 4*a.U/(Y*z) + 1 ≤ 5*(a.U/(Y*L)) := by
      have hden : Y*L ≤ Y*z := mul_le_mul_of_nonneg_left hZ' hY.le
      have hunit : 1 ≤ a.U/(Y*L) := (le_div_iff₀ (mul_pos hY hL)).mpr
        (by simpa only [one_mul] using hYL)
      calc
        _ ≤ 4*a.U/(Y*L) + 1 :=
          add_le_add (div_le_div_of_nonneg_left (by positivity) (mul_pos hY hL) hden) le_rfl
        _ ≤ 4*a.U/(Y*L) + a.U/(Y*L) := add_le_add le_rfl hunit
        _ = _ := by ring
    have hres : (a.residue.natAbs : ℝ) ≤ x^(1+kappa) := by
      obtain ⟨_, _, _, _, _, _, _, hres, _⟩ := hAdm
      simpa only [hax] using hres
    have hMom :
        (∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v : ℤ) ≠ a.residue),
          τ v^2 * τ (commonAlphaShift a v)^8) ≤ C*x*l^E := by
      simpa only [hax, l] using hM a.residue hres
    have hraw := actualSquareCommonAlphaRejected_norm_le_moment a j k psi hAdm hpsi
    refine hraw.trans ?_
    change 2 * ((4*a.U/(Y*z)+1) * _) ≤ _
    calc
      _ ≤ 2 * ((5*(a.U/(Y*L))) * (C*x*l^E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfrac hMom
          (sum_nonneg fun _ _ => by positivity) (by positivity)) (by norm_num)
      _ = _ := by
        have hphys : x = a.U * a.V := by simpa only [MediumAtom.scale] using hax.symm
        change _ = 10*C*a.V*a.U^2/(Y*l^A)
        dsimp only [L]
        rw [pow_add, hphys]
        field_simp [hY.ne', hl.ne']
        ring
  · have hzΛ (d : ℕ) (hd : d ∈ dyadicCarrier j) (r : ℕ) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := not_not.mp fun hn => hOcc ⟨d, hd, r, hr, hn⟩
    have hzero : actualSquareCommonAlphaRejected a j k psi = 0 := by
      unfold actualSquareCommonAlphaRejected actualDyadicSquareSum
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr => ?_
      simp only [squareWeight, hzΛ d hd r hr, mul_zero, zero_mul, sum_const_zero]
    rw [hzero, norm_zero]
    positivity

end
end ImbalancedChen.Part3.M001
