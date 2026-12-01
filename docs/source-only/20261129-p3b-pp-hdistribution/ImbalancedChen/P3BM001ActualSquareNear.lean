import ImbalancedChen.P3BM001ActualSquareCRT
import ImbalancedChen.P3BM001ActualCrossRejection
import ImbalancedChen.P3BM001ActualSquareNearMoment
import Batteries.Tactic.OpenPrivate

/-!
The near rejection in the original square. Exact-product deletion makes
both shifted products nonzero. The two physical rough slots can then be
summed as divisors of the two shifts. A symmetric square majorant reduces
the paired divisor weight to one shifted product.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter Asymptotics
open scoped BigOperators Topology

open private square_primitive_pair_common_class from ImbalancedChen.P3BM001ActualSquareCRT
open private close_fibre_card from ImbalancedChen.P3BM001FiniteZeroFrequency
open private rejected_product_pair_sum_le from ImbalancedChen.P3BM001ActualCrossRejection

private abbrev nearTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => nearTau

private abbrev nearShift (a : MediumAtom) (v : ℕ) : ℕ := (a.residue - (v : ℤ)).natAbs

private abbrev squareNearGate (a : MediumAtom) (T : ℝ) (ell r s n₁ n₂ m : ℕ) : Prop :=
  squareDeletedPair a ell r s n₁ n₂ m ∧
    (ell * r).Coprime s ∧ n₁.Coprime n₂ ∧ nearBad T n₁ n₂

/-- The actual close-pair term in the existing S3' rejection partition. -/
def actualDyadicSquareNear (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) (T : ℝ) : ℂ :=
  actualDyadicSquareSum a j k psi (squareNearGate a T)

private abbrev nearCenter (a : MediumAtom) (keep : ℕ → ℕ → ℕ → ℕ → Prop) (ell n₁ n₂ m : ℕ) : Prop :=
  let W₁ := nearShift a (n₁*m)
  let W₂ := nearShift a (n₂*m)
  W₁ ≠ 0 ∧ W₂ ≠ 0 ∧ ell ∣ W₁ ∧ ell ∣ W₂ ∧ Nat.ModEq ell n₁ n₂ ∧ keep ell n₁ n₂ m

private theorem near_center_comm (a : MediumAtom) (keep : ℕ → ℕ → ℕ → ℕ → Prop)
    (hkeep : ∀ ell n₁ n₂ m, keep ell n₁ n₂ m ↔ keep ell n₂ n₁ m) (ell n₁ n₂ m : ℕ) :
    nearCenter a keep ell n₁ n₂ m ↔ nearCenter a keep ell n₂ n₁ m := by
  dsimp only [nearCenter]
  constructor <;> intro h
  · exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm,
      (hkeep ell n₁ n₂ m).mp h.2.2.2.2.2⟩
  · exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.1.symm,
      (hkeep ell n₁ n₂ m).mpr h.2.2.2.2.2⟩

private theorem near_shift_dvd {a : MediumAtom} {ell r n m : ℕ}
    (h : squarePrimitiveProgression a ell r n m) :
    ell*r ∣ nearShift a (n*m) := by
  apply Int.natCast_dvd.mp
  apply Int.modEq_iff_dvd.mp
  simpa only [Nat.cast_mul, mul_comm (n : ℤ)] using h.2

private theorem near_shift_ne_zero {a : MediumAtom} {ell r n m : ℕ}
    (h : squareDeletedProgression a ell r n m) :
    nearShift a (n*m) ≠ 0 := by
  intro h0
  exact h.2 (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)).symm

private theorem near_divisor_sum (S : Finset ℕ) {W : ℕ} (hW : W ≠ 0) (e : ℕ) :
    (∑ r ∈ S, if r ∣ W then τ r ^ e else 0) ≤ τ W ^ (e+1) := by
  rw [← sum_filter]
  have hsub : S.filter (fun r => r ∣ W) ⊆ W.divisors :=
    fun r hr => Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, hW⟩
  calc
    _ ≤ ∑ r ∈ W.divisors, τ r ^ e :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ _r ∈ W.divisors, τ W ^ e := by
      apply sum_le_sum
      intro r hr
      have hcard := card_le_card (Nat.divisors_subset_of_dvd hW (Nat.mem_divisors.mp hr).1)
      have hreal : τ r ≤ τ W := by exact_mod_cast hcard
      exact pow_le_pow_left₀ (by positivity) hreal e
    _ = _ := by rw [sum_const, nsmul_eq_mul, pow_succ, mul_comm]

private theorem near_weight_norm_le (a : MediumAtom) (q d r s n₁ n₂ m : ℕ)
    (psi : ℝ → ℝ) (hpsi : ∀ t, |psi t| ≤ 1)
    (ha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1)
    (hn₁ : n₁ ∈ a.alphaCarrier) (hn₂ : n₂ ∈ a.alphaCarrier)
    (h₂ : ∀ v ∈ factorCarrier a.Q2, ‖a.gamma2 v‖ ≤ 1)
    (h₃ : ∀ v ∈ factorCarrier a.Q3, ‖a.gamma3 v‖ ≤ 1) :
    ‖squareWeight a q d r s n₁ n₂ psi * (psi ((m : ℝ) / a.V) : ℂ)‖ ≤
      τ d ^ 2 * τ r * τ s := by
  have hq := hpsi ((q : ℝ) / a.Q1)
  have hm := hpsi ((m : ℝ) / a.V)
  have haa := ha n₁ hn₁
  have hab := ha n₂ hn₂
  have hr : ‖actualDispersionLambda a d r‖ ≤ τ d * τ r :=
    literalLambda_norm_le a h₂ h₃ _ _ _ _ d r
  have hs : ‖actualDispersionLambda a d s‖ ≤ τ d * τ s :=
    literalLambda_norm_le a h₂ h₃ _ _ _ _ d s
  simp only [squareWeight, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (1 : ℝ) * (τ d * τ r) * 1 * ((τ d * τ s) * 1) * 1 := by gcongr
    _ = _ := by ring

private def nearMajorant (a : MediumAtom) (keep : ℕ → ℕ → ℕ → ℕ → Prop)
    (q d r s n₁ n₂ m : ℕ) : ℝ :=
  if nearCenter a keep (q*d) n₁ n₂ m then
    τ d^2 * (if r ∣ nearShift a (n₁*m) then τ r else 0) *
      (if s ∣ nearShift a (n₂*m) then τ s else 0)
  else 0

private theorem nearMajorant_nonneg (a : MediumAtom) (keep : ℕ → ℕ → ℕ → ℕ → Prop)
    (q d r s n₁ n₂ m : ℕ) : 0 ≤ nearMajorant a keep q d r s n₁ n₂ m := by
  unfold nearMajorant
  split_ifs <;> positivity

private theorem near_summand_le (a : MediumAtom)
    (gate : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (keep : ℕ → ℕ → ℕ → ℕ → Prop)
    (hgate : ∀ ell r s n₁ n₂ m, gate ell r s n₁ n₂ m →
      squareDeletedPair a ell r s n₁ n₂ m ∧ keep ell n₁ n₂ m)
    (q d r s n₁ n₂ m : ℕ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (psi : ℝ → ℝ) (hpsi : ∀ t, |psi t| ≤ 1)
    (hq : q ∈ primitiveSmoothMajorantCarrier a) (hn₁ : n₁ ∈ a.alphaCarrier)
    (hn₂ : n₂ ∈ a.alphaCarrier) :
    ‖squareWeight a q d r s n₁ n₂ psi *
      (if gate (q*d) r s n₁ n₂ m
        then (psi ((m : ℝ) / a.V) : ℂ) else 0)‖ ≤ nearMajorant a keep q d r s n₁ n₂ m := by
  by_cases hkeep : gate (q*d) r s n₁ n₂ m
  · rw [if_pos hkeep]
    by_cases hr : actualDispersionLambda a d r = 0
    · rw [show squareWeight a q d r s n₁ n₂ psi = 0 by simp [squareWeight, hr],
        zero_mul, norm_zero]
      exact nearMajorant_nonneg ..
    have hqres : q.Coprime a.residue.natAbs := (mem_filter.mp hq).2
    have hdr : (d*r).Coprime a.residue.natAbs :=
      mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hr
    have hres : (q*d).Coprime a.residue.natAbs :=
      hqres.mul_left (hdr.of_dvd_left (dvd_mul_right d r))
    obtain ⟨hpair, hwindow⟩ := hgate _ _ _ _ _ _ hkeep
    have hn := square_primitive_pair_common_class hres ⟨hpair.1.1, hpair.2.1⟩
    have hW₁ := near_shift_dvd hpair.1.1
    have hW₂ := near_shift_dvd hpair.2.1
    have hc : nearCenter a keep (q*d) n₁ n₂ m :=
      ⟨near_shift_ne_zero hpair.1, near_shift_ne_zero hpair.2,
        (dvd_mul_right _ _).trans hW₁, (dvd_mul_right _ _).trans hW₂,
        hn, hwindow⟩
    have hrd : r ∣ nearShift a (n₁*m) := (dvd_mul_left _ _).trans hW₁
    have hsd : s ∣ nearShift a (n₂*m) := (dvd_mul_left _ _).trans hW₂
    rw [nearMajorant, if_pos hc, if_pos hrd, if_pos hsd]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, h₂, h₃⟩ := hAdm
    exact near_weight_norm_le a q d r s n₁ n₂ m psi hpsi ha hn₁ hn₂
      (fun _ hv => (h₂ _ hv).1) (fun _ hv => (h₃ _ hv).1)
  · rw [if_neg hkeep, mul_zero, norm_zero]
    exact nearMajorant_nonneg ..

private theorem near_reindex_rough (R A M : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ r ∈ R, ∑ s ∈ R, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ M, F r s n₁ n₂ m) =
      ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ M, ∑ r ∈ R, ∑ s ∈ R, F r s n₁ n₂ m := by
  calc
    _ = ∑ rs ∈ R ×ˢ R, ∑ nm ∈ A ×ˢ (A ×ˢ M),
        F rs.1 rs.2 nm.1 nm.2.1 nm.2.2 := by simp only [sum_product]
    _ = ∑ nm ∈ A ×ˢ (A ×ˢ M), ∑ rs ∈ R ×ˢ R,
        F rs.1 rs.2 nm.1 nm.2.1 nm.2.2 := sum_comm
    _ = _ := by simp only [sum_product]

private theorem near_rough_fold (a : MediumAtom) (keep : ℕ → ℕ → ℕ → ℕ → Prop)
    (R : Finset ℕ) (q d n₁ n₂ m : ℕ) :
    (∑ r ∈ R, ∑ s ∈ R, nearMajorant a keep q d r s n₁ n₂ m) ≤
      if nearCenter a keep (q*d) n₁ n₂ m then
        τ d ^ 2 * (τ (nearShift a (n₁*m)) ^ 2 * τ (nearShift a (n₂*m)) ^ 2)
      else 0 := by
  by_cases hc : nearCenter a keep (q*d) n₁ n₂ m
  · simp only [nearMajorant, if_pos hc, ← mul_sum, ← sum_mul]
    have hl := near_divisor_sum R hc.1 1
    have hr := near_divisor_sum R hc.2.1 1
    simp only [pow_one, Nat.reduceAdd] at hl hr
    calc
      _ = τ d ^ 2 * ((∑ r ∈ R, if r ∣ nearShift a (n₁*m) then τ r else 0) *
          (∑ s ∈ R, if s ∣ nearShift a (n₂*m) then τ s else 0)) := by ring
      _ ≤ _ := by gcongr
  · simp [nearMajorant, hc]

/-- The two deleted products in a symmetric physical rejection can be
charged to a single shifted product and the other alpha's residue class. -/
theorem actualDyadicSquareSum_norm_le_shiftedEnergy
    (a : MediumAtom) (j k : ℕ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (psi : ℝ → ℝ) (hpsi : ∀ t, |psi t| ≤ 1)
    (gate : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (keep : ℕ → ℕ → ℕ → ℕ → Prop)
    (hgate : ∀ ell r s n₁ n₂ m, gate ell r s n₁ n₂ m →
      squareDeletedPair a ell r s n₁ n₂ m ∧ keep ell n₁ n₂ m)
    (hsym : ∀ ell n₁ n₂ m, keep ell n₁ n₂ m ↔ keep ell n₂ n₁ m) :
    ‖actualDyadicSquareSum a j k psi gate‖ ≤
      2 * ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
        ∑ n₁ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
          let W := (a.residue - ((n₁*m : ℕ) : ℤ)).natAbs
          if W ≠ 0 ∧ q*d ∣ W then
            (d.divisors.card : ℝ)^2 * (W.divisors.card : ℝ)^4 *
              ((a.alphaCarrier.filter
                (fun n₂ => Nat.ModEq (q*d) n₁ n₂ ∧ keep (q*d) n₁ n₂ m)).card : ℝ)
          else 0 := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let A := a.alphaCarrier
  let S := smoothMajorantCarrier a.V
  let P (q d n₁ n₂ m : ℕ) :=
    if nearCenter a keep (q*d) n₁ n₂ m then
      τ d ^ 2 * (τ (nearShift a (n₁*m)) ^ 2 * τ (nearShift a (n₂*m)) ^ 2)
    else 0
  let G (q d n₁ n₂ m : ℕ) :=
    if nearCenter a keep (q*d) n₁ n₂ m then τ d ^ 2 * τ (nearShift a (n₁*m)) ^ 4 else 0
  let H (q d n₁ m : ℕ) :=
    if nearShift a (n₁*m) ≠ 0 ∧ q*d ∣ nearShift a (n₁*m) then
      τ d^2 * τ (nearShift a (n₁*m))^4 *
        ((A.filter (fun n₂ => Nat.ModEq (q*d) n₁ n₂ ∧ keep (q*d) n₁ n₂ m)).card : ℝ)
    else 0
  have hpair (q d n₁ n₂ m : ℕ) : P q d n₁ n₂ m ≤ G q d n₁ n₂ m + G q d n₂ n₁ m := by
    have hh := near_center_comm a keep hsym (q*d) n₁ n₂ m
    by_cases hc : nearCenter a keep (q*d) n₁ n₂ m
    · simp only [P, G, if_pos hc, if_pos (hh.mp hc)]
      have h : τ (nearShift a (n₁*m))^2 * τ (nearShift a (n₂*m))^2 ≤
          τ (nearShift a (n₁*m))^4 + τ (nearShift a (n₂*m))^4 := by
        nlinarith [sq_nonneg (τ (nearShift a (n₁*m))^2 - τ (nearShift a (n₂*m))^2),
          mul_nonneg (sq_nonneg (τ (nearShift a (n₁*m)))) (sq_nonneg (τ (nearShift a (n₂*m))))]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    · simp only [P, G, if_neg hc, if_neg (fun h => hc (hh.mpr h)), add_zero, le_refl]
  have hflip :
      (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ S, G q d n₂ n₁ m) =
      ∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ S, G q d n₁ n₂ m := by
    refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => ?_
    exact sum_comm
  have hone (q d n₁ m : ℕ) : (∑ n₂ ∈ A, G q d n₁ n₂ m) ≤ H q d n₁ m := by
    by_cases hW : nearShift a (n₁*m) ≠ 0 ∧ q*d ∣ nearShift a (n₁*m)
    · simp only [H, if_pos hW]
      calc
        _ ≤ ∑ n₂ ∈ A, if Nat.ModEq (q*d) n₁ n₂ ∧ keep (q*d) n₁ n₂ m then
            τ d^2 * τ (nearShift a (n₁*m))^4 else 0 := by
          apply sum_le_sum
          intro n₂ _
          by_cases hc : nearCenter a keep (q*d) n₁ n₂ m
          · simp only [G, if_pos hc, if_pos hc.2.2.2.2, le_refl]
          · simp only [G, if_neg hc]
            split_ifs <;> positivity
        _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    · simp only [H, if_neg hW]
      apply le_of_eq
      apply sum_eq_zero
      intro n₂ _
      exact if_neg (fun hc : nearCenter a keep (q*d) n₁ n₂ m => hW ⟨hc.1, hc.2.2.1⟩)
  have hmove :
      (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ S, G q d n₁ n₂ m) =
      ∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ m ∈ S, ∑ n₂ ∈ A, G q d n₁ n₂ m := by
    refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => sum_congr rfl fun n₁ _ => ?_
    exact sum_comm
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ S,
        nearMajorant a keep q d r s n₁ n₂ m := by
      unfold actualDyadicSquareSum
      simp only [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ hn₂ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun m _ =>
        near_summand_le a gate keep hgate q d r s n₁ n₂ m hAdm psi hpsi hq hn₁ hn₂)
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ S, P q d n₁ n₂ m := by
      refine sum_le_sum fun q _ => sum_le_sum fun d _ => ?_
      rw [near_reindex_rough R A S]
      exact sum_le_sum fun n₁ _ => sum_le_sum fun n₂ _ => sum_le_sum fun m _ =>
        near_rough_fold a keep R q d n₁ n₂ m
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ n₂ ∈ A, ∑ m ∈ S,
        (G q d n₁ n₂ m + G q d n₂ n₁ m) :=
      sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun n₁ _ =>
        sum_le_sum fun n₂ _ => sum_le_sum fun m _ => hpair q d n₁ n₂ m
    _ = 2 * (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ m ∈ S, ∑ n₂ ∈ A, G q d n₁ n₂ m) := by
      simp only [sum_add_distrib, hflip, hmove, two_mul]
    _ ≤ 2 * (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ A, ∑ m ∈ S, H q d n₁ m) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun n₁ _ =>
          sum_le_sum fun m _ => hone q d n₁ m) (by norm_num)
    _ = _ := rfl

private theorem near_qd_charge (Q D : Finset ℕ) (L : ℝ) (hL : 0 ≤ L) (W : ℕ) :
    (∑ q ∈ Q, ∑ d ∈ D, if W ≠ 0 ∧ q ∣ W ∧ d ∣ W then L * τ d^2 * τ W^4 else 0) ≤
      L * τ W^8 := by
  by_cases hW : W = 0
  · simp only [hW, ne_self_iff_false, false_and, if_false, sum_const_zero]
    positivity
  · have hQ := near_divisor_sum Q hW 0
    have hD := near_divisor_sum D hW 2
    simp only [pow_zero, Nat.reduceAdd, pow_one] at hQ
    simp only [Nat.reduceAdd] at hD
    have hsep (q d : ℕ) :
        (if W ≠ 0 ∧ q ∣ W ∧ d ∣ W then L * τ d^2 * τ W^4 else 0) =
          (if q ∣ W then (1 : ℝ) else 0) *
            (if d ∣ W then τ d^2 else 0) * (L * τ W^4) := by
      by_cases hq : q ∣ W <;> by_cases hd : d ∣ W <;> simp [hW, hq, hd]
      ring
    simp only [hsep]
    calc
      _ = (∑ q ∈ Q, if q ∣ W then (1 : ℝ) else 0) *
          (∑ d ∈ D, if d ∣ W then τ d^2 else 0) * (L * τ W^4) := by
        symm
        rw [sum_mul, sum_mul]
        apply sum_congr rfl
        intro q _
        rw [mul_sum, sum_mul]
      _ ≤ τ W * τ W^3 * (L * τ W^4) := by
        have hD0 : 0 ≤ ∑ d ∈ D, if d ∣ W then τ d^2 else 0 :=
          sum_nonneg fun d _ => by split_ifs <;> positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hQ hD hD0 (Nat.cast_nonneg _))
          (mul_nonneg hL (pow_nonneg (Nat.cast_nonneg _) _))
      _ = _ := by ring

/-- The close-pair unit term and short-interval term have exactly one
common progression factor. Their shared coefficient is a single mixed
shifted divisor moment on the actual product window. -/
theorem actualDyadicSquareNear_norm_le_offDiagonalMoment (a : MediumAtom) (j k : ℕ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (psi : ℝ → ℝ) (hpsi : ∀ t, |psi t| ≤ 1) (T : ℝ) (hT : 0 ≤ T) :
    ‖actualDyadicSquareNear a j k psi T‖ ≤
      2 * (4*T/(a.Q1*(2 : ℝ)^j)+1) *
        ∑ v ∈ (Ioc 0 ⌊5*a.scale⌋₊).filter (fun v : ℕ => (v : ℤ) ≠ a.residue),
          (v.divisors.card : ℝ) * ((a.residue - (v : ℤ)).natAbs.divisors.card : ℝ)^8 := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let A := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let Y := a.Q1*(2 : ℝ)^j
  let L := 4*T/Y+1
  have hQ₁ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hClass (q d n₁ : ℕ) (hq : q ∈ Q) (hd : d ∈ D) :
      ((A.filter (fun n₂ => Nat.ModEq (q*d) n₁ n₂ ∧ nearBad T n₁ n₂)).card : ℝ) ≤ L := by
    have hqd : 0 < q*d :=
      Nat.mul_pos (smoothMajorantCarrier_pos hQ₁ (mem_filter.mp hq).1) (dyadicCarrier_pos hd)
    have hsub : A.filter (fun n₂ => Nat.ModEq (q*d) n₁ n₂ ∧ nearBad T n₁ n₂) ⊆
        A.filter (fun n₂ => Nat.ModEq (q*d) n₁ n₂ ∧ |(n₂ : ℝ)-(n₁ : ℝ)| ≤ T) := by
      intro n₂ hn
      obtain ⟨hn, hm, ht⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hn, hm, ht.le⟩
    have h1 := (Nat.cast_le.mpr (card_le_card hsub)).trans (close_fibre_card A (q*d) n₁ hqd T hT)
    have hYhalf := (smoothMajorant_dyadic_product_bounds hQ₁ (mem_filter.mp hq).1 hd).1
    change Y/2 ≤ ((q*d : ℕ) : ℝ) at hYhalf
    have hqdR : 0 < ((q*d : ℕ) : ℝ) := by exact_mod_cast hqd
    refine h1.trans (add_le_add ?_ le_rfl)
    apply (div_le_div_iff₀ hqdR hY).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hYhalf hT]
  let F (q d n m : ℕ) :=
    let W := nearShift a (n*m)
    if W ≠ 0 ∧ q ∣ W ∧ d ∣ W then L * τ d^2 * τ W^4 else 0
  have hshift : (∑ n ∈ A, ∑ m ∈ M, τ (nearShift a (n*m))^8) ≤
      ∑ v ∈ (Ioc 0 ⌊5*a.scale⌋₊).filter (fun v : ℕ => (v : ℤ) ≠ a.residue),
        τ v * τ (nearShift a v)^8 := by
    have hh := rejected_product_pair_sum_le a hAdm.1 hAdm.2.1 1
    simp only [one_dvd, if_true, filter_true] at hh
    refine hh.trans_eq ?_
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : (v : ℤ) = a.residue
    · have h0 : nearShift a v = 0 := by simp [hv]
      simp [hv, h0]
    · simp [hv]
  have hh := actualDyadicSquareSum_norm_le_shiftedEnergy a j k hAdm psi hpsi
    (squareNearGate a T) (fun _ n₁ n₂ _ => nearBad T n₁ n₂)
      (fun _ _ _ _ _ _ h => ⟨h.1, h.2.2.2⟩)
      (fun _ n₁ n₂ _ => by simp only [nearBad, abs_sub_comm])
  unfold actualDyadicSquareNear
  refine hh.trans ?_
  calc
    _ ≤ 2 * ∑ q ∈ Q, ∑ d ∈ D, ∑ n ∈ A, ∑ m ∈ M, F q d n m := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun n _ =>
        sum_le_sum fun m _ => ?_
      let W := nearShift a (n*m)
      by_cases hW : W ≠ 0 ∧ q*d ∣ W
      · have hW' : W ≠ 0 ∧ q ∣ W ∧ d ∣ W :=
          ⟨hW.1, (dvd_mul_right q d).trans hW.2, (dvd_mul_left d q).trans hW.2⟩
        change (if W ≠ 0 ∧ q*d ∣ W then τ d^2 * τ W^4 *
          ((A.filter (fun n₂ => Nat.ModEq (q*d) n n₂ ∧ nearBad T n n₂)).card : ℝ) else 0) ≤
          if W ≠ 0 ∧ q ∣ W ∧ d ∣ W then L * τ d^2 * τ W^4 else 0
        rw [if_pos hW, if_pos hW']
        exact (mul_le_mul_of_nonneg_left (hClass q d n hq hd) (by positivity)).trans_eq (by ring)
      · change (if W ≠ 0 ∧ q*d ∣ W then _ else (0 : ℝ)) ≤ F q d n m
        rw [if_neg hW]
        dsimp only [F]
        split_ifs <;> positivity
    _ = 2 * ∑ n ∈ A, ∑ m ∈ M, ∑ q ∈ Q, ∑ d ∈ D, F q d n m := by
      congr 1
      calc
        _ = ∑ qd ∈ Q ×ˢ D, ∑ nm ∈ A ×ˢ M, F qd.1 qd.2 nm.1 nm.2 := by
          simp only [sum_product]
        _ = ∑ nm ∈ A ×ˢ M, ∑ qd ∈ Q ×ˢ D, F qd.1 qd.2 nm.1 nm.2 := sum_comm
        _ = _ := by simp only [sum_product]
    _ ≤ 2 * ∑ n ∈ A, ∑ m ∈ M, L * τ (nearShift a (n*m))^8 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => sum_le_sum fun m _ =>
        near_qd_charge Q D L hL (nearShift a (n*m))) (by norm_num)
    _ = (2*L) * ∑ n ∈ A, ∑ m ∈ M, τ (nearShift a (n*m))^8 := by
      simp only [← mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hshift (by positivity)

/-- The manuscript's logarithmic close-pair payment on the actual S3'
carriers. The separation exponent is chosen before any medium atom. -/
theorem exists_actualDyadicSquareNear_fixedCutoff_log_saving
    (kappa : ℝ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ (B : ℕ) (sigma c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale → ∀ j k sep : ℕ, E+A ≤ sep →
        ‖actualDyadicSquareNear a j k GevreyCutoff.cutoff
          (a.U / (Real.log a.scale)^sep)‖ ≤
          (8*C) * a.V*a.U^2/(a.Q1*(2 : ℝ)^j*(Real.log a.scale)^A) +
            (2*C) * a.scale * (Real.log a.scale)^E := by
  obtain ⟨C, hC, E, h⟩ := eventually_mixedShiftedDivisorMoment_offDiagonal_le (1+kappa) 8
  obtain ⟨xF, hF⟩ := eventually_atTop.mp h
  refine ⟨C, hC, E, max 2 xF, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro B sigma c0 a hAdm hx j k sep hsep
  let x := a.scale
  let l := Real.log x
  let Y := a.Q1*(2 : ℝ)^j
  have hU : 1 ≤ a.U := hAdm.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxF : xF ≤ x := (le_max_right _ _).trans hx
  have hl : 0 < l := Real.log_pos (by linarith)
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hT : 0 ≤ a.U/l^sep := by positivity
  have hlog : Real.exp 1 < l := by
    simpa only [l, x, Real.log_exp] using
      Real.log_lt_log (Real.exp_pos _) hAdm.2.2.2.2.2.1
  have hl1 : 1 ≤ l := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hlog.le
  have hTime : a.U/l^sep ≤ a.U/l^(E+A) :=
    div_le_div_of_nonneg_left (zero_le_one.trans hU) (pow_pos hl _)
      (pow_le_pow_right₀ hl1 hsep)
  have hpsi (t : ℝ) : |GevreyCutoff.cutoff t| ≤ 1 := by
    obtain ⟨h0, h1⟩ := GevreyCutoff.cutoff_mem_Icc t
    rwa [abs_of_nonneg h0]
  have hMoment := hF x hxF a.residue hAdm.2.2.2.2.2.2.2.1
  refine (actualDyadicSquareNear_norm_le_offDiagonalMoment a j k hAdm
    GevreyCutoff.cutoff hpsi (a.U/l^sep) hT).trans ?_
  calc
    _ ≤ 2*(4*(a.U/l^sep)/Y+1)*(C*x*l^E) :=
      mul_le_mul_of_nonneg_left hMoment (by positivity)
    _ ≤ 2*(4*(a.U/l^(E+A))/Y+1)*(C*x*l^E) := by gcongr
    _ = _ := by
      change 2*(4*(a.U/l^(E+A))/Y+1)*(C*(a.U*a.V)*l^E) =
        (8*C)*a.V*a.U^2/(Y*l^A) + (2*C)*(a.U*a.V)*l^E
      rw [pow_add]
      field_simp [hY.ne', hl.ne']
      ring

/-- The same S3' rejection with its unit term absorbed by the original
occupied block margin. Every larger separation exponent is permitted. -/
theorem exists_actualDyadicSquareNear_fixedCutoff_pure_log_saving
    (sigma kappa : ℝ) (hsigma : 0 < sigma) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ sep₀ : ℕ, ∃ x0 : ℝ, 1 < x0 ∧
      ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale → ∀ j k sep : ℕ, sep₀ ≤ sep →
        ‖actualDyadicSquareNear a j k GevreyCutoff.cutoff
          (a.U / (Real.log a.scale)^sep)‖ ≤
          C * a.V*a.U^2/(a.Q1*(2 : ℝ)^j*(Real.log a.scale)^A) := by
  obtain ⟨C, hC, E, xN, hN, hn⟩ := exists_actualDyadicSquareNear_fixedCutoff_log_saving kappa A
  let delta := sigma / 2
  have hδ : 0 < delta := half_pos hsigma
  have hsmall : (fun x : ℝ => (Real.log x)^(E+A)) =o[atTop] (fun x => x^delta) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop ((E+A : ℕ) : ℝ) hδ
  obtain ⟨xF, hF⟩ := eventually_atTop.mp ((hsmall.bound (by norm_num : (0:ℝ)<1)).and
    (eventually_e1SplitScale_reserve hsigma))
  refine ⟨10*C, by positivity, E+A, max xN xF, hN.trans_le (le_max_left _ _), ?_⟩
  intro B c0 a hAdm hx j k sep hsep
  let x := a.scale
  let l := Real.log x
  let Y := a.Q1*(2 : ℝ)^j
  have hxN : xN ≤ x := (le_max_left _ _).trans hx
  have hxF : xF ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := hN.trans_le hxN
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hl : 0 < l := Real.log_pos hx1
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · have hsmall' : l^(E+A) ≤ x^delta := by
      have hh := (hF x hxF).1
      change ‖l^(E+A)‖ ≤ (1 : ℝ)*‖x^delta‖ at hh
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hh
    have hD : (2 : ℝ)^j ≤ x^delta :=
      (actualBlock_scale_bounds a _ _ j k hAdm.2.2.2.1 hAdm.2.2.2.2.1 hOcc).1.trans
        (hF x hxF).2.1
    have hQmargin : a.Q1 < a.U*x^(-sigma) := hAdm.2.2.2.2.2.2.2.2.1
    have hYmargin : Y ≤ a.U*x^(-delta) := by
      calc
        _ ≤ (a.U*x^(-sigma))*x^delta :=
          mul_le_mul hQmargin.le hD (by positivity) (by positivity)
        _ = a.U*x^(-sigma+delta) := by rw [Real.rpow_add hx0]; ring
        _ = _ := by
          have h : -sigma+delta = -delta := by dsimp only [delta]; ring
          rw [h]
    have hYU : Y*l^(E+A) ≤ a.U := by
      calc
        _ ≤ (a.U*x^(-delta))*x^delta :=
          mul_le_mul hYmargin hsmall' (by positivity) (by positivity)
        _ = a.U * x^(-delta + delta) := by rw [Real.rpow_add hx0]; ring
        _ = _ := by rw [neg_add_cancel, Real.rpow_zero, mul_one]
    have hunit : x*l^E ≤ a.V*a.U^2/(Y*l^A) := by
      apply (le_div_iff₀ (mul_pos hY (pow_pos hl _))).mpr
      calc
        _ = x*(Y*l^(E+A)) := by rw [pow_add]; ring
        _ ≤ x*a.U := mul_le_mul_of_nonneg_left hYU hx0.le
        _ = _ := by change (a.U*a.V)*a.U = _; ring
    refine (hn B sigma c0 a hAdm hxN j k sep hsep).trans ?_
    calc
      _ ≤ (8*C)*a.V*a.U^2/(Y*l^A) + (2*C)*(a.V*a.U^2/(Y*l^A)) :=
        add_le_add le_rfl (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hunit (by positivity : 0≤2*C))
      _ = _ := by ring
  · have hzero (d r : ℕ) (hd : d ∈ dyadicCarrier j) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := by
      by_contra hnonzero
      exact hOcc ⟨d, hd, r, hr, hnonzero⟩
    have hsum : actualDyadicSquareNear a j k GevreyCutoff.cutoff (a.U/l^sep) = 0 := by
      unfold actualDyadicSquareNear actualDyadicSquareSum
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr => ?_
      simp only [squareWeight, hzero d r hd hr, mul_zero, zero_mul, sum_const_zero]
    rw [hsum, norm_zero]
    positivity

end
end ImbalancedChen.Part3.M001
