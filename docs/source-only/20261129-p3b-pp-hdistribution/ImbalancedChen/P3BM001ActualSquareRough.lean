import ImbalancedChen.P3BM001ActualSquareRoughGate
import ImbalancedChen.P3BM001ActualSquareRoughInner
import ImbalancedChen.P3BM001ActualSquareRoughOutside
import Batteries.Tactic.OpenPrivate

/-!
# The actual physical rough-modulus deletion in S3'

An active right rough prime either occurs in the common modulus, giving
a shifted square, or gives the strengthened common alpha progression.
The signed original term is bounded by the two exact shifted energies.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

open private near_shift_dvd from ImbalancedChen.P3BM001ActualSquareNear
open private roughInner_product_mem from ImbalancedChen.P3BM001ActualSquareRoughInner

/-- The original signed rough-modulus rejection, with both exact
products still deleted. -/
def actualSquareRoughRejected (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℂ :=
  actualDyadicSquareSum a j k psi (fun ell r s n₁ n₂ m =>
    squareDeletedPair a ell r s n₁ n₂ m ∧ ¬ (ell*r).Coprime s)

private theorem roughRejection_filter_card_le (S : Finset ℕ) {P P₁ P₂ : ℕ → Prop}
    {d : DecidablePred P} {d₁ : DecidablePred P₁} {d₂ : DecidablePred P₂}
    (h : ∀ n, P n → P₁ n ∨ P₂ n) :
    (@Finset.filter ℕ P d S).card ≤
      (@Finset.filter ℕ P₁ d₁ S).card + (@Finset.filter ℕ P₂ d₂ S).card := by
  let _ : DecidablePred P := d
  let _ : DecidablePred P₁ := d₁
  let _ : DecidablePred P₂ := d₂
  calc
    _ ≤ ((S.filter P₁) ∪ (S.filter P₂)).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnS, hnP⟩ := mem_filter.mp hn
      exact mem_union.mpr ((h n hnP).imp
        (fun hp => mem_filter.mpr ⟨hnS,hp⟩) (fun hp => mem_filter.mpr ⟨hnS,hp⟩))
    _ ≤ _ := card_union_le _ _

/-- The two actual physical rough branches bound the original signed
deletion by the sum of their shifted energies. -/
theorem actualSquareRoughRejected_norm_le_energies
    (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hpsi : ∀ t, |psi t| ≤ 1) :
    ‖actualSquareRoughRejected a j k psi‖ ≤
      2*(squareRoughInside_shiftedEnergy a j + squareRoughOutside_shiftedEnergy a j) := by
  let gate (ell r s n₁ n₂ m : ℕ) :=
    squareDeletedPair a ell r s n₁ n₂ m ∧ ¬ (ell*r).Coprime s
  let active (ell r s n₁ n₂ m : ℕ) :=
    gate ell r s n₁ n₂ m ∧ n₂ ∈ a.alphaCarrier ∧ m ∈ smoothMajorantCarrier a.V ∧
      ∃ q ∈ primitiveSmoothMajorantCarrier a,
        ∃ d ∈ dyadicCarrier j, ell = q*d ∧
          actualDispersionLambda a d r ≠ 0 ∧ actualDispersionLambda a d s ≠ 0
  let keep (ell n₁ n₂ m : ℕ) :=
    squareRoughInsideKeep a j ell n₁ n₂ m ∨ squareRoughOutsideKeep a ell n₁ n₂ m
  have hstrong : actualSquareRoughRejected a j k psi = actualDyadicSquareSum a j k psi active := by
    unfold actualSquareRoughRejected actualDyadicSquareSum
    refine sum_congr rfl fun q hq => sum_congr rfl fun d hd => sum_congr rfl fun r _ =>
      sum_congr rfl fun s _ => sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ hn₂ => ?_
    by_cases hr : actualDispersionLambda a d r = 0
    · simp only [squareWeight, hr, mul_zero, zero_mul]
    by_cases hs : actualDispersionLambda a d s = 0
    · simp only [squareWeight, hs, zero_mul, star_zero, mul_zero]
    apply congrArg (squareWeight a q d r s n₁ n₂ psi * ·)
    refine sum_congr rfl fun m hm => ?_
    by_cases h : gate (q*d) r s n₁ n₂ m
    · have hh : active (q*d) r s n₁ n₂ m := ⟨h,hn₂,hm,q,hq,d,hd,rfl,hr,hs⟩
      rw [if_pos hh]
      exact if_pos (show squareDeletedPair a (q*d) r s n₁ n₂ m ∧ ¬(q*d*r).Coprime s from h)
    · have hh : ¬ active (q*d) r s n₁ n₂ m := fun H => h H.1
      rw [if_neg hh]
      exact if_neg (show ¬(squareDeletedPair a (q*d) r s n₁ n₂ m ∧ ¬(q*d*r).Coprime s) from h)
  have hgate (ell r s n₁ n₂ m : ℕ) (h : active ell r s n₁ n₂ m) :
      squareDeletedPair a ell r s n₁ n₂ m ∧ keep ell n₁ n₂ m := by
    obtain ⟨⟨hpair,hbad⟩,hn₂,hm,q,hq,d,hd,rfl,hr,hs⟩ := h
    obtain ⟨p,hp,hpz,hps,hcases⟩ :=
      actualSquareRoughGate_prime_witness hAdm hq hr hs hpair hbad
    have hdiv₁ := near_shift_dvd hpair.1.1
    have hdiv₂ := near_shift_dvd hpair.2.1
    refine ⟨hpair, ?_⟩
    rcases hcases with ⟨hpell, hsquare⟩ | ⟨_,hpr,hclass⟩
    · have hQ := hAdm.2.2.1
      have hq' := (mem_filter.mp hq).1
      have hell := Nat.mul_pos (smoothMajorantCarrier_pos hQ hq') (dyadicCarrier_pos hd)
      have hpellle : (p : ℝ) ≤ ((q*d : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hell hpell
      have hellcap : ((q*d : ℕ) : ℝ) ≤ 5*(a.Q1*(2:ℝ)^j) := by
        rw [Nat.cast_mul]
        calc
          _ ≤ (5*a.Q1/2)*(2:ℝ)^(j+1) := mul_le_mul
            (smoothMajorantCarrier_bounds hQ hq').2 (dyadicCarrier_real_bounds hd).2.le
            (Nat.cast_nonneg _) (by positivity)
          _ = _ := by rw [pow_succ]; ring
      have hv := mem_Ioc.mp (roughInner_product_mem a hAdm.1 hAdm.2.1 hn₂ hm)
      have he : n₂*m ∈ squareRoughInsideEvents a j :=
        mem_squareShiftExceptions.mpr
          ⟨Nat.succ_le_of_lt hv.1,hv.2,p,Nat.ceil_le.mpr hpz.le,Nat.le_floor (hpellle.trans hellcap),hsquare⟩
      exact Or.inl
        ⟨⟨Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hpair.1.2.symm), (dvd_mul_right _ _).trans hdiv₁⟩,
         ⟨Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hpair.2.2.symm), (dvd_mul_right _ _).trans hdiv₂⟩,
         Or.inr he⟩
    · exact Or.inr
        ⟨p,hp,hpz,
          (dvd_mul_left p (q*d)).trans ((Nat.mul_dvd_mul_left (q*d) hpr).trans hdiv₁),
          (dvd_mul_left p (q*d)).trans ((Nat.mul_dvd_mul_left (q*d) hps).trans hdiv₂),
          hclass⟩
  have hsym (ell n₁ n₂ m : ℕ) : keep ell n₁ n₂ m ↔ keep ell n₂ n₁ m :=
    or_congr (squareRoughInsideKeep_comm a j ell n₁ n₂ m)
      (squareRoughOutsideKeep_comm a ell n₁ n₂ m)
  rw [hstrong]
  refine (actualDyadicSquareSum_norm_le_shiftedEnergy a j k hAdm psi hpsi active keep hgate hsym).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold squareRoughInside_shiftedEnergy squareRoughOutside_shiftedEnergy
  simp only [← sum_add_distrib]
  refine sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun n _ =>
    sum_le_sum fun m _ => ?_
  by_cases hW : (a.residue - ((n*m : ℕ) : ℤ)).natAbs ≠ 0 ∧
      q*d ∣ (a.residue - ((n*m : ℕ) : ℤ)).natAbs
  · simp only [if_pos hW, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply roughRejection_filter_card_le
    intro n₂ h
    exact h.2.imp (fun hi => ⟨h.1,hi⟩) (fun ho => ⟨h.1,ho⟩)
  · simp only [if_neg hW, add_zero, le_refl]

/-- Uniform logarithmic payment of the original rough-modulus deletion
at the actual fixed Gevrey cutoff. -/
theorem exists_actualSquareRoughRejected_fixedCutoff_log_saving
    (sigma kappa : ℝ) (hsigma : 0 < sigma) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
      a.scale = x → MediumAdmissible B sigma kappa c0 a →
      ∀ j k : ℕ,
        ‖actualSquareRoughRejected a j k GevreyCutoff.cutoff‖ ≤
          C*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log x)^A) := by
  obtain ⟨C₁,hC₁,hInner⟩ := exists_squareRoughInside_shiftedEnergy_log_saving sigma kappa hsigma A
  obtain ⟨C₂,hC₂,hOutside⟩ := exists_squareRoughOutside_shiftedEnergy_log_saving sigma kappa hsigma A
  refine ⟨2*(C₁+C₂), by positivity, ?_⟩
  filter_upwards [hInner,hOutside,eventually_ge_atTop (2:ℝ)] with x hIn hOut hx
  intro B c0 a hax hAdm j k
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0
  · have hpsi (t : ℝ) : |GevreyCutoff.cutoff t| ≤ 1 := by
      have ht := GevreyCutoff.cutoff_mem_Icc t
      simpa only [abs_of_nonneg ht.1] using ht.2
    refine (actualSquareRoughRejected_norm_le_energies a j k _ hAdm hpsi).trans ?_
    calc
      _ ≤ 2*(C₁*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log x)^A) +
            C₂*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log x)^A)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hIn B c0 a hax hAdm j k hOcc)
          (hOut B c0 a hax hAdm j k hOcc)) (by norm_num)
      _ = _ := by ring
  · have hz (d : ℕ) (hd : d ∈ dyadicCarrier j) (r : ℕ) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := not_not.mp (fun h => hOcc ⟨d,hd,r,hr,h⟩)
    have hzero : actualSquareRoughRejected a j k GevreyCutoff.cutoff = 0 := by
      unfold actualSquareRoughRejected actualDyadicSquareSum
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr => ?_
      simp only [squareWeight, hz d hd r hr, mul_zero, zero_mul, sum_const_zero]
    rw [hzero, norm_zero]
    have hV := hAdm.2.1
    have hQ := hAdm.2.2.1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity

end
end ImbalancedChen.Part3.M001
