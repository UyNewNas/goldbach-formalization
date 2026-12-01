import ImbalancedChen.RoughSquareException
import ImbalancedChen.TotientReciprocalBudget
import ImbalancedChen.PowerErrorBudget

/-! The explicit finite sum in the frozen manuscript's coef:collision.
The exact positive modulus carrier and inclusive prime cutoff are reused.
Euler totient supermultiplicativity handles the non-coprime quotient too. -/
namespace ImbalancedChen
noncomputable section
open scoped Classical BigOperators
open Finset

/-- All three contributions of the manuscript collision invoice.
The prime square root is not required to be coprime to its quotient. -/
theorem roughSquare_collision_invoice_nat (N D L : ℕ) (hL : 2 ≤ L) :
    (∑ q ∈ roughSquareExceptionsNat D L,
      ((N:ℝ)/(q:ℝ) + 1 + (N:ℝ)/(Nat.totient q:ℝ))) ≤
      ((D:ℝ) + 9*(N:ℝ)*(harmonic D:ℝ))/((L:ℝ)-1) := by
  let W := fun q : ℕ => (N:ℝ)/(q:ℝ) + 1 + (N:ℝ)/(Nat.totient q:ℝ)
  let P := roughSquarePrimeCarrier D L
  let I := Finset.Icc 1 D
  have hW (q : ℕ) : 0 ≤ W q := by dsimp [W]; positivity
  have hH : (∑ r ∈ I, 1/(r:ℝ)) = (harmonic D:ℝ) := by
    simp only [I,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  have hH0 : 0 ≤ (harmonic D:ℝ) := by rw [←hH]; positivity
  have hcover :
      (∑ q ∈ roughSquareExceptionsNat D L, W q) ≤
        ∑ p ∈ P, ∑ q ∈ positiveMultiplesUpTo D (p^2), W q := by
    have hEx : roughSquareExceptionsNat D L ⊆ I := by
      intro q hq
      exact Finset.mem_Icc.mpr ⟨(mem_roughSquareExceptionsNat.mp hq).1,
        (mem_roughSquareExceptionsNat.mp hq).2.1⟩
    have hEq :
        (∑ q ∈ roughSquareExceptionsNat D L, W q) =
          ∑ q ∈ I, if ∃ p : ℕ, p.Prime ∧ L≤p ∧ p^2∣q then W q else 0 := by
      rw [roughSquareExceptionsNat,Finset.sum_filter]
    rw [hEq]
    simp only [positiveMultiplesUpTo,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro q hq
    by_cases hex : ∃ p : ℕ, p.Prime ∧ L≤p ∧ p^2∣q
    · rw [if_pos hex]
      obtain ⟨p,hp,hLp,hdvd⟩ := hex
      have hq0 : 0<q := by have := (Finset.mem_Icc.mp hq).1; omega
      have hpD : p≤D := by
        have hsq := Nat.le_of_dvd hq0 hdvd
        have hpp : p ≤ p^2 := by nlinarith [hp.two_le]
        exact hpp.trans (hsq.trans (Finset.mem_Icc.mp hq).2)
      have hpm : p∈P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLp,hpD⟩,hp⟩
      have hsingle := Finset.single_le_sum
        (f := fun r : ℕ => if r^2∣q then W q else 0)
        (fun r _ => by split_ifs <;> positivity) hpm
      simpa only [if_pos hdvd] using hsingle
    · rw [if_neg hex]
      exact Finset.sum_nonneg (fun p _ => by split_ifs <;> positivity)
  have hfibre (p : ℕ) (hp : p.Prime) :
      (∑ q ∈ positiveMultiplesUpTo D (p^2), W q) ≤
        ((D:ℝ)+9*(N:ℝ)*(harmonic D:ℝ))/(p:ℝ)^2 := by
    have hd : 0 < p^2 := pow_pos hp.pos _
    let J := Finset.Icc 1 (D / p^2)
    have himage : positiveMultiplesUpTo D (p^2) =
        J.image (fun r => p^2*r) := by
      ext q
      rw [mem_positiveMultiplesUpTo,Finset.mem_image]
      constructor
      · rintro ⟨hq1,hqD,hdiv⟩
        refine ⟨q/p^2,Finset.mem_Icc.mpr ⟨?_,Nat.div_le_div_right hqD⟩,?_⟩
        · exact (Nat.le_div_iff_mul_le hd).mpr (by
            simpa only [one_mul] using Nat.le_of_dvd (by omega : 0<q) hdiv)
        · exact Nat.mul_div_cancel' hdiv
      · rintro ⟨r,hr,rfl⟩
        have hr1 := (Finset.mem_Icc.mp hr).1
        have hr2 := (Finset.mem_Icc.mp hr).2
        refine ⟨Nat.succ_le_iff.mpr (Nat.mul_pos hd (by omega)),?_,dvd_mul_right _ _⟩
        exact (Nat.mul_comm r (p^2)) ▸ (Nat.le_div_iff_mul_le hd).mp hr2
    have hJ : J ⊆ I := Finset.Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
    have hcard : (J.card:ℝ) ≤ (D:ℝ)/(p:ℝ)^2 := by
      have h := positiveMultiplesUpTo_card_cast_le D hd
      rw [himage,Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hd hab)] at h
      simpa only [Nat.cast_pow] using h
    have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    have hp0 : (0:ℝ)<p := by positivity
    have hphiP : (p:ℝ)^2/2 ≤ (Nat.totient (p^2):ℝ) := by
      rw [show (2:ℕ)=1+1 by decide,Nat.totient_prime_pow_succ hp]
      simp only [pow_one,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
      nlinarith
    have hpoint (r : ℕ) (hr : r∈J) :
        W (p^2*r) ≤
          ((N:ℝ)*(1/(r:ℝ)) + 2*(N:ℝ)*(1/(Nat.totient r:ℝ)))/(p:ℝ)^2 + 1 := by
      have hr0 : 0<r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hphir : (0:ℝ)<Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr hr0
      have hphiq : (0:ℝ)<Nat.totient (p^2*r) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hd hr0)
      have hmul : (p:ℝ)^2/2 * (Nat.totient r:ℝ) ≤ (Nat.totient (p^2*r):ℝ) :=
        (mul_le_mul_of_nonneg_right hphiP hphir.le).trans
          (by exact_mod_cast Nat.totient_super_multiplicative (p^2) r)
      have hinv : (N:ℝ)/(Nat.totient (p^2*r):ℝ) ≤
          2*(N:ℝ)*(1/(Nat.totient r:ℝ))/(p:ℝ)^2 := by
        calc
          _ ≤ (N:ℝ)/((p:ℝ)^2/2 * (Nat.totient r:ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hmul
          _ = _ := by field_simp
      dsimp [W]
      rw [Nat.cast_mul,Nat.cast_pow]
      have he : (N:ℝ)/((p:ℝ)^2*(r:ℝ)) = (N:ℝ)*(1/(r:ℝ))/(p:ℝ)^2 := by
        simp only [div_eq_mul_inv,mul_inv_rev]; ring
      rw [he,add_div]
      linarith
    rw [himage,Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd hab)]
    refine (Finset.sum_le_sum hpoint).trans ?_
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
      div_eq_mul_inv,one_mul,←Finset.sum_mul,←Finset.mul_sum]
    have hrec : (∑ r ∈ J, 1/(r:ℝ)) ≤ (harmonic D:ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hJ (fun r _ _ => by positivity)).trans hH.le
    have hphi : (∑ r ∈ J, 1/(Nat.totient r:ℝ)) ≤ 4*(harmonic D:ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hJ (fun r _ _ => by positivity)).trans
        (sum_reciprocal_totient_le_four_harmonic D)
    have hpInv : 0 ≤ ((p:ℝ)^2)⁻¹ := by positivity
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg N)) hpInv
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hphi (by positivity : 0≤2*(N:ℝ))) hpInv
    simp only [div_eq_mul_inv,one_mul] at hcard h₁ h₂
    nlinarith only [hcard,h₁,h₂]
  change (∑ q ∈ roughSquareExceptionsNat D L, W q) ≤ _
  refine hcover.trans ?_
  calc
    _ ≤ ∑ p ∈ P, ((D:ℝ)+9*(N:ℝ)*(harmonic D:ℝ))/(p:ℝ)^2 :=
      Finset.sum_le_sum (fun p hp => hfibre p (Finset.mem_filter.mp hp).2)
    _ = ((D:ℝ)+9*(N:ℝ)*(harmonic D:ℝ)) *
        ∑ p ∈ P, 1/(p:ℝ)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ ((D:ℝ)+9*(N:ℝ)*(harmonic D:ℝ)) * (1/((L:ℝ)-1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => by positivity)).trans (reciprocalSquare_Icc_tail_le D hL)
    _ = _ := by ring

/-- Real inclusive cutoff, with the same modulus carrier as the manuscript. -/
theorem roughSquare_collision_invoice (N D : ℕ) {w : ℝ} (hw : 1<w) :
    (∑ q ∈ roughSquareExceptions D w,
      ((N:ℝ)/(q:ℝ) + 1 + (N:ℝ)/(Nat.totient q:ℝ))) ≤
      ((D:ℝ)+9*(N:ℝ)*(harmonic D:ℝ))/(w-1) := by
  have hceil : 2≤Nat.ceil w := Nat.add_one_le_ceil_iff.mpr (by simpa using hw)
  rw [roughSquareExceptions_eq_nat_ceil]
  refine (roughSquare_collision_invoice_nat N D _ hceil).trans ?_
  have hH : 0 ≤ (harmonic D:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    positivity
  exact div_le_div_of_nonneg_left (by positivity) (by linarith)
    (sub_le_sub_right (Nat.le_ceil w) 1)

end
end ImbalancedChen


namespace ImbalancedChen
noncomputable section
open scoped Classical BigOperators Topology
open Filter Finset

/-- Explicit log cost at the manuscript power cutoff, uniformly over
all positive modulus caps up to the original target N. -/
theorem roughSquare_collision_invoice_power (N D : ℕ) {eta : ℝ}
    (hN : 1≤N) (hD : D≤N) (hw : 2≤(N:ℝ)^eta) :
    (∑ q ∈ roughSquareExceptions D ((N:ℝ)^eta),
      ((N:ℝ)/(q:ℝ) + 1 + (N:ℝ)/(Nat.totient q:ℝ))) ≤
      20*(N:ℝ)*(1+Real.log (N:ℝ))/(N:ℝ)^eta := by
  have hNreal : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hN
  have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg hNreal
  have hH : (harmonic D:ℝ)≤1+Real.log (N:ℝ) := by
    by_cases hzero : D=0
    · simp [hzero]
      linarith
    · have hp : (0:ℝ)<(D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
      have hd : (D:ℝ)≤(N:ℝ) := by exact_mod_cast hD
      have hh := harmonic_le_one_add_log D
      have hll := Real.log_le_log hp hd
      linarith only [hh,hll]
  have hDN : (D:ℝ)≤(N:ℝ) := by exact_mod_cast hD
  have hnum : (D:ℝ)+9*(N:ℝ)*(harmonic D:ℝ)≤10*(N:ℝ)*(1+Real.log (N:ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hH (by positivity : 0≤9*(N:ℝ))
    have hh := mul_nonneg (Nat.cast_nonneg N : 0≤(N:ℝ)) hlog
    nlinarith only [hDN,hmul,hh]
  have hw' : 0<(N:ℝ)^eta-1 := by linarith
  calc
    _ ≤ ((D:ℝ)+9*(N:ℝ)*(harmonic D:ℝ))/((N:ℝ)^eta-1) :=
      roughSquare_collision_invoice N D (by linarith)
    _ ≤ (10*(N:ℝ)*(1+Real.log (N:ℝ)))/((N:ℝ)^eta-1) :=
      div_le_div_of_nonneg_right hnum hw'.le
    _ ≤ _ := by
      apply (div_le_div_iff₀ hw' (by linarith : 0<(N:ℝ)^eta)).mpr
      have hh := mul_le_mul_of_nonneg_left
        (show (N:ℝ)^eta≤2*((N:ℝ)^eta-1) by linarith)
        (by positivity : 0≤10*(N:ℝ)*(1+Real.log (N:ℝ)))
      nlinarith only [hh]

/-- A single threshold works for every modulus cap D<=N and every fixed
requested logarithmic saving. This is the finite collision invoice,
not a proof of the full signed PP estimate. -/
theorem eventually_roughSquare_collision_invoice_logAccuracy
    {eta : ℝ} (heta : 0<eta) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, D≤N →
      (∑ q ∈ roughSquareExceptions D ((N:ℝ)^eta),
        ((N:ℝ)/(q:ℝ) + 1 + (N:ℝ)/(Nat.totient q:ℝ))) ≤
        (N:ℝ)/(Real.log (N:ℝ))^A := by
  have hg : ∀ᶠ N : ℕ in atTop, 2≤(N:ℝ)^eta :=
    ((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hlog : ∀ᶠ N : ℕ in atTop, 1≤Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (Real.log (N:ℝ))^(A+1)/(N:ℝ)^eta < 1/40 :=
    (tendsto_nat_log_pow_div_rpow (A+1) heta).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hg,hlog,hsmall,eventually_ge_atTop (2:ℕ)] with N hgN hlogN hs hN
  intro D hD
  have hl : 0<Real.log (N:ℝ) := by linarith
  have hpow : 0<(N:ℝ)^eta := by linarith
  have hnp : 0≤(N:ℝ) := by positivity
  have hsmall' := (div_lt_iff₀ hpow).mp hs
  have hpay : 40*(Real.log (N:ℝ))^(A+1)≤(N:ℝ)^eta := by linarith
  calc
    _ ≤ 20*(N:ℝ)*(1+Real.log (N:ℝ))/(N:ℝ)^eta :=
      roughSquare_collision_invoice_power N D (by omega) hD hgN
    _ ≤ 40*(N:ℝ)*Real.log (N:ℝ)/(N:ℝ)^eta := by
      apply div_le_div_of_nonneg_right _ hpow.le
      nlinarith only [mul_le_mul_of_nonneg_left (show 1+Real.log (N:ℝ)≤2*Real.log (N:ℝ) by linarith)
        (by positivity : 0≤20*(N:ℝ))]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hpow (pow_pos hl _)).mpr
      rw [show 40*(N:ℝ)*Real.log (N:ℝ)*Real.log (N:ℝ)^A =
        (N:ℝ)*(40*Real.log (N:ℝ)^(A+1)) by rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left hpay hnp

end
end ImbalancedChen
