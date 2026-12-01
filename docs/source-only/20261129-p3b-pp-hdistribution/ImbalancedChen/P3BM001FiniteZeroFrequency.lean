import ImbalancedChen.P3BM001AlphaMaskPayment
import ImbalancedChen.RoughSquareException
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Data.Finset.NatDivisors

/-! 1106 analytic appendix, ana:gram / ana:clean-set, audit M-001.
Factor the previously proved near/common deletion arguments out of the
MediumAtom import chain. The exact interval is a subset of the literal
closed dyadic carrier. This is the same proof on its actual finite data,
not a substitute MediumAtom type. Original compatibility declarations
remain in the old audit snapshot until their consumer is rebuilt.
Pay the near-diagonal deletion in the FULL zero-frequency sum, before
using the simplified clean-set kernel. The actual q,d,r,s labels, both
coprime conditions, and complex coefficients are retained. The fixed
divisor moments are averaged, not replaced by a pointwise subpower. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private abbrev finiteCarrier (X : ℝ) : Finset ℕ :=
  Icc (Nat.ceil X) (Nat.floor (2*X))

private def tau (n : ℕ) : ℝ := (n.divisors.card : ℝ)

private theorem tau_nonneg (n : ℕ) : 0≤tau n := Nat.cast_nonneg _

private theorem tau_mul (m n : ℕ) : tau (m*n)≤tau m*tau n := by
  have hh : (m*n).divisors.card≤m.divisors.card*n.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  unfold tau
  exact_mod_cast hh

private theorem carrier_bounds {X : ℝ} (hX : 1≤X) {n : ℕ}
    (hn : n∈finiteCarrier X) : 0<n ∧ X≤(n:ℝ) ∧ (n:ℝ)≤2*X := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hlo : X≤(n:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hl)
  have hn1 : 1≤n := by exact_mod_cast hX.trans hlo
  exact ⟨by omega,hlo,(show (n:ℝ)≤(Nat.floor (2*X):ℝ) by exact_mod_cast hu).trans
    (Nat.floor_le (by linarith))⟩

private theorem carrier_tau_moment {X : ℝ} (hX : 1≤X) (j : ℕ) :
    (∑ n∈finiteCarrier X,tau n^j)≤2*X*(1+Real.log (2*X))^(2^j-1) := by
  have hsub : finiteCarrier X⊆Ioc 0 (Nat.floor (2*X)) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(carrier_bounds hX hn).1,(mem_Icc.mp hn).2⟩
  calc
    _ ≤ ∑ n∈Ioc 0 (Nat.floor (2*X)),tau n^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => pow_nonneg (tau_nonneg n) _)
    _ ≤ _ := by
      simpa only [tau,fouvryTau_two] using
        (sum_fouvryTau_pow_le_real (k:=2) (by norm_num) j (x:=2*X) (by linarith))

private theorem gram_nonneg (ell r s : ℕ) : 0≤gram ell r s := by
  unfold gram
  positivity

/-- Pointwise bound with fixed divisor weights; no pointwise subpower
is inserted into the subsequent logarithmic deletion. -/
private theorem gram_le {ell r s : ℕ} (hl : 0<ell) (hr : 0<r) (hs : 0<s) :
    gram ell r s≤
      tau ell^2*tau r*tau s/((ell:ℝ)*(r:ℝ)*(s:ℝ)) := by
  have hlR : (0:ℝ)<ell := by exact_mod_cast hl
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  have hφr : (0:ℝ)<Nat.totient (ell*r) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hl hr)
  have hφs : (0:ℝ)<Nat.totient (ell*s) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hl hs)
  have htr : (ell:ℝ)*(r:ℝ)≤(Nat.totient (ell*r):ℝ)*(tau ell*tau r) := by
    have h : ((ell*r:ℕ):ℝ)≤(Nat.totient (ell*r):ℝ)*tau (ell*r) := by
      simpa only [tau,fouvryTau_two,Nat.cast_mul] using
        (show ((ell*r:ℕ):ℝ)≤((Nat.totient (ell*r)*fouvryTau 2 (ell*r):ℕ):ℝ) by
          exact_mod_cast le_totient_mul_fouvryTau_two (ell*r))
    rw [Nat.cast_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (tau_mul ell r) hφr.le)
  have hts : (ell:ℝ)*(s:ℝ)≤(Nat.totient (ell*s):ℝ)*(tau ell*tau s) := by
    have h : ((ell*s:ℕ):ℝ)≤(Nat.totient (ell*s):ℝ)*tau (ell*s) := by
      simpa only [tau,fouvryTau_two,Nat.cast_mul] using
        (show ((ell*s:ℕ):ℝ)≤((Nat.totient (ell*s)*fouvryTau 2 (ell*s):ℕ):ℝ) by
          exact_mod_cast le_totient_mul_fouvryTau_two (ell*s))
    rw [Nat.cast_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (tau_mul ell s) hφs.le)
  have hprod := mul_le_mul htr hts (by positivity : 0≤(ell:ℝ)*(s:ℝ))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (tau_nonneg _) (tau_nonneg _)))
  have hnum : (Nat.totient ell:ℝ)*(Nat.totient (ell*r*s):ℝ)≤
      (ell:ℝ)*((ell:ℝ)*(r:ℝ)*(s:ℝ)) := by
    have h1 : (Nat.totient ell:ℝ)≤ell := by exact_mod_cast Nat.totient_le ell
    have h2 : (Nat.totient (ell*r*s):ℝ)≤(ell:ℝ)*(r:ℝ)*(s:ℝ) := by
      exact_mod_cast Nat.totient_le (ell*r*s)
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hlR.le
  unfold gram
  apply (div_le_div_iff₀ (by positivity : 0<(ell:ℝ)*(r:ℝ)*(s:ℝ)*
    (Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ)) (by positivity : 0<(ell:ℝ)*(r:ℝ)*(s:ℝ))).mpr
  have hp : (ell:ℝ)*((ell:ℝ)*(r:ℝ)*(s:ℝ))≤
      tau ell^2*tau r*tau s*(Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ) := by
    nlinarith only [hprod]
  have hh := mul_le_mul_of_nonneg_right (hnum.trans hp) (by positivity : 0≤(ell:ℝ)*(r:ℝ)*(s:ℝ))
  nlinarith only [hh]

/-- Closed close-pair fibre. The +1 is kept, including the diagonal. -/
private theorem close_fibre_card (S : Finset ℕ) (ell n : ℕ) (hell : 0<ell)
    (T : ℝ) (hT : 0≤T) :
    ((S.filter (fun m => Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T)).card:ℝ)≤
      2*T/(ell:ℝ)+1 := by
  let F := S.filter (fun m => Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T)
  by_cases hF : F.Nonempty
  · let a := F.min' hF
    have ha : a∈F := min'_mem F hF
    have hmin (m : ℕ) (hm : m∈F) : a≤m := min'_le F m hm
    have hdiv (m : ℕ) (hm : m∈F) : ell∣m-a :=
      (Nat.modEq_iff_dvd' (hmin m hm)).mp
        ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hm).2.1)
    have hmap (m : ℕ) (hm : m∈F) : (m-a)/ell∈range (Nat.floor (2*T/(ell:ℝ))+1) := by
      have h1 := (abs_le.mp (mem_filter.mp hm).2.2).2
      have h2 := (abs_le.mp (mem_filter.mp ha).2.2).1
      have hma : (m:ℝ)-(a:ℝ)≤2*T := by linarith
      have hq : (((m-a)/ell:ℕ):ℝ)≤2*T/(ell:ℝ) := by
        rw [Nat.cast_div_charZero (hdiv m hm),Nat.cast_sub (hmin m hm)]
        exact div_le_div_of_nonneg_right hma (Nat.cast_nonneg _)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq))
    have hinj : Set.InjOn (fun m : ℕ => (m-a)/ell) (F:Set ℕ) := by
      intro m hm v hv he
      have hme := Nat.div_mul_cancel (hdiv m hm)
      have hve := Nat.div_mul_cancel (hdiv v hv)
      change (m-a)/ell=(v-a)/ell at he
      have hsub : m-a=v-a := hme.symm.trans ((congrArg (fun k : ℕ => k*ell) he).trans hve)
      have hm' := hmin m hm
      have hv' := hmin v hv
      omega
    have hc := card_le_card_of_injOn (fun m : ℕ => (m-a)/ell) hmap hinj
    rw [card_range] at hc
    change (F.card:ℝ)≤_
    calc
      _ ≤ ((Nat.floor (2*T/(ell:ℝ)):ℕ):ℝ)+1 := by exact_mod_cast hc
      _ ≤ _ := by linarith [Nat.floor_le (show 0≤2*T/(ell:ℝ) by positivity)]
  · have he : F=∅ := not_nonempty_iff_eq_empty.mp hF
    change (F.card:ℝ)≤_
    rw [he,card_empty,Nat.cast_zero]
    positivity

/-- The actual alpha row's close-pair sum, with both primitive filters
and the original complex conjugation. -/
def finiteNearMass (S0 : Finset ℕ) (alpha : ℕ→ℂ) (ell r s : ℕ) (T : ℝ) : ℂ :=
  ∑ n∈S0,∑ m∈S0,
    if Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T ∧
        Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s)
    then alpha n*star (alpha m) else 0

private theorem near_mass_le (U : ℝ) (S0 : Finset ℕ) (alpha : ℕ→ℂ) (hU : 1≤U)
    (hS : S0⊆finiteCarrier U)
    (ha : ∀ n∈S0,‖alpha n‖≤1)
    (ell r s : ℕ) (hell : 0<ell) (T : ℝ) (hT : 0≤T) :
    ‖finiteNearMass S0 alpha ell r s T‖≤2*U*(2*T/(ell:ℝ)+1) := by
  have hcard : (S0.card:ℝ)≤2*U := by
    have hsub : S0⊆Icc 1 (Nat.floor (2*U)) := by
      intro n hn
      have hh := mem_Icc.mp (hS hn)
      have h1 : 1≤Nat.ceil U := by exact_mod_cast hU.trans (Nat.le_ceil U)
      exact mem_Icc.mpr ⟨h1.trans hh.1,hh.2⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    simp only [Nat.add_sub_cancel] at hc
    exact (show (S0.card:ℝ)≤(Nat.floor (2*U):ℝ) by exact_mod_cast hc).trans
      (Nat.floor_le (by linarith))
  unfold finiteNearMass
  calc
    _ ≤ ∑ n∈S0,(2*T/(ell:ℝ)+1) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ m∈S0,if Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro m hm
          by_cases hh : Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T
          · rw [if_pos hh]
            split_ifs
            · rw [norm_mul,norm_star]
              simpa using mul_le_mul (ha n hn) (ha m hm) (norm_nonneg _) zero_le_one
            · simp
          · rw [if_neg hh,if_neg (fun h => hh ⟨h.1,h.2.1⟩)]
            simp
        _ = ((S0.filter (fun m => Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T)).card:ℝ) := by
          rw [←sum_filter]
          simp
        _ ≤ _ := close_fibre_card _ ell n hell T hT
    _ = (S0.card:ℝ)*(2*T/(ell:ℝ)+1) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem principalGramTerm_bound
    (U : ℝ) (S0 : Finset ℕ) (alpha : ℕ→ℂ) (Q D R T : ℝ) (hU : 1≤U)
    (hS : S0⊆finiteCarrier U)
    (hQ : 1≤Q) (hD : 1≤D) (hR : 1≤R) (hT : 0≤T)
    (psi : ℕ → ℝ) (eta : ℕ → ℕ → ℂ)
    (ha : ∀ n∈S0,‖alpha n‖≤1)
    (hpsi : ∀ q∈finiteCarrier Q, |psi q|≤1)
    (heta : ∀ d∈finiteCarrier D,∀ r∈finiteCarrier R,‖eta d r‖≤tau d*tau r)
    (q d r s : ℕ) (hq : q∈finiteCarrier Q) (hd : d∈finiteCarrier D)
      (hr : r∈finiteCarrier R) (hs : s∈finiteCarrier R) :
      ‖(psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
          finiteNearMass S0 alpha (q*d) r s T‖≤
        (2*U*(2*T/(Q*D)+1)/(Q*D*R^2))*(tau q^2*tau d^4*tau r^2*tau s^2) := by
  obtain ⟨hq0,hqL,_⟩ := carrier_bounds hQ hq
  obtain ⟨hd0,hdL,_⟩ := carrier_bounds hD hd
  obtain ⟨hr0,hrL,_⟩ := carrier_bounds hR hr
  obtain ⟨hs0,hsL,_⟩ := carrier_bounds hR hs
  have hqd : 0<q*d := Nat.mul_pos hq0 hd0
  have hell : Q*D≤(q*d:ℕ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hqL hdL (by linarith) (Nat.cast_nonneg _)
  have hg : Q*D*R^2≤((q*d:ℕ):ℝ)*(r:ℝ)*(s:ℝ) := by
    have hh := mul_le_mul (mul_le_mul hell hrL (by linarith) (Nat.cast_nonneg _))
      hsL (by linarith) (by positivity)
    simpa only [pow_two,mul_assoc] using hh
  have htau : tau (q*d)^2≤tau q^2*tau d^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul q d) _
  have hgram : gram (q*d) r s≤
      tau q^2*tau d^2*tau r*tau s/(Q*D*R^2) := by
    refine (gram_le hqd hr0 hs0).trans ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htau (tau_nonneg _)) (tau_nonneg _))
      (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by unfold tau; positivity) (by positivity) hg
  have hnear : ‖finiteNearMass S0 alpha (q*d) r s T‖≤2*U*(2*T/(Q*D)+1) :=
    (near_mass_le U S0 alpha hU hS ha _ _ _ hqd T hT).trans
      (mul_le_mul_of_nonneg_left
        (show 2*T/((q*d:ℕ):ℝ)+1≤2*T/(Q*D)+1 by
          have hh := div_le_div_of_nonneg_left (show 0≤2*T by positivity) (show 0<Q*D by positivity) hell
          linarith only [hh])
        (by positivity))
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gram_nonneg _ _ _)]
  calc
    _ ≤ 1*(tau d*tau r)*(tau d*tau s)*
          (tau q^2*tau d^2*tau r*tau s/(Q*D*R^2))*(2*U*(2*T/(Q*D)+1)) := by
      gcongr <;> first
        | exact hpsi q hq
        | exact heta d hd r hr
        | exact heta d hd s hs
        | exact hgram
        | exact hnear
        | exact gram_nonneg _ _ _
        | unfold tau; positivity
    _ = _ := by ring

/-- M-001 close-pair deletion in the complete zero-frequency q,d block.
Lambda_d(r) has its actual divisor-product bound; the proof sums the
fixed divisor powers over q,d,r,s. The common V*h0 factor is external.
The term +1 in the final estimate is the genuine endpoint allowance. -/
theorem principalNear_zeroFrequency_bound
    (U : ℝ) (S0 : Finset ℕ) (alpha : ℕ→ℂ) (Q D R T : ℝ) (hU : 1≤U)
    (hS : S0⊆finiteCarrier U)
    (hQ : 1≤Q) (hD : 1≤D) (hR : 1≤R) (hT : 0≤T)
    (psi : ℕ → ℝ) (eta : ℕ → ℕ → ℂ)
    (ha : ∀ n∈S0,‖alpha n‖≤1)
    (hpsi : ∀ q∈finiteCarrier Q, |psi q|≤1)
    (heta : ∀ d∈finiteCarrier D,∀ r∈finiteCarrier R,‖eta d r‖≤tau d*tau r) :
    ‖∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
      (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
        finiteNearMass S0 alpha (q*d) r s T‖ ≤
      32*U*(2*T/(Q*D)+1)*(1+Real.log (2*Q))^3*
        (1+Real.log (2*D))^15*(1+Real.log (2*R))^6 := by
  let K := 2*U*(2*T/(Q*D)+1)/(Q*D*R^2)
  have hK : 0≤K := by dsimp [K]; positivity
  have hterm := principalGramTerm_bound U S0 alpha Q D R T hU hS hQ hD hR hT psi eta ha hpsi heta
  have hsum :
      ‖∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
        (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
          finiteNearMass S0 alpha (q*d) r s T‖ ≤
        K*((∑ q∈finiteCarrier Q,tau q^2)*(∑ d∈finiteCarrier D,tau d^4)*
          (∑ r∈finiteCarrier R,tau r^2)^2) := by
    calc
      _ ≤ ∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
          K*(tau q^2*tau d^4*tau r^2*tau s^2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun s hs => hterm q d r s hq hd hr hs)
      _ = _ := by
        let Qs := finiteCarrier Q
        let Ds := finiteCarrier D
        let Rs := finiteCarrier R
        let Vq := ∑ q∈Qs,tau q^2
        let Vd := ∑ d∈Ds,tau d^4
        let Vr := ∑ r∈Rs,tau r^2
        change (∑ q∈Qs,∑ d∈Ds,∑ r∈Rs,∑ s∈Rs,
          K*(tau q^2*tau d^4*tau r^2*tau s^2))=K*(Vq*Vd*Vr^2)
        have stepS (q d r : ℕ) :
            (∑ s∈Rs,K*(tau q^2*tau d^4*tau r^2*tau s^2)) =
              (K*tau q^2*tau d^4*tau r^2)*Vr := by
          rw [show Vr=∑ s∈Rs,tau s^2 from rfl,Finset.mul_sum]
          apply sum_congr rfl
          intro s _
          ring
        have stepR (q d : ℕ) :
            (∑ r∈Rs,∑ s∈Rs,K*(tau q^2*tau d^4*tau r^2*tau s^2)) =
              (K*tau q^2*tau d^4)*Vr^2 := by
          rw [show Vr^2=Vr*(∑ r∈Rs,tau r^2) by rw [pow_two],←mul_assoc,Finset.mul_sum]
          apply sum_congr rfl
          intro r _
          rw [stepS]
          ring
        have stepD (q : ℕ) :
            (∑ d∈Ds,∑ r∈Rs,∑ s∈Rs,K*(tau q^2*tau d^4*tau r^2*tau s^2)) =
              (K*tau q^2*Vr^2)*Vd := by
          rw [show Vd=∑ d∈Ds,tau d^4 from rfl,Finset.mul_sum]
          apply sum_congr rfl
          intro d _
          rw [stepR]
          ring
        calc
          _ = ∑ q∈Qs,(K*tau q^2*Vr^2)*Vd := sum_congr rfl (fun q _ => stepD q)
          _ = (K*Vr^2*Vd)*Vq := by
            rw [show Vq=∑ q∈Qs,tau q^2 from rfl,Finset.mul_sum]
            apply sum_congr rfl
            intro q _
            ring
          _ = _ := by ring
  have hq := carrier_tau_moment hQ 2
  have hd := carrier_tau_moment hD 4
  have hr := carrier_tau_moment hR 2
  norm_num at hq hd hr
  have hlogQ : 0≤Real.log (2*Q) := Real.log_nonneg (by linarith)
  have hlogD : 0≤Real.log (2*D) := Real.log_nonneg (by linarith)
  have hlogR : 0≤Real.log (2*R) := Real.log_nonneg (by linarith)
  refine hsum.trans ?_
  calc
    _ ≤ K*((2*Q*(1+Real.log (2*Q))^3)*(2*D*(1+Real.log (2*D))^15)*
        (2*R*(1+Real.log (2*R))^3)^2) := by
      gcongr
    _ = _ := by
      dsimp [K]
      have hq0 : Q≠0 := by linarith
      have hd0 : D≠0 := by linarith
      have hr0 : R≠0 := by linarith
      field_simp [hq0,hd0,hr0] <;> ring

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- A fixed prime multiple has a divisor-moment budget of length X/p,
not X/p+1. Every active integer and every quotient is positive. -/
private theorem primeMultiple_tau_moment {X : ℝ} (hX : 1≤X) {p : ℕ}
    (hp : p.Prime) (j : ℕ) :
    (∑ n∈(finiteCarrier X).filter (fun n => p∣n),tau n^j)≤
      (2:ℝ)^j*(2*X/(p:ℝ))*(1+Real.log (2*X))^(2^j-1) := by
  let F := (finiteCarrier X).filter (fun n => p∣n)
  let J := F.image (fun n => n/p)
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hlog : 0≤Real.log (2*X) := Real.log_nonneg (by linarith)
  have htaup : tau p=2 := by
    unfold tau
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  by_cases hF : F.Nonempty
  · have hm (n : ℕ) (hn : n∈F) :
        0<n/p ∧ ((n/p:ℕ):ℝ)≤2*X/(p:ℝ) := by
      obtain ⟨hn',hdiv⟩ := mem_filter.mp hn
      obtain ⟨hn0,_,hnX⟩ := carrier_bounds hX hn'
      refine ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdiv) hp.pos,?_⟩
      rw [Nat.cast_div_charZero hdiv]
      exact div_le_div_of_nonneg_right hnX hpR.le
    have hL : 1≤2*X/(p:ℝ) := by
      obtain ⟨n,hn⟩ := hF
      exact (show (1:ℝ)≤((n/p:ℕ):ℝ) by exact_mod_cast (hm n hn).1).trans (hm n hn).2
    have hsub : J⊆Ioc 0 (Nat.floor (2*X/(p:ℝ))) := by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      exact mem_Ioc.mpr ⟨(hm n hn).1,Nat.le_floor (hm n hn).2⟩
    have hinj : Set.InjOn (fun n : ℕ => n/p) (F:Set ℕ) := by
      intro a ha b hb he
      change a/p=b/p at he
      exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
        ((congrArg (fun k : ℕ => k*p) he).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
    have hpoint (n : ℕ) (hn : n∈F) : tau n^j≤(2:ℝ)^j*tau (n/p)^j := by
      have hdiv := (mem_filter.mp hn).2
      have he : p*(n/p)=n := Nat.mul_div_cancel' hdiv
      have hh := tau_mul p (n/p)
      rw [he,htaup] at hh
      rw [←mul_pow]
      exact pow_le_pow_left₀ (tau_nonneg _) hh _
    have hmean : (∑ n∈J,tau n^j)≤(2*X/(p:ℝ))*
        (1+Real.log (2*X/(p:ℝ)))^(2^j-1) :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => pow_nonneg (tau_nonneg n) _)).trans
        (by simpa only [tau,fouvryTau_two] using
          (sum_fouvryTau_pow_le_real (k:=2) (by norm_num) j hL))
    have hLp : 2*X/(p:ℝ)≤2*X :=
      div_le_self (by linarith) (by exact_mod_cast hp.one_lt.le)
    have hlogp : 0≤Real.log (2*X/(p:ℝ)) := Real.log_nonneg hL
    have hlogle := Real.log_le_log (by linarith : 0<2*X/(p:ℝ)) hLp
    calc
      _ ≤ ∑ n∈F,(2:ℝ)^j*tau (n/p)^j := sum_le_sum hpoint
      _ = (2:ℝ)^j*∑ n∈J,tau n^j := by rw [mul_sum,show J=F.image (fun n => n/p) from rfl,sum_image hinj]
      _ ≤ (2:ℝ)^j*((2*X/(p:ℝ))*(1+Real.log (2*X/(p:ℝ)))^(2^j-1)) :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
  · change (∑ n∈F,tau n^j)≤_
    rw [not_nonempty_iff_eq_empty.mp hF,sum_empty]
    positivity

/-- Both dyadic divisor moments on the same large-prime incidence set.
The prime is counted only in the upper majorant; the actual bad pair
is counted once. Also applies to unequal X,Y and unequal fixed powers. -/
theorem weighted_common_prime_pair_le
    (X Y : ℝ) (hX : 1≤X) (hY : 1≤Y) (L j k : ℕ) (hL : 2≤L) :
    (∑ r∈finiteCarrier X,∑ s∈finiteCarrier Y,
      if ∃ p : ℕ, p.Prime ∧ L≤p ∧ p∣r ∧ p∣s then tau r^j*tau s^k else 0)≤
      ((2:ℝ)^j*(2*X)*(1+Real.log (2*X))^(2^j-1))*
      ((2:ℝ)^k*(2*Y)*(1+Real.log (2*Y))^(2^k-1))/((L:ℝ)-1) := by
  let I := finiteCarrier X
  let J := finiteCarrier Y
  let P := roughSquarePrimeCarrier (Nat.floor (2*X)) L
  let W := fun (r s : ℕ) => tau r^j*tau s^k
  let F := fun (p r s : ℕ) => if p∣r ∧ p∣s then W r s else 0
  let CX := (2:ℝ)^j*(2*X)*(1+Real.log (2*X))^(2^j-1)
  let CY := (2:ℝ)^k*(2*Y)*(1+Real.log (2*Y))^(2^k-1)
  have hlogX : 0≤Real.log (2*X) := Real.log_nonneg (by linarith)
  have hlogY : 0≤Real.log (2*Y) := Real.log_nonneg (by linarith)
  have hCX : 0≤CX := by dsimp [CX]; positivity
  have hCY : 0≤CY := by dsimp [CY]; positivity
  have hpoint (r s : ℕ) (hr : r∈I) :
      (if ∃ p : ℕ, p.Prime ∧ L≤p ∧ p∣r ∧ p∣s then W r s else 0)≤
        ∑ p∈P,F p r s := by
    have hf (p : ℕ) : 0≤F p r s := by dsimp [F,W]; split_ifs <;> (try unfold tau) <;> positivity
    split_ifs with h
    · obtain ⟨p,hp,hLp,hpr,hps⟩ := h
      have hpN : p≤Nat.floor (2*X) := (Nat.le_of_dvd (carrier_bounds hX hr).1 hpr).trans (mem_Icc.mp hr).2
      have hm : p∈P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hLp,hpN⟩,hp⟩
      have hh := Finset.single_le_sum (fun p _ => hf p) hm
      simpa only [F,if_pos (show p∣r ∧ p∣s from ⟨hpr,hps⟩)] using hh
    · exact sum_nonneg (fun p _ => hf p)
  have hprime (p : ℕ) (hp : p∈P) :
      (∑ r∈I,∑ s∈J,F p r s)≤CX*CY*(1/(p:ℝ)^2) := by
    have hp' := (mem_filter.mp hp).2
    have hr := primeMultiple_tau_moment hX hp' j
    have hs := primeMultiple_tau_moment hY hp' k
    let A := ∑ r∈I.filter (fun r=>p∣r),tau r^j
    let B := ∑ s∈J.filter (fun s=>p∣s),tau s^k
    have he : (∑ r∈I,∑ s∈J,F p r s)=A*B := by
      have ha : A = ∑ r∈I,if p∣r then tau r^j else 0 := sum_filter _ _
      have hb : B = ∑ s∈J,if p∣s then tau s^k else 0 := sum_filter _ _
      rw [ha,hb,Finset.sum_mul]
      apply sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro s _
      dsimp [F,W]
      by_cases hr : p∣r <;> by_cases hs : p∣s <;> simp [hr,hs]
    have hA : A≤CX/(p:ℝ) := hr.trans (by dsimp [CX]; ring_nf; exact le_rfl)
    have hB : B≤CY/(p:ℝ) := hs.trans (by dsimp [CY]; ring_nf; exact le_rfl)
    rw [he]
    calc
      _ ≤ (CX/(p:ℝ))*(CY/(p:ℝ)) :=
        mul_le_mul hA hB (by dsimp [B]; exact sum_nonneg (fun n _ => pow_nonneg (tau_nonneg n) _)) (by positivity)
      _ = _ := by ring
  change (∑ r∈I,∑ s∈J,if ∃ p : ℕ,p.Prime ∧ L≤p ∧ p∣r ∧ p∣s then W r s else 0)≤CX*CY/((L:ℝ)-1)
  calc
    _ ≤ ∑ r∈I,∑ s∈J,∑ p∈P,F p r s :=
      sum_le_sum (fun r hr => sum_le_sum (fun s _ => hpoint r s hr))
    _ = ∑ p∈P,∑ r∈I,∑ s∈J,F p r s := by
      calc
        _ = ∑ r∈I,∑ p∈P,∑ s∈J,F p r s := sum_congr rfl (fun r _ => sum_comm)
        _ = _ := sum_comm
    _ ≤ ∑ p∈P,CX*CY*(1/(p:ℝ)^2) := sum_le_sum hprime
    _ = CX*CY*∑ p∈P,1/(p:ℝ)^2 := (mul_sum _ _ _).symm
    _ ≤ CX*CY*(1/((L:ℝ)-1)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCX hCY)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)).trans
        (reciprocalSquare_Icc_tail_le (Nat.floor (2*X)) hL)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

/-- The entire original zero-frequency alpha mass, with no close-pair
cutoff. Both original unit conditions remain. -/
def finiteFullMass (S0 : Finset ℕ) (alpha : ℕ→ℂ) (ell r s : ℕ) : ℂ :=
  ∑ n∈S0,∑ m∈S0,
    if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s)
    then alpha n*star (alpha m) else 0

private theorem fullMass_eq_near (U : ℝ) (S0 : Finset ℕ) (alpha : ℕ→ℂ) (hU : 1≤U)
    (hS : S0⊆finiteCarrier U) (ell r s : ℕ) :
    finiteFullMass S0 alpha ell r s=finiteNearMass S0 alpha ell r s U := by
  unfold finiteFullMass finiteNearMass
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  have hb (t : ℕ) (ht : t∈S0) : U≤(t:ℝ) ∧ (t:ℝ)≤2*U := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hS ht)
    have hlo := (Nat.le_ceil U).trans (show (Nat.ceil U:ℝ)≤t by exact_mod_cast hl)
    have hU0 : 0≤2*U := by linarith
    exact ⟨hlo,(show (t:ℝ)≤(Nat.floor (2*U):ℝ) by exact_mod_cast hu).trans (Nat.floor_le hU0)⟩
  have hclose : |(m:ℝ)-(n:ℝ)|≤U := abs_le.mpr ⟨by linarith [(hb n hn).2,(hb m hm).1],by linarith [(hb n hn).1,(hb m hm).2]⟩
  simp [hclose]

/-- M-001: removal of both kinds of common large prime in the FULL
zero-frequency sum. The union is counted once in the signed sum.
The three incidence bounds are only a nonnegative majorant.
No roughness or cancellation hypothesis is needed for this finite bound. -/
theorem principalCommon_zeroFrequency_bound
    (U : ℝ) (S0 : Finset ℕ) (alpha : ℕ→ℂ) (Q D R : ℝ) (hU : 1≤U)
    (hS : S0⊆finiteCarrier U)
    (hQ : 1≤Q) (hD : 1≤D) (hR : 1≤R) (L : ℕ) (hL : 2≤L)
    (psi : ℕ → ℝ) (eta : ℕ → ℕ → ℂ)
    (ha : ∀ n∈S0,‖alpha n‖≤1)
    (hpsi : ∀ q∈finiteCarrier Q, |psi q|≤1)
    (heta : ∀ d∈finiteCarrier D,∀ r∈finiteCarrier R,‖eta d r‖≤tau d*tau r) :
    ‖∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
      if commonPrime L r s ∨ commonPrime L (q*d) s then
      (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
        finiteFullMass S0 alpha (q*d) r s else 0‖ ≤
      3072*U*(2*U/(Q*D)+1)*(1+Real.log (2*Q))^3*
        (1+Real.log (2*D))^15*(1+Real.log (2*R))^6/((L:ℝ)-1) := by
  let I := finiteCarrier Q
  let J := finiteCarrier D
  let S := finiteCarrier R
  let K := 2*U*(2*U/(Q*D)+1)/(Q*D*R^2)
  let f := fun q : ℕ => tau q^2
  let g := fun d : ℕ => tau d^4
  let v := fun r : ℕ => tau r^2
  let G := fun (q d r s : ℕ) =>
    (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
      finiteFullMass S0 alpha (q*d) r s
  let b := fun (u t : ℕ) (j k : ℕ) =>
    if commonPrime L u t then tau u^j*tau t^k else 0
  let Qm := ∑ q∈I,f q
  let Dm := ∑ d∈J,g d
  let Rm := ∑ r∈S,v r
  let PR := ∑ r∈S,∑ s∈S,b r s 2 2
  let PQ := ∑ q∈I,∑ s∈S,b q s 2 2
  let PD := ∑ d∈J,∑ s∈S,b d s 4 2
  have hK : 0≤K := by dsimp [K]; positivity
  have hf (q : ℕ) : 0≤f q := pow_nonneg (tau_nonneg _) _
  have hg (q : ℕ) : 0≤g q := pow_nonneg (tau_nonneg _) _
  have hv (q : ℕ) : 0≤v q := pow_nonneg (tau_nonneg _) _
  have hb (u t j k : ℕ) : 0≤b u t j k := by
    dsimp [b]; split_ifs
    · exact mul_nonneg (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _)
    · exact le_rfl
  have hterm (q d r s : ℕ) (hq : q∈I) (hd : d∈J) (hr : r∈S) (hs : s∈S) :
      ‖G q d r s‖≤K*(f q*g d*v r*v s) := by
    dsimp [G]
    rw [fullMass_eq_near U S0 alpha hU hS]
    exact principalGramTerm_bound U S0 alpha Q D R U hU hS hQ hD hR (by linarith)
      psi eta ha hpsi heta q d r s hq hd hr hs
  have hsplit (q d s : ℕ) : commonPrime L (q*d) s →
      commonPrime L q s ∨ commonPrime L d s := by
    rintro ⟨p,hp,hLp,hpd,hps⟩
    exact (hp.dvd_mul.mp hpd).elim
      (fun hh => Or.inl ⟨p,hp,hLp,hh,hps⟩) (fun hh => Or.inr ⟨p,hp,hLp,hh,hps⟩)
  have hpt (q d r s : ℕ) (hq : q∈I) (hd : d∈J) (hr : r∈S) (hs : s∈S) :
      ‖if commonPrime L r s ∨ commonPrime L (q*d) s then G q d r s else 0‖≤
        K*(f q*g d*b r s 2 2 + g d*v r*b q s 2 2 + f q*v r*b d s 4 2) := by
    have h1 : 0≤f q*g d*b r s 2 2 := mul_nonneg (mul_nonneg (hf _) (hg _)) (hb r s 2 2)
    have h2 : 0≤g d*v r*b q s 2 2 := mul_nonneg (mul_nonneg (hg _) (hv _)) (hb q s 2 2)
    have h3 : 0≤f q*v r*b d s 4 2 := mul_nonneg (mul_nonneg (hf _) (hv _)) (hb d s 4 2)
    split_ifs with h
    · refine (hterm q d r s hq hd hr hs).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rcases h with h | h
      · have he : b r s 2 2=v r*v s := if_pos h
        rw [he] at *
        nlinarith only [h2,h3]
      · rcases hsplit q d s h with hq' | hd'
        · have he : b q s 2 2=f q*v s := if_pos hq'
          rw [he] at *
          nlinarith only [h1,h3]
        · have he : b d s 4 2=g d*v s := if_pos hd'
          rw [he] at *
          nlinarith only [h1,h2]
    · rw [norm_zero]
      exact mul_nonneg hK (by linarith)
  have sep (I' J' S' T' : Finset ℕ) (f' g' : ℕ→ℝ) (b' : ℕ→ℕ→ℝ) :
      (∑ q∈I',∑ d∈J',∑ r∈S',∑ s∈T',f' q*g' d*b' r s)=
        (∑ q∈I',f' q)*(∑ d∈J',g' d)*(∑ r∈S',∑ s∈T',b' r s) := by
    let H := ∑ r∈S',∑ s∈T',b' r s
    change _=(∑ q∈I',f' q)*(∑ d∈J',g' d)*H
    calc
      _ = ∑ q∈I',∑ d∈J',f' q*g' d*H := by
        apply sum_congr rfl
        intro q _
        apply sum_congr rfl
        intro d _
        rw [show H=∑ r∈S',∑ s∈T',b' r s from rfl,Finset.mul_sum]
        apply sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
      _ = ∑ q∈I',f' q*(∑ d∈J',g' d)*H := by
        apply sum_congr rfl
        intro q _
        calc
          _ = (∑ d∈J',f' q*g' d)*H := (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [←Finset.mul_sum]
      _ = (∑ q∈I',f' q*(∑ d∈J',g' d))*H := (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [←Finset.sum_mul]
  have sumR : (∑ q∈I,∑ d∈J,∑ r∈S,∑ s∈S,f q*g d*b r s 2 2)=Qm*Dm*PR :=
    sep I J S S f g (fun r s=>b r s 2 2)
  have sumQ : (∑ q∈I,∑ d∈J,∑ r∈S,∑ s∈S,g d*v r*b q s 2 2)=Dm*Rm*PQ := by
    calc
      _ = ∑ d∈J,∑ q∈I,∑ r∈S,∑ s∈S,g d*v r*b q s 2 2 := sum_comm
      _ = ∑ d∈J,∑ r∈S,∑ q∈I,∑ s∈S,g d*v r*b q s 2 2 := sum_congr rfl (fun d _=>sum_comm)
      _ = _ := sep J S I S g v (fun q s=>b q s 2 2)
  have sumD : (∑ q∈I,∑ d∈J,∑ r∈S,∑ s∈S,f q*v r*b d s 4 2)=Qm*Rm*PD := by
    calc
      _ = ∑ q∈I,∑ r∈S,∑ d∈J,∑ s∈S,f q*v r*b d s 4 2 := sum_congr rfl (fun q _=>sum_comm)
      _ = _ := sep I S J S f v (fun d s=>b d s 4 2)
  have hsum :
      ‖∑ q∈I,∑ d∈J,∑ r∈S,∑ s∈S,
        if commonPrime L r s ∨ commonPrime L (q*d) s then G q d r s else 0‖≤
        K*(Qm*Dm*PR+Dm*Rm*PQ+Qm*Rm*PD) := by
    calc
      _ ≤ ∑ q∈I,∑ d∈J,∑ r∈S,∑ s∈S,
          K*(f q*g d*b r s 2 2 + g d*v r*b q s 2 2 + f q*v r*b d s 4 2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q hq=>?_ )
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd=>?_ )
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr=>?_ )
        exact (norm_sum_le _ _).trans (sum_le_sum fun s hs=>hpt q d r s hq hd hr hs)
      _ = K*(∑ q∈I,∑ d∈J,∑ r∈S,∑ s∈S,
          (f q*g d*b r s 2 2 + g d*v r*b q s 2 2 + f q*v r*b d s 4 2)) := by
        simp only [Finset.mul_sum]
      _ = _ := by simp only [Finset.sum_add_distrib,sumR,sumQ,sumD]
  let qB := 2*Q*(1+Real.log (2*Q))^3
  let dB := 2*D*(1+Real.log (2*D))^15
  let rB := 2*R*(1+Real.log (2*R))^3
  let Z := (L:ℝ)-1
  have hZ : 0<Z := by
    dsimp [Z]
    have hh : (2:ℝ)≤L := by exact_mod_cast hL
    linarith
  have hlogQ : 0≤Real.log (2*Q) := Real.log_nonneg (by linarith)
  have hlogD : 0≤Real.log (2*D) := Real.log_nonneg (by linarith)
  have hlogR : 0≤Real.log (2*R) := Real.log_nonneg (by linarith)
  have hq : Qm≤qB := by dsimp [Qm,qB,f,I]; simpa using carrier_tau_moment hQ 2
  have hd : Dm≤dB := by dsimp [Dm,dB,g,J]; simpa using carrier_tau_moment hD 4
  have hr : Rm≤rB := by dsimp [Rm,rB,v,S]; simpa using carrier_tau_moment hR 2
  have hPR : PR≤16*rB*rB/Z := by
    have hh := weighted_common_prime_pair_le R R hR hR L 2 2 hL
    dsimp [PR,b,commonPrime,S,rB,Z] at ⊢
    norm_num at hh
    exact hh.trans (by ring_nf; exact le_rfl)
  have hPQ : PQ≤16*qB*rB/Z := by
    have hh := weighted_common_prime_pair_le Q R hQ hR L 2 2 hL
    dsimp [PQ,b,commonPrime,I,S,qB,rB,Z] at ⊢
    norm_num at hh
    exact hh.trans (by ring_nf; exact le_rfl)
  have hPD : PD≤64*dB*rB/Z := by
    have hh := weighted_common_prime_pair_le D R hD hR L 4 2 hL
    dsimp [PD,b,commonPrime,J,S,dB,rB,Z] at ⊢
    norm_num at hh
    exact hh.trans (by ring_nf; exact le_rfl)
  have hQm0 : 0≤Qm := sum_nonneg (fun q _ => hf q)
  have hDm0 : 0≤Dm := sum_nonneg (fun d _ => hg d)
  have hRm0 : 0≤Rm := sum_nonneg (fun r _ => hv r)
  have hPR0 : 0≤PR := sum_nonneg (fun r _ => sum_nonneg (fun s _=>hb r s 2 2))
  have hPQ0 : 0≤PQ := sum_nonneg (fun q _ => sum_nonneg (fun s _=>hb q s 2 2))
  have hPD0 : 0≤PD := sum_nonneg (fun d _ => sum_nonneg (fun s _=>hb d s 4 2))
  have hqB0 : 0≤qB := hQm0.trans hq
  have hdB0 : 0≤dB := hDm0.trans hd
  have hrB0 : 0≤rB := hRm0.trans hr
  refine hsum.trans ?_
  calc
    _ ≤ K*(qB*dB*(16*rB*rB/Z)+dB*rB*(16*qB*rB/Z)+qB*rB*(64*dB*rB/Z)) := by
      gcongr
    _ = _ := by
      dsimp [K,qB,dB,rB,Z]
      have hq0 : Q≠0 := by linarith
      have hd0 : D≠0 := by linarith
      have hr0 : R≠0 := by linarith
      have hZ0 : (L:ℝ)-1≠0 := hZ.ne'
      field_simp [hq0,hd0,hr0,hZ0] <;> ring

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

private theorem dyadic_log_le {x X : ℝ} (hx : 1≤Real.log x) (hX : 1≤X) (hXx : X≤x) :
    1+Real.log (2*X)≤3*Real.log x := by
  have h := Real.log_le_log (by linarith : 0<X) hXx
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by linarith : X≠0)]
  linarith

/-- The fixed geometric margin pays the near-diagonal endpoint uniformly. -/
theorem eventually_principalNear_zeroFrequency_logAccuracy
    (A : ℕ) {delta : ℝ} (hdelta : 0<delta) :
    ∀ᶠ x : ℝ in atTop, ∀ (U : ℝ) (S0 : Finset ℕ) (alpha : ℕ→ℂ) (Q D R : ℝ),
      1≤U → S0⊆finiteCarrier U → 1≤Q → 1≤D → 1≤R → Q≤x → D≤x → R≤x →
      Q*D≤U*x^(-delta) →
      ∀ (psi : ℕ→ℝ) (eta : ℕ→ℕ→ℂ),
      (∀ n∈S0,‖alpha n‖≤1) →
      (∀ q∈finiteCarrier Q, |psi q|≤1) →
      (∀ d∈finiteCarrier D,∀ r∈finiteCarrier R,‖eta d r‖≤tau d*tau r) →
      ‖∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
        (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
          finiteNearMass S0 alpha (q*d) r s (U/(Real.log x)^(A+24))‖ ≤
      96*(3:ℝ)^24*U^2/(Q*D*(Real.log x)^A) := by
  have hdecay : Tendsto (fun x : ℝ => (Real.log x)^(A+24)/x^delta) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((A+24:ℕ):ℝ) hdelta).tendsto_div_nhds_zero
  have hsmall : ∀ᶠ x : ℝ in atTop, (Real.log x)^(A+24)/x^delta<1 :=
    hdecay.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (2:ℝ)] with x hs hl hx
  intro U S0 alpha Q D R hU hS hQ hD hR hQx hDx hRx hmargin psi eta ha hpsi heta
  let l := Real.log x
  have hl0 : 0<l := by dsimp [l]; linarith
  have hl1 : 1≤l := hl
  have hx0 : 0<x := by linarith
  have hpow : l^(A+24)≤x^delta := by
    have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp hs
    simpa only [one_mul] using hh.le
  have hY : Q*D≤U/l^(A+24) := by
    calc
      _ ≤ U*x^(-delta) := hmargin
      _ = U/x^delta := by rw [Real.rpow_neg hx0.le]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (pow_pos hl0 _) hpow
  have hunit : 1≤U/(Q*D*l^(A+24)) := by
    apply (le_div_iff₀ (by positivity : 0<Q*D*l^(A+24))).mpr
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hl0 _)).mp hY
  have hbr : 2*(U/l^(A+24))/(Q*D)+1≤3*U/(Q*D*l^(A+24)) := by
    have he : 2*(U/l^(A+24))/(Q*D)=2*(U/(Q*D*l^(A+24))) := by ring
    rw [he,show 3*U/(Q*D*l^(A+24))=3*(U/(Q*D*l^(A+24))) by ring]
    linarith
  have hlogQ := dyadic_log_le hl hQ hQx
  have hlogD := dyadic_log_le hl hD hDx
  have hlogR := dyadic_log_le hl hR hRx
  have hq0 : 0≤Real.log (2*Q) := Real.log_nonneg (by linarith)
  have hd0 : 0≤Real.log (2*D) := Real.log_nonneg (by linarith)
  have hr0 : 0≤Real.log (2*R) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 32*U*(2*(U/l^(A+24))/(Q*D)+1)*(1+Real.log (2*Q))^3*
        (1+Real.log (2*D))^15*(1+Real.log (2*R))^6 :=
      principalNear_zeroFrequency_bound U S0 alpha Q D R _ hU hS hQ hD hR
        (by positivity) psi eta ha hpsi heta
    _ ≤ 32*U*(3*U/(Q*D*l^(A+24)))*(3*l)^3*(3*l)^15*(3*l)^6 := by
      gcongr
    _ = _ := by
      change _=96*(3:ℝ)^24*U^2/(Q*D*l^A)
      rw [pow_add]
      field_simp [show Q≠0 by linarith,show D≠0 by linarith,hl0.ne'] <;> ring

/-- The actual rough cutoff dominates every fixed power of log x. -/
theorem eventually_roughCutoff_ceil_sub_one_ge_log_pow (M : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (Real.log x)^M≤(Nat.ceil (x^(1/(Real.log (Real.log x))^3)):ℝ)-1 := by
  have hdecay : Tendsto (fun y : ℝ => (Real.log y)^4/y) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have hsmall : ∀ᶠ y : ℝ in atTop, (Real.log y)^4/y<1/((M:ℝ)+1) :=
    hdecay.eventually (gt_mem_nhds (by positivity))
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    eventually_ge_atTop (2:ℝ)] with x hs hl hx
  let l := Real.log x
  let z := x^(1/(Real.log l)^3)
  have hl2 : 2≤l := hl
  have hl0 : 0<l := by linarith
  have hx0 : 0<x := by linarith
  have hll : 0<Real.log l := Real.log_pos (by linarith)
  change (Real.log l)^4/l<1/((M:ℝ)+1) at hs
  have hh := (lt_div_iff₀ (by positivity : 0<(M:ℝ)+1)).mp hs
  rw [div_mul_eq_mul_div] at hh
  have h4 := (div_lt_iff₀ hl0).mp hh
  rw [one_mul] at h4
  have hlogz : Real.log z= l/(Real.log l)^3 := by
    dsimp [z]
    rw [Real.log_rpow hx0]
    ring
  have hcomp : ((M+1:ℕ):ℝ)*Real.log l≤Real.log z := by
    rw [hlogz]
    apply (le_div_iff₀ (pow_pos hll _)).mpr
    push_cast
    calc
      _ = (Real.log l)^4*((M:ℝ)+1) := by ring
      _ ≤ l := h4.le
  have hz0 : 0<z := Real.rpow_pos_of_pos hx0 _
  have hpow : l^(M+1)≤z := by
    apply (Real.log_le_log_iff (pow_pos hl0 _) hz0).mp
    rw [Real.log_pow]
    exact hcomp
  have hunit : 1≤l^M := one_le_pow₀ (show 1≤l by linarith only [hl2])
  rw [pow_succ] at hpow
  have hceil := Nat.le_ceil z
  have hdouble : 2*l^M≤l^M*l := by nlinarith only [mul_le_mul_of_nonneg_left hl2 (pow_nonneg hl0.le M)]
  change l^M≤(Nat.ceil z:ℝ)-1
  linarith only [hpow,hceil,hdouble,hunit]

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

/-- The common-prime deletion at the literal manuscript cutoff, with the
same logarithmic precision for every row and every allowed Q,D,R. -/
theorem eventually_principalCommon_zeroFrequency_logAccuracy (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (U : ℝ) (S0 : Finset ℕ) (alpha : ℕ→ℂ) (Q D R : ℝ),
      1≤U → S0⊆finiteCarrier U → 1≤Q → 1≤D → 1≤R → Q≤x → D≤x → R≤x →
      Q*D≤U →
      ∀ (psi : ℕ→ℝ) (eta : ℕ→ℕ→ℂ),
      (∀ n∈S0,‖alpha n‖≤1) →
      (∀ q∈finiteCarrier Q, |psi q|≤1) →
      (∀ d∈finiteCarrier D,∀ r∈finiteCarrier R,‖eta d r‖≤tau d*tau r) →
      let L := Nat.ceil (x^(1/(Real.log (Real.log x))^3))
      ‖∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
        if commonPrime L r s ∨ commonPrime L (q*d) s then
        (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
          finiteFullMass S0 alpha (q*d) r s else 0‖ ≤
      9216*(3:ℝ)^24*U^2/(Q*D*(Real.log x)^A) := by
  filter_upwards [eventually_roughCutoff_ceil_sub_one_ge_log_pow (A+24),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hz hl
  intro U S0 alpha Q D R hU hS hQ hD hR hQx hDx hRx hY psi eta ha hpsi heta L
  let l := Real.log x
  have hl0 : 0<l := by dsimp [l]; linarith
  have hLreal : (2:ℝ)≤(L:ℝ) := by
    have hu : 1≤l^(A+24) := one_le_pow₀ (show 1≤l from hl)
    change l^(A+24)≤(L:ℝ)-1 at hz
    linarith
  have hL : 2≤L := by exact_mod_cast hLreal
  have hden : 0<(L:ℝ)-1 := by linarith
  have hunit : 1≤U/(Q*D) := by
    apply (le_div_iff₀ (by positivity : 0<Q*D)).mpr
    simpa using hY
  have hbr : 2*U/(Q*D)+1≤3*U/(Q*D) := by
    rw [show 2*U/(Q*D)=2*(U/(Q*D)) by ring,
        show 3*U/(Q*D)=3*(U/(Q*D)) by ring]
    linarith
  have hlogQ := dyadic_log_le hl hQ hQx
  have hlogD := dyadic_log_le hl hD hDx
  have hlogR := dyadic_log_le hl hR hRx
  have hq0 : 0≤Real.log (2*Q) := Real.log_nonneg (by linarith)
  have hd0 : 0≤Real.log (2*D) := Real.log_nonneg (by linarith)
  have hr0 : 0≤Real.log (2*R) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 3072*U*(2*U/(Q*D)+1)*(1+Real.log (2*Q))^3*
        (1+Real.log (2*D))^15*(1+Real.log (2*R))^6/((L:ℝ)-1) :=
      principalCommon_zeroFrequency_bound U S0 alpha Q D R hU hS hQ hD hR L hL psi eta ha hpsi heta
    _ ≤ 3072*U*(3*U/(Q*D))*(3*l)^3*(3*l)^15*(3*l)^6/((L:ℝ)-1) := by
      apply div_le_div_of_nonneg_right _ hden.le
      gcongr
    _ ≤ 3072*U*(3*U/(Q*D))*(3*l)^3*(3*l)^15*(3*l)^6/l^(A+24) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hl0 _) hz
    _ = _ := by
      change _=9216*(3:ℝ)^24*U^2/(Q*D*l^A)
      rw [pow_add]
      field_simp [show Q≠0 by linarith,show D≠0 by linarith,hl0.ne'] <;> ring

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

private theorem finite_block_modMask_eq (S : Finset ℕ) (Q D R : ℝ)
    (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ) (L : ℕ) :
    block S (finiteCarrier Q) (finiteCarrier D) (finiteCarrier R)
      alpha eta psi (modMask L) =
    ∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
      if commonPrime L r s ∨ commonPrime L (q*d) s then
        (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
          finiteFullMass S alpha (q*d) r s else 0 := by
  unfold block
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  by_cases h : commonPrime L r s ∨ commonPrime L (q*d) s
  · rw [if_pos h]
    congr 1
    unfold pairMass finiteFullMass modMask modulusBad
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    simp only [h,and_true]
  · rw [if_neg h]
    unfold pairMass modMask modulusBad
    simp only [h,and_false,if_false,sum_const_zero,mul_zero]

private theorem finite_block_nearClosed_eq (S : Finset ℕ) (Q D R : ℝ)
    (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ) (T : ℝ) :
    block S (finiteCarrier Q) (finiteCarrier D) (finiteCarrier R)
      alpha eta psi (fun _ _ _ n m => |(m:ℝ)-(n:ℝ)|≤T) =
    ∑ q∈finiteCarrier Q,∑ d∈finiteCarrier D,∑ r∈finiteCarrier R,∑ s∈finiteCarrier R,
      (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
        finiteNearMass S alpha (q*d) r s T := by
  unfold block
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  congr 1
  unfold pairMass finiteNearMass
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    exact h2 ⟨h1.1,h1.2.2.2,h1.2.1,h1.2.2.1⟩
  · exfalso
    exact h1 ⟨h3.1,h3.2.2.1,h3.2.2.2,h3.2.1⟩
  · rfl

set_option maxHeartbeats 500000 in
/-- Quantitative M-001 restoration on the actual finite interval.
The clean block and the complete main plus centered variance have
identical original alpha, eta, psi and factor carriers. This is the
combined bound, with the strict frozen near-diagonal mask, before
multiplication by the common V*h0 factor. -/
theorem eventually_finite_M001_restoration_logAccuracy
    (A : ℕ) {delta : ℝ} (hdelta : 0<delta) :
    ∀ᶠ x : ℝ in atTop, ∀ (U Q D R : ℝ) (S : Finset ℕ) (alpha : ℕ→ℂ),
      1≤U → S⊆finiteCarrier U → 1≤Q → 1≤D → 1≤R →
      U≤x → Q≤x → D≤x → R≤x → Q*D≤U*x^(-delta) →
      ∀ (psi : ℕ→ℝ) (eta : ℕ→ℕ→ℂ),
      (∀ n∈S,‖alpha n‖≤1) →
      (∀ q∈finiteCarrier Q, |psi q|≤1) →
      (∀ d∈finiteCarrier D,∀ r∈finiteCarrier R,
        ‖eta d r‖≤(d.divisors.card:ℝ)*(r.divisors.card:ℝ)) →
      let L := Nat.ceil (x^(1/(Real.log (Real.log x))^3))
      let T := U/(Real.log x)^(A+24)
      ‖block S (finiteCarrier Q) (finiteCarrier D) (finiteCarrier R)
          alpha eta psi (cleanMask L T) -
        (mainBlock S (finiteCarrier Q) (finiteCarrier D) (finiteCarrier R) alpha eta psi +
         varianceBlock S (finiteCarrier Q) (finiteCarrier D) (finiteCarrier R) alpha eta psi)‖ ≤
      (9312*(3:ℝ)^24+160*(3:ℝ)^7)*U^2/(Q*D*(Real.log x)^A) := by
  filter_upwards [eventually_principalNear_zeroFrequency_logAccuracy A hdelta,
    eventually_principalCommon_zeroFrequency_logAccuracy A,
    eventually_alphaMask_logAccuracy A hdelta,
    eventually_roughCutoff_ceil_sub_one_ge_log_pow (A+7),
    eventually_ge_atTop (2:ℝ)] with x hnear hmod halpha hcut hx
  intro U Q D R S alpha hU hS hQ hD hR hUx hQx hDx hRx hmarg psi eta ha hpsi heta L T
  have hQD : Q*D≤U := by
    refine hmarg.trans ?_
    exact mul_le_of_le_one_right (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hSpos : S⊆Icc 1 (Nat.floor (2*U)) := by
    intro n hn
    exact mem_Icc.mpr ⟨(carrier_bounds hU (hS hn)).1,(mem_Icc.mp (hS hn)).2⟩
  let Qs := finiteCarrier Q
  let Ds := finiteCarrier D
  let Rs := finiteCarrier R
  let F := block S Qs Ds Rs alpha eta psi
  let main := mainBlock S Qs Ds Rs alpha eta psi
  let var := varianceBlock S Qs Ds Rs alpha eta psi
  have hE1 : ‖F (modMask L)‖≤9216*(3:ℝ)^24*U^2/(Q*D*(Real.log x)^A) := by
    change ‖block S (finiteCarrier Q) (finiteCarrier D) (finiteCarrier R)
      alpha eta psi (modMask L)‖≤_
    rw [finite_block_modMask_eq]
    exact hmod U S alpha Q D R hU hS hQ hD hR hQx hDx hRx hQD psi eta ha hpsi heta
  have hE2 : ‖F (alphaMask L)‖≤160*(3:ℝ)^7*U^2/(Q*D*(Real.log x)^A) :=
    halpha U Q D R hU hQ hD hR hUx hDx hRx hmarg S L hSpos hcut alpha psi eta ha hpsi heta
  have hE3 : ‖F (nearMask L T)‖≤96*(3:ℝ)^24*U^2/(Q*D*(Real.log x)^A) := by
    have ha' : ∀ n∈S,‖(‖alpha n‖:ℂ)‖≤1 := by
      intro n hn
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using ha n hn
    have hpsi' : ∀ q∈finiteCarrier Q,abs (abs (psi q))≤1 := by
      intro q hq
      simpa only [abs_abs] using hpsi q hq
    have heta' : ∀ d∈finiteCarrier D,∀ r∈finiteCarrier R,
        ‖(‖eta d r‖:ℂ)‖≤tau d*tau r := by
      intro d hd r hr
      change ‖(‖eta d r‖:ℂ)‖≤(d.divisors.card:ℝ)*(r.divisors.card:ℝ)
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using heta d hd r hr
    refine (block_norm_le_abs_supermask S Qs Ds Rs alpha eta psi
      (nearMask L T) (fun _ _ _ n m=>|(m:ℝ)-(n:ℝ)|≤T)
      (fun ell r s n m hh=> (show |(m:ℝ)-(n:ℝ)|<T from hh.2.2).le)).trans ?_
    rw [finite_block_nearClosed_eq]
    exact hnear U S (fun n=>(‖alpha n‖:ℂ)) Q D R hU hS hQ hD hR hQx hDx hRx hmarg
      (fun q=>|psi q|) (fun d r=>(‖eta d r‖:ℂ)) ha' hpsi' heta'
  have he : main+var = F (cleanMask L T)+F (modMask L)+F (alphaMask L)+F (nearMask L T) :=
    block_clean_restoration_identity S Qs Ds Rs alpha eta psi
      (fun q hq=>(carrier_bounds hQ hq).1) (fun d hd=>(carrier_bounds hD hd).1) L T
  change ‖F (cleanMask L T)-(main+var)‖≤_
  rw [he,show F (cleanMask L T)-
      (F (cleanMask L T)+F (modMask L)+F (alphaMask L)+F (nearMask L T)) =
      -(F (modMask L)+F (alphaMask L)+F (nearMask L T)) by abel,norm_neg]
  calc
    _ ≤ ‖F (modMask L)+F (alphaMask L)‖+‖F (nearMask L T)‖ := norm_add_le _ _
    _ ≤ (‖F (modMask L)‖+‖F (alphaMask L)‖)+‖F (nearMask L T)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by
      calc
        _ ≤ 9216*(3:ℝ)^24*U^2/(Q*D*(Real.log x)^A)+
              160*(3:ℝ)^7*U^2/(Q*D*(Real.log x)^A)+
              96*(3:ℝ)^24*U^2/(Q*D*(Real.log x)^A) :=
          add_le_add (add_le_add hE1 hE2) hE3
        _ = _ := by ring

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The diagonal of the literal centered Gram block, before any
character decomposition. Same interval and original auxiliary r. -/
def centeredEnergy (S : Finset ℕ) (alpha : ℕ→ℂ) (ell r : ℕ) : ℝ :=
  ∑ b∈unitClasses ell,‖centeredMass S alpha ell r b‖^2

/-- Elementary bound required by the last sentence of ana:filtered-BDH.
No prime, SW, or character large-sieve hypothesis is used here. The
actual primitive center is subtracted, rather than counted twice. -/
theorem centeredEnergy_le (U : ℝ) (S : Finset ℕ) (alpha : ℕ→ℂ)
    (hU : 1≤U) (hS : S⊆finiteCarrier U) (ha : ∀ n∈S,‖alpha n‖≤1)
    (ell r : ℕ) (hell : 0<ell) (hellU : (ell:ℝ)≤U) :
    centeredEnergy S alpha ell r≤6*U^2/(ell:ℝ) := by
  have hfull : pairMass S alpha ell r r (fun _ _=>True)=finiteFullMass S alpha ell r r := by
    unfold pairMass finiteFullMass
    simp only [and_true]
  have hmain := full_pairMass_eq_main_add_centered S alpha hell r r
  rw [hfull] at hmain
  have hmass := near_mass_le U S alpha hU hS ha ell r r hell U (by linarith)
  rw [←fullMass_eq_near U S alpha hU hS ell r r] at hmass
  have hsum :
      (∑ b∈unitClasses ell,centeredMass S alpha ell r b*star (centeredMass S alpha ell r b)) =
      (centeredEnergy S alpha ell r:ℂ) := by
    unfold centeredEnergy
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro b _
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [hsum,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_add] at hmain
  have hre := congrArg Complex.re hmain
  simp only [Complex.ofReal_re] at hre
  have hnon : 0≤‖mass S alpha ell r‖^2/(ell.totient:ℝ) := by positivity
  have hphi : (0:ℝ)<ell := by exact_mod_cast hell
  have h1 : 1≤U/(ell:ℝ) := (le_div_iff₀ hphi).mpr (by simpa using hellU)
  have h2 : 2*U*(2*U/(ell:ℝ)+1)≤6*U^2/(ell:ℝ) := by
    calc
      _ ≤ 2*U*(3*(U/(ell:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [h1,show 2*U/(ell:ℝ)=2*(U/(ell:ℝ)) by ring]
      _ = _ := by ring
  calc
    _ ≤ (finiteFullMass S alpha ell r r).re := by linarith only [hre,hnon]
    _ ≤ ‖finiteFullMass S alpha ell r r‖ := Complex.re_le_norm _
    _ ≤ _ := hmass.trans h2

/-- The exact fixed-order divisor moment of the elementary centered
variance. This is the nonnegative second factor of the Cauchy step
in ana:filtered-BDH, not an x^epsilon replacement. -/
theorem centeredEnergy_divisorMoment_le (U H : ℝ) (S : Finset ℕ) (alpha : ℕ→ℂ)
    (hU : 1≤U) (hH : 1≤H) (hHU : H≤U) (hS : S⊆finiteCarrier U)
    (ha : ∀ n∈S,‖alpha n‖≤1) (r j : ℕ) :
    (∑ ell∈Ioc 0 (Nat.floor H),tau ell^j*centeredEnergy S alpha ell r)≤
      6*U^2*(1+Real.log H)^(2^j) := by
  have htau (ell : ℕ) (he : ell∈Ioc 0 (Nat.floor H)) :
      tau ell^j≤(fouvryTau (2^j) ell:ℝ) := by
    have hp := fouvryTau_pow_le 2 j (mem_Ioc.mp he).1.ne'
    rw [fouvryTau_two] at hp
    unfold tau
    exact_mod_cast hp
  calc
    _ ≤ ∑ ell∈Ioc 0 (Nat.floor H),tau ell^j*(6*U^2/(ell:ℝ)) := by
      apply sum_le_sum
      intro ell he
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (tau_nonneg _) _)
      exact centeredEnergy_le U S alpha hU hS ha ell r (mem_Ioc.mp he).1
        ((show (ell:ℝ)≤(Nat.floor H:ℝ) by exact_mod_cast (mem_Ioc.mp he).2).trans
          ((Nat.floor_le (by linarith)).trans hHU))
    _ ≤ ∑ ell∈Ioc 0 (Nat.floor H),(6*U^2)*((fouvryTau (2^j) ell:ℝ)/(ell:ℝ)) := by
      apply sum_le_sum
      intro ell he
      calc
        _ = (6*U^2)*(tau ell^j/(ell:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (htau ell he) (Nat.cast_nonneg _)) (by positivity)
    _ = (6*U^2)*(∑ ell∈Ioc 0 (Nat.floor H),(fouvryTau (2^j) ell:ℝ)/(ell:ℝ)) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_fouvryTau_div_le_real (2^j) hH) (by positivity)

/-- Fixed divisor weights are transferred from the unweighted BDH
sum by one exact Cauchy inequality. The right hand side retains that
actual unweighted sum: the theorem does not assume or prove the
missing conductor saving itself. -/
theorem centeredEnergy_weighted_BDH_transfer (U H : ℝ) (S : Finset ℕ) (alpha : ℕ→ℂ)
    (hU : 1≤U) (hH : 1≤H) (hHU : H≤U) (hS : S⊆finiteCarrier U)
    (ha : ∀ n∈S,‖alpha n‖≤1) (r w : ℕ) :
    (∑ ell∈Ioc 0 (Nat.floor H),tau ell^w*centeredEnergy S alpha ell r)^2≤
      (∑ ell∈Ioc 0 (Nat.floor H),centeredEnergy S alpha ell r)*
        (6*U^2*(1+Real.log H)^(2^(2*w))) := by
  let I := Ioc 0 (Nat.floor H)
  let E := fun ell => centeredEnergy S alpha ell r
  have hE (ell : ℕ) : 0≤E ell := sum_nonneg (fun _ _=>sq_nonneg _)
  have hcs : (∑ ell∈I,tau ell^w*E ell)^2≤
      (∑ ell∈I,E ell)*(∑ ell∈I,tau ell^(2*w)*E ell) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul I
    · exact fun ell _=>hE ell
    · exact fun ell _=>mul_nonneg (pow_nonneg (tau_nonneg _) _) (hE ell)
    · intro ell _
      rw [pow_mul]
      ring_nf
      exact le_rfl
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (centeredEnergy_divisorMoment_le U H S alpha hU hH hHU hS ha r (2*w))
    (sum_nonneg (fun ell _=>hE ell)))

end
end ImbalancedChen.Part3.M001
