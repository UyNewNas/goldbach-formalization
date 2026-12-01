import ImbalancedChen.Part3DistributionTargets
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Data.Finset.NatDivisors

/-! 1106 analytic appendix, ana:gram / ana:clean-set, audit M-001.
Pay the near-diagonal deletion in the FULL zero-frequency sum, before
using the simplified clean-set kernel. The actual q,d,r,s labels, both
coprime conditions, and complex coefficients are retained. The fixed
divisor moments are averaged, not replaced by a pointwise subpower. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private def tau (n : ℕ) : ℝ := (n.divisors.card : ℝ)

private theorem tau_nonneg (n : ℕ) : 0≤tau n := Nat.cast_nonneg _

private theorem tau_mul (m n : ℕ) : tau (m*n)≤tau m*tau n := by
  have hh : (m*n).divisors.card≤m.divisors.card*n.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  unfold tau
  exact_mod_cast hh

private theorem carrier_bounds {X : ℝ} (hX : 1≤X) {n : ℕ}
    (hn : n∈factorCarrier X) : 0<n ∧ X≤(n:ℝ) ∧ (n:ℝ)≤2*X := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hlo : X≤(n:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hl)
  have hn1 : 1≤n := by exact_mod_cast hX.trans hlo
  exact ⟨by omega,hlo,(show (n:ℝ)≤(Nat.floor (2*X):ℝ) by exact_mod_cast hu).trans
    (Nat.floor_le (by linarith))⟩

private theorem carrier_tau_moment {X : ℝ} (hX : 1≤X) (j : ℕ) :
    (∑ n∈factorCarrier X,tau n^j)≤2*X*(1+Real.log (2*X))^(2^j-1) := by
  have hsub : factorCarrier X⊆Ioc 0 (Nat.floor (2*X)) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(carrier_bounds hX hn).1,(mem_Icc.mp hn).2⟩
  calc
    _ ≤ ∑ n∈Ioc 0 (Nat.floor (2*X)),tau n^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => pow_nonneg (tau_nonneg n) _)
    _ ≤ _ := by
      simpa only [tau,fouvryTau_two] using
        (sum_fouvryTau_pow_le_real (k:=2) (by norm_num) j (x:=2*X) (by linarith))

/-- Literal full Gram factor phi(ell)c_ell(r,s), prior to clean-set
simplification. It includes all shared primes. -/
def principalGramWeight (ell r s : ℕ) : ℝ :=
  (Nat.totient ell:ℝ)*(Nat.totient (ell*r*s):ℝ)/
    ((ell:ℝ)*(r:ℝ)*(s:ℝ)*(Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ))

private theorem gram_nonneg (ell r s : ℕ) : 0≤principalGramWeight ell r s := by
  unfold principalGramWeight
  positivity

/-- Pointwise bound with fixed divisor weights; no pointwise subpower
is inserted into the subsequent logarithmic deletion. -/
private theorem gram_le {ell r s : ℕ} (hl : 0<ell) (hr : 0<r) (hs : 0<s) :
    principalGramWeight ell r s≤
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
  unfold principalGramWeight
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
def MediumAtom.principalNearMass (a : MediumAtom) (ell r s : ℕ) (T : ℝ) : ℂ :=
  ∑ n∈a.alphaCarrier,∑ m∈a.alphaCarrier,
    if Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T ∧
        Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s)
    then a.alpha n*star (a.alpha m) else 0

private theorem near_mass_le (a : MediumAtom) (hU : 1≤a.U)
    (ha : ∀ n∈a.alphaCarrier,‖a.alpha n‖≤1)
    (ell r s : ℕ) (hell : 0<ell) (T : ℝ) (hT : 0≤T) :
    ‖a.principalNearMass ell r s T‖≤2*a.U*(2*T/(ell:ℝ)+1) := by
  have hcard : (a.alphaCarrier.card:ℝ)≤2*a.U := by
    have hsub : a.alphaCarrier⊆Icc 1 (Nat.floor (2*a.U)) := by
      intro n hn
      have hh := mem_Icc.mp (mem_filter.mp hn).1
      have h1 : 1≤Nat.ceil a.U := by exact_mod_cast hU.trans (Nat.le_ceil a.U)
      exact mem_Icc.mpr ⟨h1.trans hh.1,hh.2⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    simp only [Nat.add_sub_cancel] at hc
    exact (show (a.alphaCarrier.card:ℝ)≤(Nat.floor (2*a.U):ℝ) by exact_mod_cast hc).trans
      (Nat.floor_le (by linarith))
  unfold MediumAtom.principalNearMass
  calc
    _ ≤ ∑ n∈a.alphaCarrier,(2*T/(ell:ℝ)+1) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ m∈a.alphaCarrier,if Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T then (1:ℝ) else 0 := by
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
        _ = ((a.alphaCarrier.filter (fun m => Nat.ModEq ell n m ∧ |(m:ℝ)-(n:ℝ)|≤T)).card:ℝ) := by
          rw [←sum_filter]
          simp
        _ ≤ _ := close_fibre_card _ ell n hell T hT
    _ = (a.alphaCarrier.card:ℝ)*(2*T/(ell:ℝ)+1) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- M-001 close-pair deletion in the complete zero-frequency q,d block.
Lambda_d(r) has its actual divisor-product bound; the proof sums the
fixed divisor powers over q,d,r,s. The common V*h0 factor is external.
The term +1 in the final estimate is the genuine endpoint allowance. -/
theorem principalNear_zeroFrequency_bound
    (a : MediumAtom) (Q D R T : ℝ) (hU : 1≤a.U)
    (hQ : 1≤Q) (hD : 1≤D) (hR : 1≤R) (hT : 0≤T)
    (psi : ℕ → ℝ) (eta : ℕ → ℕ → ℂ)
    (ha : ∀ n∈a.alphaCarrier,‖a.alpha n‖≤1)
    (hpsi : ∀ q∈factorCarrier Q, |psi q|≤1)
    (heta : ∀ d∈factorCarrier D,∀ r∈factorCarrier R,‖eta d r‖≤tau d*tau r) :
    ‖∑ q∈factorCarrier Q,∑ d∈factorCarrier D,∑ r∈factorCarrier R,∑ s∈factorCarrier R,
      (psi q:ℂ)*eta d r*star (eta d s)*(principalGramWeight (q*d) r s:ℂ)*
        a.principalNearMass (q*d) r s T‖ ≤
      32*a.U*(2*T/(Q*D)+1)*(1+Real.log (2*Q))^3*
        (1+Real.log (2*D))^15*(1+Real.log (2*R))^6 := by
  let K := 2*a.U*(2*T/(Q*D)+1)/(Q*D*R^2)
  have hK : 0≤K := by dsimp [K]; positivity
  have hterm (q d r s : ℕ) (hq : q∈factorCarrier Q) (hd : d∈factorCarrier D)
      (hr : r∈factorCarrier R) (hs : s∈factorCarrier R) :
      ‖(psi q:ℂ)*eta d r*star (eta d s)*(principalGramWeight (q*d) r s:ℂ)*
          a.principalNearMass (q*d) r s T‖≤
        K*(tau q^2*tau d^4*tau r^2*tau s^2) := by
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
    have hgram : principalGramWeight (q*d) r s≤
        tau q^2*tau d^2*tau r*tau s/(Q*D*R^2) := by
      refine (gram_le hqd hr0 hs0).trans ?_
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htau (tau_nonneg _)) (tau_nonneg _))
        (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (by unfold tau; positivity) (by positivity) hg
    have hnear : ‖a.principalNearMass (q*d) r s T‖≤2*a.U*(2*T/(Q*D)+1) :=
      (near_mass_le a hU ha _ _ _ hqd T hT).trans
        (mul_le_mul_of_nonneg_left
          (show 2*T/((q*d:ℕ):ℝ)+1≤2*T/(Q*D)+1 by
            have hh := div_le_div_of_nonneg_left (show 0≤2*T by positivity) (show 0<Q*D by positivity) hell
            linarith only [hh])
          (by positivity))
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (gram_nonneg _ _ _)]
    calc
      _ ≤ 1*(tau d*tau r)*(tau d*tau s)*
            (tau q^2*tau d^2*tau r*tau s/(Q*D*R^2))*(2*a.U*(2*T/(Q*D)+1)) := by
        gcongr <;> first
          | exact hpsi q hq
          | exact heta d hd r hr
          | exact heta d hd s hs
          | exact hgram
          | exact hnear
          | exact gram_nonneg _ _ _
          | unfold tau; positivity
      _ = _ := by dsimp [K]; ring
  have hsum :
      ‖∑ q∈factorCarrier Q,∑ d∈factorCarrier D,∑ r∈factorCarrier R,∑ s∈factorCarrier R,
        (psi q:ℂ)*eta d r*star (eta d s)*(principalGramWeight (q*d) r s:ℂ)*
          a.principalNearMass (q*d) r s T‖ ≤
        K*((∑ q∈factorCarrier Q,tau q^2)*(∑ d∈factorCarrier D,tau d^4)*
          (∑ r∈factorCarrier R,tau r^2)^2) := by
    calc
      _ ≤ ∑ q∈factorCarrier Q,∑ d∈factorCarrier D,∑ r∈factorCarrier R,∑ s∈factorCarrier R,
          K*(tau q^2*tau d^4*tau r^2*tau s^2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun s hs => hterm q d r s hq hd hr hs)
      _ = _ := by
        let Qs := factorCarrier Q
        let Ds := factorCarrier D
        let Rs := factorCarrier R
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
end ImbalancedChen.Part3
