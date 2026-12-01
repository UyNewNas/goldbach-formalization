import ImbalancedChen.P3BActualModulusRankSplit
import ImbalancedChen.Part3E1MediumMargins
import ImbalancedChen.Part3FactorFiberDivisor
import Mathlib.NumberTheory.Bertrand
import Batteries.Tactic.OpenPrivate

/-! F038/F042 audit. The global carrier exponent 299/500 cannot be
used as the factorization exponent of the restricted medium theorem.
The first three gates already force the cap 153/256 (with strict
sigma saving). In particular the inactive compact fallback requires
a genuine arithmetic licence, not only its full-square tests. -/
namespace ImbalancedChen.P3BActualFallbackLicence
noncomputable section
open Classical Filter Finset Part3 P3BActualModulusRankSplit
open scoped BigOperators Topology List
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Part3.ActualCompactAllRankSupport
open private logCoord_mul logCoord_pow logCoord_rpow logCoord_scale logCoord_lt_iff from ImbalancedChen.Part3E1MediumMargins

/-- F038's first three inequalities imply the necessary modulus
cap, with the moving-residue constant retained exactly. -/
theorem medium_factor_product_lt
    {B : ℕ} {sigma kap c0 : ℝ} {d : MediumAtom}
    (hc0 : 0 < c0) (hd : MediumAdmissible B sigma kap c0 d) :
    d.Q1*d.Q2*d.Q3 < c0^(-7/256:ℝ)*d.scale^(153/256-23*sigma/4) := by
  obtain ⟨hU,hV,hQ1,hQ2,hQ3,hscale,hres,_,h1,h2,h3,_⟩ := hd
  have hx : 1 < d.scale :=
    (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hscale
  have hx0 := zero_lt_one.trans hx
  have hU0 := zero_lt_one.trans_le hU
  have hQ10 := zero_lt_one.trans_le hQ1
  have hQ20 := zero_lt_one.trans_le hQ2
  have hQ30 := zero_lt_one.trans_le hQ3
  have ha0 : 0 < (d.residue.natAbs:ℝ) := (mul_pos hc0 hx0).trans_le hres
  have ha := div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hc0 hx0) hres)
    (Real.log_pos hx).le
  change d.logScaleCoord (c0*d.scale) ≤ d.logScaleCoord (d.residue.natAbs:ℝ) at ha
  rw [logCoord_mul d hc0 hx0,logCoord_scale d hx] at ha
  have hl₁ := (logCoord_lt_iff d hx hQ10 (by positivity)).mpr h1
  have hl₂ := (logCoord_lt_iff d hx (by positivity) (by positivity)).mpr h2
  have hl₃ := (logCoord_lt_iff d hx (by positivity) (by positivity)).mpr h3
  simp (disch := positivity) only [logCoord_mul,logCoord_pow,logCoord_rpow,logCoord_scale d hx,mul_one] at hl₁ hl₂ hl₃
  norm_num at hl₂ hl₃ ha
  apply (logCoord_lt_iff d hx (by positivity) (by positivity)).mp
  simp (disch := positivity) only [logCoord_mul,logCoord_rpow,logCoord_scale d hx,mul_one]
  linarith only [hl₁,hl₂,hl₃,ha]

/-- This bound applies to every physical modulus in the three-factor
carrier, including the dyadic endpoint factor of eight. -/
theorem medium_physical_modulus_lt
    {B : ℕ} {sigma kap c0 : ℝ} {d : MediumAtom}
    (hc0 : 0 < c0) (hd : MediumAdmissible B sigma kap c0 d)
    {q : ℕ} (hq : q∈d.physicalFactorModuli) :
    (q:ℝ) < 8*c0^(-7/256:ℝ)*d.scale^(153/256-23*sigma/4) := by
  have hmem := d.physicalFactorModuli_subset_cap hd hq
  have hcap : (q:ℝ) ≤ d.physicalFactorCap :=
    (show (q:ℝ) ≤ (Nat.floor d.physicalFactorCap:ℝ) by exact_mod_cast (mem_Ioc.mp hmem).2).trans
      (Nat.floor_le (zero_le_one.trans (d.one_le_physicalFactorCap hd)))
  have h := mul_lt_mul_of_pos_left (medium_factor_product_lt hc0 hd) (by norm_num : (0:ℝ)<8)
  unfold MediumAtom.physicalFactorCap at hcap
  nlinarith only [hcap,h]

/-- Uniformly for a bounded-multiple local scale, an exponent strictly
larger than 153/256 cannot enter ANY of the restricted medium atoms.
This is a necessary support condition, not an estimate of their error. -/
theorem eventually_medium_excludes_above_cap
    {c0 C delta : ℝ} (hc0 : 0<c0) (hC : 0<C) (hdelta : 153/256<delta) :
    ∀ᶠ N : ℕ in atTop, ∀ {B : ℕ} {sigma kap : ℝ} {d : MediumAtom},
      0 ≤ sigma → MediumAdmissible B sigma kap c0 d →
      d.scale≤C*(N:ℝ) →
      ∀ q∈d.physicalFactorModuli, (q:ℝ)<(N:ℝ)^delta := by
  let D := 8*c0^(-7/256:ℝ)*C^(153/256:ℝ)
  filter_upwards [eventually_const_mul_rpow_le_rpow (D+1) hdelta,
    eventually_ge_atTop (2:ℕ)] with N hPow hN
  intro B sigma kap d hsigma hd hscale q hq
  have hx : 1<d.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hd.2.2.2.2.2.1
  have hbound := medium_physical_modulus_lt hc0 hd hq
  have hP := Real.rpow_le_rpow_of_exponent_le hx.le
    (show 153/256-23*sigma/4 ≤ (153/256:ℝ) by linarith)
  have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  calc
    _ < 8*c0^(-7/256:ℝ)*d.scale^(153/256-23*sigma/4) := hbound
    _ ≤ 8*c0^(-7/256:ℝ)*d.scale^(153/256:ℝ) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ 8*c0^(-7/256:ℝ)*(C*(N:ℝ))^(153/256:ℝ) := by gcongr
    _ = D*(N:ℝ)^(153/256:ℝ) := by rw [Real.mul_rpow hC.le hNpos.le]; simp [D,mul_assoc]
    _ < (D+1)*(N:ℝ)^(153/256:ℝ) := by gcongr; linarith
    _ ≤ _ := hPow

/-- Every nonempty prefix is admitted by this literal policy. The
original reverse-history order is preserved in the induction. -/
private theorem valid_of_prefix_tests (policy : Bool→List ℕ→Bool)
    (chosen pre : List ℕ) (positive : Bool)
    (h : ∀ l : List ℕ, l <+: chosen → l≠[] →
      ∀ sign : Bool, policy sign (l.reverse++pre)=true) :
    FirstExitValidSelection policy pre positive chosen := by
  induction chosen generalizing pre positive with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_, ih (p::pre) (!positive) ?_⟩
    · simpa using h [p] ⟨ps,rfl⟩ (by simp) (!positive)
    · intro l hl hne sign
      obtain ⟨rest,hr⟩ := hl
      have hp : p::l <+: p::ps := ⟨rest,by simp [hr]⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        h (p::l) hp (by simp) sign

private theorem below_third_cutoff_inactive
    (e h : ℝ) (mesh N p0 p1 p2 : ℕ)
    (ht : primeHistoryLogCoordinates (N:ℝ) 3 [p2,p1,p0] 2 < h) :
    ¬actualExtendedThirdCompactActive e h mesh N [p2,p1,p0] := by
  rintro ⟨j,hj,hjown⟩
  have hh := (Finset.mem_filter.mp hj).2
  exact (not_lt_of_ge (hh.trans (hjown.1 2 (Set.mem_univ _)).1)) ht

/-- The omitted small-last-prime tail does not disable the actual
fallback coefficient. Every ordinary admissible decreasing word in
that tail whose first stop is admitted remains a nonzero rho modulus
(with its actual unit small factor). -/
theorem fallback_word_nonzero
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ)
    (hN : 1 < N) (heps : 0 < epsilon)
    (p0 p1 p2 : ℕ) (tail : List ℕ)
    (hsub : (p0::p1::p2::tail) <+ roughPrimeUniverse N (cap N)
      ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho))
    (hstop : actualExtendedThirdCompactFirstStop e mesh N [p0])
    (hthird : primeHistoryLogCoordinates (N:ℝ) 3 [p2,p1,p0] 2 < h)
    (hadm : ordinaryRosserPrefixAdmissible false ((N:ℝ)^(thirdPrefixTheta-2*e))
      (p0::p1::p2::tail).reverse) :
    rho e h epsilon mesh N cap (p0::p1::p2::tail).prod ≠ 0 := by
  let chosen := p0::p1::p2::tail
  let carrier := roughPrimeUniverse N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)
  let R := (N:ℝ)^(thirdPrefixTheta-2*e)
  let pol := actualExtendedThirdCompactUpperPolicy e h mesh N
  have hsort : chosen.Pairwise (· > ·) :=
    (roughPrimeUniverse_pairwise_gt N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)).sublist hsub
  have hprime : ∀ p∈chosen, p.Prime := fun p hp => mem_roughPrimeUniverse_prime (hsub.subset hp)
  have hvalid : FirstExitValidSelection pol [] true chosen := by
    apply valid_of_prefix_tests
    intro l hl hne sign
    simp only [List.append_nil]
    obtain ⟨rest,hr⟩ := hl
    have heq : rest.reverse++l.reverse=chosen.reverse := by rw [←List.reverse_append,hr]
    have hpr : ∀ p∈rest.reverse++l.reverse,p.Prime := by rw [heq]; simpa using hprime
    have hsr : (rest.reverse++l.reverse).Pairwise (· < ·) := by
      rw [heq,List.pairwise_reverse]
      exact hsort
    have hlocal := ordinaryRosserPrefixAdmissible_of_append false R rest.reverse l.reverse
      hpr hsr (heq.symm ▸ hadm)
    cases sign with
    | true => exact actualExtendedThirdCompactUpperPolicy_even e h mesh N _
    | false =>
      change actualExtendedThirdCompactUpperPolicy e h mesh N false l.reverse=true
      by_cases hs : l.length≤2
      · rw [actualExtendedThirdCompactUpperPolicy_through_two e h mesh N false _
          (by simpa only [List.length_reverse] using hs)]
        change decide (ordinaryRosserPrefixAdmissible false R l.reverse ∧
          (l.reverse.length=1 → actualExtendedThirdCompactFirstStop e mesh N l.reverse))=true
        rw [decide_eq_true_eq]
        refine ⟨hlocal,?_⟩
        intro hlen
        have hlen' : l.length=1 := by simpa only [List.length_reverse] using hlen
        obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen'
        rw [ha] at hr ⊢
        have hp : a=p0 := by
          change a::rest=p0::p1::p2::tail at hr
          exact (List.cons.inj hr).1
        simpa only [hp,List.reverse_singleton] using hstop
      · have hshape : ∃ ll : List ℕ, l=p0::p1::p2::ll := by
          cases l with
          | nil => contradiction
          | cons a as =>
            cases as with
            | nil => simp at hs
            | cons b bs =>
              cases bs with
              | nil => simp at hs
              | cons c cs =>
                change a::b::c::(cs++rest)=p0::p1::p2::tail at hr
                obtain ⟨rfl,rfl,rfl,_⟩ := (by simpa only [List.cons.injEq] using hr :
                  a=p0 ∧ b=p1 ∧ c=p2 ∧ cs++rest=tail)
                exact ⟨cs,rfl⟩
        obtain ⟨ll,rfl⟩ := hshape
        have hanc : rosserAncestor 3 (p0::p1::p2::ll).reverse=[p2,p1,p0] := by
          simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
          change rosserAncestor 3 (ll.reverse++[p2,p1,p0])=[p2,p1,p0]
          rw [rosserAncestor_append 3 ll.reverse [p2,p1,p0] (by simp)]
          simp [rosserAncestor]
        rw [actualExtendedThirdCompactUpperPolicy_inactive e h mesh N false _
          (by rw [hanc]; exact below_third_cutoff_inactive e h mesh N p0 p1 p2 hthird)]
        change decide (ordinaryRosserPrefixAdmissible false R (p0::p1::p2::ll).reverse ∧
          ((p0::p1::p2::ll).reverse.length=1 → actualExtendedThirdCompactFirstStop e mesh N (p0::p1::p2::ll).reverse))=true
        rw [decide_eq_true_eq]
        exact ⟨hlocal,by simp⟩
  have hd : chosen.prod∈roughCarrier e h epsilon mesh N cap := by
    unfold roughCarrier
    rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
      pol (actualExtendedThirdCompactUpperPolicy_even e h mesh N)]
    exact (mem_firstExitRetainedModuli_iff_validSelection pol carrier _).mpr ⟨chosen,hsub,hvalid,rfl⟩
  have hsmall : 1∈smallCarrier epsilon N cap := Nat.mem_divisors.mpr
    ⟨one_dvd _,actualSmallPrimeProduct_ne_zero _ _ _⟩
  have hL : (1:ℝ)<(N:ℝ)^epsilon := Real.one_lt_rpow (by exact_mod_cast hN) heps
  have hM := actualSmallPrimeProduct_ne_zero N (cap N) ((N:ℝ)^(epsilon^2))
  have hw : rankSmallWeight epsilon N cap chosen.prod.primeFactors.card 1=1 := by
    unfold rankSmallWeight actualSmallRosserPlus actualSmallRosserMinus
    split_ifs
    · exact upperWeight_one hM hL
    · exact lowerWeight_one hM hL
  have hEq := rho_at_pair e h epsilon mesh N cap hsmall hd
  change rho e h epsilon mesh N cap (1*chosen.prod)=
    (-1:ℝ)^chosen.prod.primeFactors.card*rankSmallWeight epsilon N cap chosen.prod.primeFactors.card 1 at hEq
  rw [one_mul,hw,mul_one] at hEq
  rw [hEq]
  positivity

end
end ImbalancedChen.P3BActualFallbackLicence

