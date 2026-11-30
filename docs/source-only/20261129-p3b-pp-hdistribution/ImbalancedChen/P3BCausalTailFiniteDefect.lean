import ImbalancedChen.P3BCausalTailRootDensity
import ImbalancedChen.ActualSmallRosserDensity
import ImbalancedChen.RoughPowerParameters
import MathlibNt.SieveTheory.LiLiuPrereqWFIntervalDensity

/-! Actual finite lower Rosser deficit, including small-minimum primes.
Use the existing exhaustive-depth Suzuki estimate only in its licensed
moving range, and the already proved finite tilt outside that range. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

def deficit (N cap : ℕ) (w L : ℝ) : ℝ :=
  actualSmallEulerProduct N cap w - actualSmallRosserMinusDensity N cap w L

private def carrier (N cap : ℕ) (w : ℝ) := actualSmallPrimeFinset N cap w
private def density (N : ℕ) := primeDensity (progressionOmega N)

private theorem density_mult (N : ℕ) : (density N).IsMultiplicative :=
  primeDensity_isMultiplicative (progressionOmega_isMultiplicative N)

private theorem carrier_prime (N cap : ℕ) (w : ℝ) :
    ∀ p∈carrier N cap w,p.Prime :=
  actualSmallPrimeFinset_prime N cap w

private theorem density_range (N cap : ℕ) (w : ℝ) (he : Even N) :
    ∀ p∈carrier N cap w, 0≤density N p ∧ density N p<1 := by
  intro p hp
  have h := actualSmallPrimeFinset_odd_of_even he hp
  exact progressionOmega_prime_nonneg_lt_one N h.1 h.2

theorem deficit_eq (N cap : ℕ) {w L : ℝ} (hwL : w≤L) (hL : 1<L) :
    deficit N cap w L =
      lowerDensityDefect L (density N) ((carrier N cap w).sort (·≤·)) := by
  have h := lowerWeight_density_eq_euler_sub_defect (carrier N cap w)
    hL (carrier_prime N cap w)
    (fun p hp => ((mem_actualSmallPrimeFinset.mp hp).2.2.2).trans_le hwL)
    (density_mult N)
  have hd : (∑ d∈((carrier N cap w).prod id).divisors,
      lowerWeight ((carrier N cap w).prod id) L d * density N d) =
      actualSmallRosserMinusDensity N cap w L := by
    exact actualSmallRosserSupport_sourceDensity_eq N cap w (actualSmallRosserMinus N cap w L)
  have hV : (∏ p∈carrier N cap w, (1-density N p)) = actualSmallEulerProduct N cap w :=
    actualSmallEulerProduct_eq_source N cap w
  rw [hd,hV] at h
  unfold deficit
  linarith

theorem deficit_nonneg (N cap : ℕ) {w L : ℝ} (he : Even N) (hwL : w≤L) (hL : 1<L) :
    0≤deficit N cap w L := by
  rw [deficit_eq N cap hwL hL]
  apply lowerDensityDefect_nonneg
  intro p hp
  have h := density_range N cap w he p (by simpa using hp)
  exact ⟨h.1,h.2.le⟩

/-- The whole finite defect at the exact real quotient L and cutoff w.
Constants precede the target, cutoff, real level, and enumeration cap. -/
theorem exists_deficit_moving_exp :
    ∃ A B K : ℝ, 0<A ∧ 0<B ∧ 2≤K ∧
      ∀ N cap : ℕ, Even N → ∀ w L : ℝ, 1<w → w≤L → 1<L →
        let s := roundedSieveCoordinate L w;
        2 ≤ s → s^13≤Real.log (⌈L⌉₊:ℝ) →
        Real.exp 1≤Real.log (⌈L⌉₊:ℝ) →
        deficit N cap w L ≤ actualSmallEulerProduct N cap w *
          (A*Real.exp (-s)+B*Real.exp (Real.sqrt K)*Real.exp (-s)*
            (Real.log (⌈L⌉₊:ℝ))^(-(1/3:ℝ))) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := exists_actualT_exp_bound
  obtain ⟨K,hK,hdim⟩ := exists_progressionOmega_dimensionOneProductBound
  refine ⟨A,B,max K 2,hA,hB,le_max_right _ _,?_⟩
  intro N cap he w L hw hwL hL s hs hb hlog
  let P := carrier N cap w
  let S := densityBoundingSieve P (carrier_prime N cap w) (density N)
    (density_mult N) (density_range N cap w he)
  let T := nonzeroDensityPrimes P (density N)
  let R := ⌈L⌉₊
  have hcut : ∀ p∈P,(p:ℝ)<w :=
    fun p hp => (mem_actualSmallPrimeFinset.mp hp).2.2.2
  have hR : 2≤R := by
    have h := Nat.lt_ceil.mpr (by simpa using hL : ((1:ℕ):ℝ)<L)
    omega
  have hz : 2≤⌈w⌉₊ := by
    have h := Nat.lt_ceil.mpr (by simpa using hw : ((1:ℕ):ℝ)<w)
    omega
  have hdim' : DimensionOneProductBound P (density N) (max K 2) :=
    dimensionOneProductBound_mono
      (hdim N P (fun p hp=>actualSmallPrimeFinset_odd_of_even he hp))
      (le_max_left _ _)
  have hlocal : HasDimensionOneLocalProductBound S (max K 2) :=
    densityBoundingSieve_hasDimensionOneLocalProductBound P (carrier_prime N cap w)
      (density N) (density_mult N) (density_range N cap w he) (by linarith [le_max_right K 2]) hdim'
  have hdom : s∈KappaOneModel.parityDomain 2 (2*(T.card+1)) := by
    unfold KappaOneModel.parityDomain
    split_ifs <;> simp_all only [Set.mem_Ioi,Set.mem_Ici] <;> omega
  have hcoord : (R:ℝ)^(1/s)=w := roundedSieveCoordinate_cutoff hL hw
  have hV : suzukiVProduct S (⌈w⌉₊:ℝ)=actualSmallEulerProduct N cap w := by
    rw [densityBoundingSieve_suzukiVProduct P (carrier_prime N cap w) (density N)
      (density_mult N) (density_range N cap w he) hcut]
    exact actualSmallEulerProduct_eq_source N cap w
  have hdef := (densityDefects_eq_suzukiActualT P (carrier_prime N cap w)
    (density N) (density_mult N) (density_range N cap w he) hL hwL hcut).1
  have hmain := hbound S (max K 2) (2*(T.card+1)) R s
    (le_max_right _ _) hlocal (by omega) hR hs hdom hb hlog
    (by rwa [hcoord])
  rw [hcoord,hV] at hmain
  rw [deficit_eq N cap hwL hL]
  exact hdef.trans_le hmain

/-- Exact real reparameterization; no rounding of the physical cap. -/
private theorem reparameterize {w L : ℝ} (hw : 1<w) (hL : 1<L) :
    let eps := Real.log w / Real.log L
    let D := L^(1/eps)
    0<eps ∧ D^eps=L ∧ D^(eps^2)=w := by
  dsimp only
  let eps := Real.log w / Real.log L
  have he : 0<eps := div_pos (Real.log_pos hw) (Real.log_pos hL)
  have hL0 : 0<L := zero_lt_one.trans hL
  refine ⟨he,?_,?_⟩
  · rw [← Real.rpow_mul hL0.le, one_div,inv_mul_cancel₀ he.ne',Real.rpow_one]
  · rw [← Real.rpow_mul hL0.le,show 1/eps*eps^2=eps by field_simp]
    rw [Real.rpow_def_of_pos hL0]
    change Real.exp (Real.log L*(Real.log w/Real.log L))=w
    rw [show Real.log L*(Real.log w/Real.log L)=Real.log w by field_simp [(Real.log_pos hL).ne'],Real.exp_log (zero_lt_one.trans hw)]

/-- The complementary finite tilt estimate pays *all* small-minimum
boundaries. It has a polynomial inverse-Euler cost and exponential
decay in the unrounded log ratio. -/
theorem exists_deficit_tilt :
    ∃ C : ℝ, 0<C ∧ ∀ N cap : ℕ, Even N →
      ∀ w L : ℝ, 2<w → 2≤L → w≤L →
        deficit N cap w L ≤ actualSmallEulerProduct N cap w *
          (Real.exp (3-Real.log L/Real.log w)/4*(C*Real.log w)^4) := by
  obtain ⟨K,hK,hdim⟩ := exists_progressionOmega_dimensionOneProductBound
  let C := (1+K/Real.log 2)/Real.log 2
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N cap he w L hw hL hwL
  have hL1 : 1<L := by linarith
  have hw1 : 1<w := by linarith
  let eps := Real.log w/Real.log L
  let D := L^(1/eps)
  obtain ⟨heps,hDL,hDw⟩ := reparameterize hw1 hL1
  change 0<eps at heps
  change D^eps=L at hDL
  change D^(eps^2)=w at hDw
  have he1 : eps≤1 := (div_le_one (Real.log_pos hL1)).mpr
    (Real.log_le_log (by linarith) hwL)
  have hD : 2≤D := hL.trans (by
    change L ≤ L^(1/eps)
    calc
      L = L^(1:ℝ) := (Real.rpow_one L).symm
      _ ≤ L^(1/eps) := Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((le_div_iff₀ heps).mpr (by simpa using he1)))
  let P := carrier N cap w
  have hP : geometricSmallPrimes P D eps=P := by
    dsimp only [P,carrier]
    rw [←hDw]
    exact geometricSmallPrimes_actualSmallPrimeFinset N cap D eps
  have hdimP := hdim N P (fun p hp => actualSmallPrimeFinset_odd_of_even he hp)
  have hfilter : P.filter (fun p : ℕ => p.Prime ∧ 2≤(p:ℝ) ∧ (p:ℝ)<w)=P := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have h := actualSmallPrimeFinset_odd_of_even he hp
    exact ⟨h.1,by exact_mod_cast h.1.two_le,(mem_actualSmallPrimeFinset.mp hp).2.2.2⟩
  have hInv := hdimP 2 w (by norm_num) hw
  rw [hfilter,Finset.prod_inv_distrib] at hInv
  have hInv' : (∏ p∈P, (1-density N p))⁻¹ ≤ C*Real.log w := by
    change (∏ p∈P, (1-density N p))⁻¹ ≤ Real.log w/Real.log 2*(1+K/Real.log 2) at hInv
    calc
      _ ≤ _ := hInv
      _ = C*Real.log w := by unfold C; ring
  have ht := (smallDensityDefects_le_normalized_product P hD heps
    (P.sort (·≤·)) (P.sort_nodup _)
    (fun p hp=>by rw [hP]; simpa using hp)
    (fun p hp=>density_range N cap w he p (by simpa using hp))
    (by simpa only [Finset.sort_toFinset] using hInv')).1
  rw [hDL,Finset.sort_toFinset] at ht
  have heq : 1/eps=Real.log L/Real.log w := by
    dsimp [eps]
    field_simp
  rw [heq] at ht
  rw [deficit_eq N cap hwL hL1]
  have hV : (∏ p∈P, (1-density N p))=actualSmallEulerProduct N cap w :=
    actualSmallEulerProduct_eq_source N cap w
  rw [hV] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
      (div_nonneg (Real.exp_pos _).le (by norm_num)))
    (actualSmallEulerProduct_pos N cap w he).le)

private theorem poly_exp_half_bound {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    s^n*Real.exp (-s/2) ≤ (2:ℝ)^n*(n.factorial:ℝ) := by
  have hf : (0:ℝ)<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp : (0:ℝ)<(2:ℝ)^n := by positivity
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (x:=s/2) (by positivity) n)
  rw [div_pow] at h
  have hh := (div_le_iff₀ hp).mp h
  calc
    _ ≤ (Real.exp (s/2)*(n.factorial:ℝ)*(2:ℝ)^n)*Real.exp (-s/2) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = (2:ℝ)^n*(n.factorial:ℝ)*(Real.exp (s/2)*Real.exp (-s/2)) := by ring
    _ = _ := by rw [←Real.exp_add,show s/2 + -s/2=0 by ring,Real.exp_zero,mul_one]

/-- The rounded level costs at most a factor two in the log ratio. -/
private theorem rounded_log_le_two {L : ℝ} (hL : 2≤L) :
    Real.log (⌈L⌉₊:ℝ) ≤ 2*Real.log L := by
  have hc := Nat.ceil_lt_add_one (show 0≤L by linarith)
  have hl : (⌈L⌉₊:ℝ) ≤ L^2 := by nlinarith
  calc
    _ ≤ Real.log (L^2) := Real.log_le_log (by positivity) hl
    _ = _ := by rw [Real.log_pow]; norm_num

/-- A SINGLE constant gives a uniform finite inverse-square relative
deficit for every admissible moving s>=2, including arbitrarily tiny
logarithmic prime coordinates. Outside Suzuki's moving range, its
failure implies log w<s^12 and the finite tilt supplies s^48 exp(-s/2).
No compact-parameter lower cutoff is needed. -/
theorem exists_deficit_uniform_inv_square :
    ∃ C : ℝ, 0<C ∧ ∀ N cap : ℕ, Even N →
      ∀ w L : ℝ, 2<w → 2≤L → w≤L →
        let s := roundedSieveCoordinate L w;
        2 ≤ s → Real.exp 1≤Real.log (⌈L⌉₊:ℝ) →
        deficit N cap w L ≤ actualSmallEulerProduct N cap w*(C/s^2) := by
  obtain ⟨A,B,K,hA,hB,hK,hmove⟩ := exists_deficit_moving_exp
  obtain ⟨T,hT,htilt⟩ := exists_deficit_tilt
  let C1 := (A+B*Real.exp (Real.sqrt K))*(2^2*(Nat.factorial 2:ℝ))
  let C2 := Real.exp 3/4*T^4*((2:ℝ)^50*(Nat.factorial 50:ℝ))
  have hC1 : 0<C1 := by dsimp [C1]; positivity
  have hC2 : 0<C2 := by dsimp [C2]; positivity
  refine ⟨C1+C2,add_pos hC1 hC2,?_⟩
  intro N cap he w L hw hL hwL s hs hlog
  have hL1 : 1<L := by linarith
  have hw1 : 1<w := by linarith
  have hs0 : 0<s := by linarith
  have hss : 0<s^2 := by positivity
  have hV : 0≤actualSmallEulerProduct N cap w := (actualSmallEulerProduct_pos N cap w he).le
  by_cases hb : s^13≤Real.log (⌈L⌉₊:ℝ)
  · have hm := hmove N cap he w L hw1 hwL hL1 hs hb hlog
    have hlog1 : 1≤Real.log (⌈L⌉₊:ℝ) :=
      (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ)≤1)).trans hlog
    have hrpow := Real.rpow_le_one_of_one_le_of_nonpos hlog1
      (by norm_num : (-(1/3:ℝ))≤0)
    have hExp : Real.exp (-s)≤Real.exp (-s/2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hquad := (le_div_iff₀ hss).mpr (by
      calc
        Real.exp (-s)*s^2 ≤ Real.exp (-s/2)*s^2 :=
          mul_le_mul_of_nonneg_right hExp (sq_nonneg _)
        _ ≤ (2:ℝ)^2*(Nat.factorial 2:ℝ) := by rw [mul_comm]; exact poly_exp_half_bound hs0.le 2)
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ hV
    calc
      _ ≤ (A+B*Real.exp (Real.sqrt K))*Real.exp (-s) := by
        have hpos : 0≤B*Real.exp (Real.sqrt K)*Real.exp (-s) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hrpow hpos]
      _ ≤ (A+B*Real.exp (Real.sqrt K))*((2:ℝ)^2*(Nat.factorial 2:ℝ)/s^2) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = C1/s^2 := by unfold C1; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hss.le
  · have ht := htilt N cap he w L hw hL hwL
    have hlogw : 0<Real.log w := Real.log_pos hw1
    have hcoord : s*Real.log w=Real.log (⌈L⌉₊:ℝ) :=
      (div_mul_cancel₀ _ hlogw.ne')
    have hsmall : Real.log w ≤ s^12 := by
      apply (mul_le_mul_iff_left₀ hs0).mp
      have hb' : Real.log (⌈L⌉₊:ℝ) < s^13 := lt_of_not_ge hb
      rw [←hcoord] at hb'
      calc
        Real.log w*s ≤ s^13 := by simpa only [mul_comm (Real.log w) s] using hb'.le
        _ = s^12*s := by ring
    have hhalf : s/2≤Real.log L/Real.log w := by
      apply (le_div_iff₀ hlogw).mpr
      nlinarith only [hcoord,rounded_log_le_two hL]
    have hexp : Real.exp (3-Real.log L/Real.log w) ≤ Real.exp (3-s/2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow : (T*Real.log w)^4≤T^4*s^48 := by
      calc
        _ ≤ (T*s^12)^4 := by gcongr
        _ = _ := by rw [mul_pow,←pow_mul]
    have hhigh : Real.exp (3-Real.log L/Real.log w)/4*(T*Real.log w)^4 ≤
        Real.exp 3/4*T^4*(s^48*Real.exp (-s/2)) := by
      calc
        _ ≤ Real.exp (3-s/2)/4*(T^4*s^48) := by gcongr
        _ = _ := by rw [show 3-s/2=3+(-s/2) by ring,Real.exp_add]; ring
    have hh : s^48*Real.exp (-s/2) ≤ ((2:ℝ)^50*(Nat.factorial 50:ℝ))/s^2 := by
      apply (le_div_iff₀ hss).mpr
      calc
        _ = s^50*Real.exp (-s/2) := by ring
        _ ≤ _ := poly_exp_half_bound hs0.le 50
    apply ht.trans
    apply mul_le_mul_of_nonneg_left _ hV
    calc
      _ ≤ _ := hhigh
      _ ≤ Real.exp 3/4*T^4*(((2:ℝ)^50*(Nat.factorial 50:ℝ))/s^2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = C2/s^2 := by unfold C2; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hss.le

end
end ImbalancedChen.P3BCausalTailBV
