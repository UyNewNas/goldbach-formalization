import ImbalancedChen.Part3ActualPositiveHolomorphicWeights
import ImbalancedChen.Part3OriginalNonzeroCuspOneSource
import ImbalancedChen.Part3PolynomialResidueDivisorBound
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute convergence jointly in the original positive physical
moduli and odd Bessel orders for the prescribed period-64 test. -/
noncomputable section
namespace ImbalancedChen.Part3.OriginalHolomorphicProjectionPrices20261112
open Complex
open scoped BigOperators
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest norm_e)
open OriginalNonzeroCuspOneSource20261102 (cuspOneMatrixSum
  cuspOneMatrixSum_eq_phase_mul_kloosterman)
open OriginalSmoothPoissonTail (inverseResidue kloosterman)
open ActualPositiveHolomorphicWeights20261112
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
  (completeKloosterman completeKloosterman_eq completeKloosterman_weil fouvryTau_two)

def qMark (N m h : ℕ) (d : ℕ+) : ℝ :=
  4 * Real.pi * Real.sqrt m * Real.sqrt h / (Real.sqrt N * (d : ℝ))

def arithmetic (N m h : ℕ) (d : ℕ+) : ℂ :=
  if good : N.Coprime (d : ℕ) then
    cuspOneMatrixSum N d good m h / ((Real.sqrt N * (d : ℝ) : ℝ) : ℂ)
  else 0

def oddTerm (Φ : ℝ → ℂ) (j : ℕ) (q : ℝ) : ℂ :=
  2 * ((2*j+1 : ℕ) : ℂ) * moment (2*j+1) Φ * intJ (2*j+1) q

def joint (N m h : ℕ) (Φ : ℝ → ℂ) (p : ℕ+ × ℕ) : ℂ :=
  arithmetic N m h p.1 * oddTerm Φ p.2 (qMark N m h p.1)

theorem weighted_moments (ell : D4→ℤ) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun j : ℕ => ((2*j+1:ℕ):ℝ)*‖moment (2*j+1) (spectralTest ell Y)‖) := by
  obtain ⟨K,hK,h⟩ := moment_factorial ell hY
  let x := 8*Y
  have he := (Real.summable_pow_div_factorial x).comp_injective
    (show Function.Injective (fun j : ℕ => 2*j) from by
      intro a b hab
      change 2*a = 2*b at hab
      omega)
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (he.mul_left (K*x))
  intro j
  calc
    _ ≤ ((2*j+1:ℕ):ℝ)*(K*x^(2*j+1)/((2*j+1).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (h _) (by positivity)
    _ = _ := by
      dsimp only [Function.comp_apply]
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      field_simp [(by positivity : (2*(j:ℝ)+1)≠0),
        (by exact_mod_cast (Nat.factorial_ne_zero (2*j)) : ((2*j).factorial:ℝ)≠0)]

private theorem expMass_mono {a b : ℝ} (ha : 0≤a) (hab : a≤b) : expMass a≤expMass b := by
  have S (x : ℝ) : Summable (fun k : ℕ => (x/2)^(2*k)/(k.factorial:ℝ)) := by
    simpa only [pow_mul] using Real.summable_pow_div_factorial ((x/2)^2)
  exact (S a).tsum_le_tsum (fun k => by gcongr) (S b)

/-- The constant is independent of the denominator and the odd order. -/
theorem odd_bessel_uniform {A : ℝ} (hA : 0≤A) :
    ∃ K : ℝ, 0≤K ∧ ∀ (d : ℕ+) (j : ℕ), ‖intJ (2*j+1) (A/(d:ℝ))‖ ≤ K/(d:ℝ) := by
  let b := fun n : ℕ => (A/2)^n/(n.factorial:ℝ)
  have sb : Summable b := Real.summable_pow_div_factorial _
  have hb (n : ℕ) : 0≤b n := by dsimp [b]; positivity
  refine ⟨(∑' n,b n)*expMass A,mul_nonneg (tsum_nonneg hb) (expMass_nonneg _),?_⟩
  intro d j
  have hd : 1≤(d:ℝ) := by exact_mod_cast d.2
  have hd0 : 0<(d:ℝ) := by linarith
  have hsmall : A/(d:ℝ)≤A := div_le_self hA hd
  let n := 2*j+1
  have hp : (d:ℝ)≤(d:ℝ)^n := by
    change _≤(d:ℝ)^(2*j+1)
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd (n:=2*j)) hd0.le
  have hs : ((A/(d:ℝ))/2)^n/(n.factorial:ℝ)≤b n/(d:ℝ) := by
    rw [show A/(d:ℝ)/2=(A/2)/(d:ℝ) by ring,div_pow]
    calc
      _ = b n/(d:ℝ)^n := by dsimp [b];ring
      _ ≤ _ := div_le_div_of_nonneg_left (hb n) hd0 hp
  calc
    _ ≤ ((A/(d:ℝ)/2)^n/(n.factorial:ℝ))*expMass (A/d) :=
      intJ_bound n (by positivity) le_rfl
    _ ≤ (b n/(d:ℝ))*expMass A := mul_le_mul hs
      (expMass_mono (by positivity) hsmall) (expMass_nonneg _) (by positivity)
    _ ≤ ((∑' k,b k)/(d:ℝ))*expMass A :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sb.le_tsum n (fun i _ => hb i)) hd0.le)
        (expMass_nonneg A)
    _ = _ := by ring

private theorem cuspOne_norm_weil (N m h : ℕ) [NeZero N] (hm : 0 < m)
    (d : ℕ+) (good : N.Coprime (d : ℕ)) :
    ‖cuspOneMatrixSum N d good m h‖ ≤
      ((d : ℕ).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (d : ℕ) := by
  let q : ℕ := d
  let u : ℤ := inverseResidue q N
  have hlevel : IsUnit ((N : ℤ) : ZMod q) :=
    (OriginalSmoothPoissonTail.Physical.isUnit_intCast_iff_natAbs_coprime (c := q) N).mpr
      (by simpa only [Int.natAbs_natCast] using good)
  have hinv' : IsUnit (((N : ℤ) : ZMod q)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨_, ZMod.inv_mul_of_unit _ hlevel⟩
  have hinv : IsUnit (u : ZMod q) := by
    simpa only [u, inverseResidue, Int.cast_natCast, ZMod.natCast_zmod_val] using hinv'
  have hu : Nat.Coprime u.natAbs q :=
    (OriginalSmoothPoissonTail.Physical.isUnit_intCast_iff_natAbs_coprime (c := q) u).mp hinv
  let a : ℤ := (m : ℤ) * u
  let g := q.gcd (a.natAbs.gcd (h : ℤ).natAbs)
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hga : g ∣ a.natAbs :=
    (Nat.gcd_dvd_right q _).trans (Nat.gcd_dvd_left _ _)
  have hgcd : g ∣ q.gcd a.natAbs := Nat.dvd_gcd hgq hga
  have hc : q.gcd a.natAbs = q.gcd m := by
    change q.gcd (((m : ℤ) * u).natAbs) = q.gcd m
    rw [Int.natAbs_mul, Int.natAbs_natCast, hu.gcd_mul_right_cancel_right m]
  rw [hc] at hgcd
  have hgm : g ≤ m := Nat.le_of_dvd hm (hgcd.trans (Nat.gcd_dvd_right _ _))
  have hcast : (g : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgm
  have hdict : kloosterman q a h = completeKloosterman q (a : ZMod q) h := by
    rw [OriginalSmoothPoissonTail.Physical.kloosterman_eq_zmod, completeKloosterman_eq]
  calc
    ‖cuspOneMatrixSum N d good m h‖ =
        ‖completeKloosterman q (a : ZMod q) h‖ := by
      rw [cuspOneMatrixSum_eq_phase_mul_kloosterman N d (NeZero.pos N) good m h,
        norm_mul, norm_e, one_mul]
      rw [← hdict]
    _ ≤ (q.divisors.card : ℝ) * Real.sqrt g * Real.sqrt q :=
      completeKloosterman_weil q a h
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcast) (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _)

private theorem arithmetic_norm_le (N m h : ℕ) [NeZero N] (hm : 0 < m)
    {T : ℝ} (hT : 0 ≤ T)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ T * (n : ℝ)^(1/4 : ℝ))
    (d : ℕ+) :
    ‖arithmetic N m h d‖ ≤
      (T * Real.sqrt m / Real.sqrt N) * (d : ℝ)^(-1/4 : ℝ) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.2
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hmod : 0 < Real.sqrt (N : ℝ) * (d : ℝ) := mul_pos hN hd
  by_cases good : N.Coprime (d : ℕ)
  · have hpow :
        (d : ℝ)^(1/4 : ℝ) * Real.sqrt (d : ℝ) / (d : ℝ) =
          (d : ℝ)^(-1/4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd, ← Real.rpow_sub_one hd.ne']
      congr 1
      norm_num
    rw [arithmetic, dif_pos good, norm_div, Complex.norm_real, Real.norm_of_nonneg hmod.le]
    calc
      _ ≤ (((d : ℕ).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (d : ℕ)) /
          (Real.sqrt N * (d : ℝ)) :=
        div_le_div_of_nonneg_right (cuspOne_norm_weil N m h hm d good) hmod.le
      _ ≤ (T * (d : ℝ)^(1/4 : ℝ) * Real.sqrt m * Real.sqrt (d : ℝ)) /
          (Real.sqrt N * (d : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hmod.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hτ d d.2) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      _ = (T * Real.sqrt m / Real.sqrt N) *
          ((d : ℝ)^(1/4 : ℝ) * Real.sqrt (d : ℝ) / (d : ℝ)) := by
        field_simp [hN.ne', hd.ne']
      _ = _ := by rw [hpow]
  · rw [arithmetic, dif_neg good, norm_zero]
    positivity

set_option maxHeartbeats 1200000 in
/-- The actual marked Bessel series is absolutely summable on the
product of the positive modulus and odd-order indices. -/
theorem joint_absolute (N m h : ℕ) [NeZero N] (hm : 0 < m)
    (ell : D4→ℤ) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun p : ℕ+ × ℕ => ‖joint N m h (spectralTest ell Y) p‖) := by
  let Φ := spectralTest ell Y
  let A := 4 * Real.pi * Real.sqrt m * Real.sqrt h / Real.sqrt N
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  obtain ⟨K, hK, hJ⟩ := odd_bessel_uniform (show 0 ≤ A by dsimp [A]; positivity)
  obtain ⟨T, hT, hτ⟩ :=
    PolynomialResidueDivisorBound.fouvryTau_le_const_rpow (k := 2) (by norm_num)
      (show (0 : ℝ) < 1/4 by norm_num)
  have hdiv (n : ℕ) (hn : 0 < n) :
      (n.divisors.card : ℝ) ≤ T * (n : ℝ)^(1/4 : ℝ) := by
    simpa only [fouvryTau_two] using hτ n hn
  let c := fun j : ℕ => ((2*j+1 : ℕ) : ℝ) * ‖moment (2*j+1) Φ‖
  let P := T * Real.sqrt m / Real.sqrt N
  let R := P * (2 * K)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : Summable c := weighted_moments ell hY
  have hc0 (j : ℕ) : 0 ≤ c j := by dsimp [c]; positivity
  have snat : Summable (fun n : ℕ => (n : ℝ)^(-5/4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have sd : Summable (fun d : ℕ+ => (d : ℝ)^(-5/4 : ℝ)) :=
    snat.comp_injective (show Function.Injective (fun d : ℕ+ => (d : ℕ)) from Subtype.val_injective)
  have hd0 (d : ℕ+) : 0 ≤ (d : ℝ)^(-5/4 : ℝ) := Real.rpow_nonneg (by positivity) _
  let b := fun d : ℕ+ => R * (d : ℝ)^(-5/4 : ℝ)
  have sb : Summable b := sd.mul_left R
  have hnonneg : 0 ≤ (fun p : ℕ+ × ℕ => b p.1 * c p.2) :=
    fun p => mul_nonneg (mul_nonneg hR (hd0 p.1)) (hc0 p.2)
  have S : Summable (fun p : ℕ+ × ℕ => b p.1 * c p.2) := by
    refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun d => hc.mul_left (b d), ?_⟩
    simpa only [tsum_mul_left] using sb.mul_right (∑' j, c j)
  apply S.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨d, j⟩
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.2
  have hdecay : (d : ℝ)^(-1/4 : ℝ) / (d : ℝ) = (d : ℝ)^(-5/4 : ℝ) := by
    rw [← Real.rpow_sub_one hd.ne']
    congr 1
    norm_num
  have harg : qMark N m h d = A / (d : ℝ) := by
    dsimp [qMark, A]
    field_simp [hN.ne', hd.ne']
  have hodd : ‖oddTerm Φ j (qMark N m h d)‖ ≤ 2 * c j * (K / (d : ℝ)) := by
    rw [oddTerm, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, harg]
    dsimp [c]
    rw [mul_assoc (2 : ℝ) _ ‖moment (2*j+1) Φ‖]
    exact mul_le_mul_of_nonneg_left (hJ d j) (by positivity)
  change ‖arithmetic N m h d * oddTerm Φ j (qMark N m h d)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (P * (d : ℝ)^(-1/4 : ℝ)) * (2 * c j * (K / (d : ℝ))) :=
      mul_le_mul (arithmetic_norm_le N m h hm hT.le hdiv d) hodd (norm_nonneg _)
        (mul_nonneg hP (Real.rpow_nonneg hd.le _))
    _ = (R * ((d : ℝ)^(-1/4 : ℝ) / (d : ℝ))) * c j := by dsimp [R]; ring
    _ = _ := by simp only [hdecay, b]

end ImbalancedChen.Part3.OriginalHolomorphicProjectionPrices20261112
end
