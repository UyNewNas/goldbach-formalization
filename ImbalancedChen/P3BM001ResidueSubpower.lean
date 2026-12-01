import ImbalancedChen.Part3DistributionTargets
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform divisor payment at the moving residue

The exact-product first moment carries the ordinary divisor factor
tau(|residue|)^(B+1). Its fixed power is paid by the proved full divisor
moment, and the actual range |residue| <= scale^(1+kappa) converts this
to any positive power of the original scale.

The three private subpower helpers below are the same bounded extraction
already used in `Part3SharedFirstFactorHighConductor`. Their pinned sources
in goldbach 09b97db5764ade1246bfb77206baa1b124760958 are:
* LiLiuPrereqFouvryWeilBridge.lean:69-77, SHA256
  96022af91efc4467a5776267f068e08d6b8b462f0886e33568033993b649d87f;
* LiLiuPrereqFouvryTauPointwise.lean:17-76, SHA256
  ab97eb2c5a7b4e1b2dc349ce1daff46eebcc0988a52aca1f3ddfc86df0899333.
Only DivisorMean and real-power asymptotics are imported for this extraction.
The upstream TauPointwise module imports the unrelated WeilBridge chain;
the project's public extraction imports an unverified dispersion chain.

The constants in the public conclusions precede the positive integer or
the complete moving atom. No atom-dependent divisor constant is introduced.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset Filter
open scoped BigOperators Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem residueSubpower_fouvryTau_pow_pointwise
    (k r : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 0 < n) :
    (fouvryTau k n : ℝ) ^ r ≤
      (n : ℝ) * (1 + Real.log n) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 n, (fouvryTau k m : ℝ) ^ r :=
      single_le_sum (fun _ _ ↦ by positivity) (mem_Ioc.mpr ⟨hn, le_rfl⟩)
    _ ≤ _ := by
      simpa only [Nat.floor_natCast] using
        sum_fouvryTau_pow_le_real (r := r) hk (show (1 : ℝ) ≤ n by exact_mod_cast hn)

private theorem residueSubpower_eventually_fouvryTau_le_rpow
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (fouvryTau k n : ℝ) ≤ (n : ℝ) ^ ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    simp only [Nat.cast_zero] at hr
    have := one_div_pos.mpr hε
    linarith
  have hgap : 0 < ε * r - 1 := by
    have := (div_lt_iff₀ hε).mp hr
    nlinarith
  let K := k ^ r - 1
  have hs : (fun x : ℝ ↦ Real.log x ^ K) =o[atTop]
      (fun x ↦ x ^ (ε * r - 1)) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (K : ℕ) hgap
  have hb := (hs.const_mul_left ((2 : ℝ) ^ K)).bound (by norm_num : (0 : ℝ) < 1)
  have hevent : ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧ 1 ≤ x ∧ 2 ^ K * Real.log x ^ K ≤ x ^ (ε * r - 1) := by
    filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with x hx hl hx1
    refine ⟨hl, hx1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (2 : ℝ) ^ K * Real.log x ^ K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hevent,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  rcases hn with ⟨hlog, hnR, hpay⟩
  have hn0 : (0 : ℝ) < n := by positivity
  apply le_of_pow_le_pow_left₀ hr0 (Real.rpow_nonneg hn0.le ε)
  calc
    (fouvryTau k n : ℝ) ^ r ≤ (n : ℝ) * (1 + Real.log n) ^ K :=
      residueSubpower_fouvryTau_pow_pointwise k r hk (by omega)
    _ ≤ (n : ℝ) * (2 * Real.log n) ^ K := by gcongr; linarith
    _ = (n : ℝ) * (2 ^ K * Real.log n ^ K) := by rw [mul_pow]
    _ ≤ (n : ℝ) * (n : ℝ) ^ (ε * r - 1) :=
      mul_le_mul_of_nonneg_left hpay hn0.le
    _ = ((n : ℝ) ^ ε) ^ r := by
      rw [← Real.rpow_mul_natCast hn0.le, mul_comm (n : ℝ),
        ← Real.rpow_add_one hn0.ne', sub_add_cancel]

private theorem residueSubpower_fouvryTau_le_const_rpow
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (residueSubpower_eventually_fouvryTau_le_rpow hk hε)
  let C : ℝ := 1 + ∑ n ∈ range N, (fouvryTau k n : ℝ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, fun n hn ↦ ?_⟩
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (le_mul_of_one_le_left (by positivity) hC)
  · have hsmall : (fouvryTau k n : ℝ) ≤ C := by
      have := single_le_sum (f := fun n ↦ (fouvryTau k n : ℝ))
        (s := range N) (fun _ _ ↦ by positivity) (mem_range.mpr (by omega : n < N))
      dsimp [C]
      linarith
    exact hsmall.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hε.le))

/-- Every fixed ordinary-divisor power admits one constant for all positive
integers. The power comparison uses the existing Fouvry coefficient theorem. -/
theorem divisor_pow_subpower (r : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ^ r ≤ C * (n : ℝ) ^ epsilon := by
  obtain ⟨C, hC, hbound⟩ := residueSubpower_fouvryTau_le_const_rpow
    (k := 2 ^ r) (one_le_pow₀ (by norm_num)) hepsilon
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hpow : (n.divisors.card : ℝ) ^ r ≤ (fouvryTau (2 ^ r) n : ℝ) := by
    have h := fouvryTau_pow_le 2 r hn.ne'
    rw [fouvryTau_two] at h
    exact_mod_cast h
  exact hpow.trans (hbound n hn)

/-- The original positive lower residue range excludes the zero divisor
argument. This is the elementary gate already used by actual Cauchy. -/
theorem mediumAdmissible_residue_ne_zero (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hc0 : 0 < c0) : a.residue ≠ 0 := by
  obtain ⟨hU, hV, _, _, _, _, hres, _⟩ := hAdm
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)
  intro hz
  rw [hz, Int.natAbs_zero, Nat.cast_zero] at hres
  exact (not_le_of_gt (mul_pos hc0 hx)) hres

/-- Uniform payment of the exact-product residue divisor factor. The fixed
B, kappa and epsilon select the constant before every atom and its sigma,c0. -/
theorem residue_divisor_pow_subpower (B : ℕ) (kappa : ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∀ (sigma c0 : ℝ) (a : MediumAtom),
      0 < c0 → MediumAdmissible B sigma kappa c0 a →
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) ≤ C * a.scale ^ epsilon := by
  let K : ℝ := max 1 (1 + kappa)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let eta : ℝ := epsilon / K
  have heta : 0 < eta := div_pos hepsilon hKpos
  have hKeta : K * eta = epsilon := by dsimp [eta]; field_simp [hKpos.ne']
  obtain ⟨C, hC, hbound⟩ := divisor_pow_subpower (B + 1) heta
  refine ⟨C, hC, fun sigma c0 a hc0 hAdm ↦ ?_⟩
  have hn : 0 < a.residue.natAbs := Nat.pos_of_ne_zero
    (Int.natAbs_ne_zero.mpr (mediumAdmissible_residue_ne_zero a hAdm hc0))
  have hx : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ a.U * a.V := mul_le_mul hAdm.1 hAdm.2.1 zero_le_one (by linarith [hAdm.1])
  have ha : (a.residue.natAbs : ℝ) ≤ a.scale ^ K := by
    obtain ⟨_, _, _, _, _, _, _, hres, _⟩ := hAdm
    exact hres.trans
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_right 1 (1 + kappa)))
  calc
    _ ≤ C * (a.residue.natAbs : ℝ) ^ eta := hbound _ hn
    _ ≤ C * (a.scale ^ K) ^ eta := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) ha heta.le) hC.le
    _ = C * a.scale ^ epsilon := by
      rw [← Real.rpow_mul (zero_le_one.trans hx), hKeta]

end

end ImbalancedChen.Part3.M001
