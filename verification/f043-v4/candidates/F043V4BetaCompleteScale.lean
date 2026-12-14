import ImbalancedChen.F043V4AttachedGammaSupport
import ImbalancedChen.P5ZU1011SameRhoCompleteScaleFactors

/-!
F043.6.roles / F043.9.rev1. SOURCE CANDIDATE.
Joint payment of the actual common beta cost and the original
complete-product scale change. Do not reuse the pre-beta scale
conversion with post-beta exponents. The original trim interval
is unchanged. The beta exponent must fit the strict remaining gaps.
An admissible positive choice is constructed, but its compatibility
with the frozen caller's parameter order and actual beta is a
separate obligation. No signed PP estimate is inferred.
-/
namespace ImbalancedChen.P5Z.F043V4BetaCompleteScale
noncomputable section
open Classical Filter
open ImbalancedChen
open U1011SameRhoCompleteScaleFactors

def gap1 (kappa trim : ℝ) : ℝ :=
  (1-trim)*(1-kappa) - (1-3*kappa/2)
def gap2 (kappa trim : ℝ) : ℝ :=
  (1-trim)*(2-kappa) - (2-3*kappa/2)
def gap3 (kappa trim : ℝ) : ℝ :=
  (1-trim)*(2-kappa/2) - (2-kappa)

theorem beta_scale_gaps_pos {kappa trim : ℝ}
    (hk : 0 < kappa) (ht0 : 0 < trim)
    (ht : trim < kappa/(4*(1+kappa))) :
    0 < gap1 kappa trim ∧ 0 < gap2 kappa trim ∧ 0 < gap3 kappa trim := by
  obtain ⟨h1,h2,h3⟩ := original_trim_three_gaps hk ht0 ht
  exact ⟨sub_pos.mpr h1, sub_pos.mpr h2, sub_pos.mpr h3⟩

/-- A positive common beta choice exists within ANY already supplied
positive upper bound. This is an existence result, not permission to
change a beta parameter already fixed by the manuscript. -/
theorem exists_joint_beta_payment {kappa trim cap : ℝ}
    (hk : 0 < kappa) (ht0 : 0 < trim)
    (ht : trim < kappa/(4*(1+kappa))) (hc : 0 < cap) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ cap ∧ epsilon ≤ kappa/16 ∧
      2*epsilon < gap1 kappa trim ∧
      2*epsilon < gap2 kappa trim ∧
      (39/16:ℝ)*epsilon < gap3 kappa trim := by
  obtain ⟨h1,h2,h3⟩ := beta_scale_gaps_pos hk ht0 ht
  let e := min cap (min (kappa/16)
    (min (gap1 kappa trim/4) (min (gap2 kappa trim/4) (gap3 kappa trim/4))))
  have he0 : 0 < e := lt_min hc
    (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have he1 : e ≤ gap1 kappa trim/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he2 : e ≤ gap2 kappa trim/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have he3 : e ≤ gap3 kappa trim/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨e,he0,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    by linarith,by linarith,by linarith⟩

theorem paid_beta_scale_gaps {kappa trim epsilon : ℝ}
    (h1 : 2*epsilon < gap1 kappa trim)
    (h2 : 2*epsilon < gap2 kappa trim)
    (h3 : (39/16:ℝ)*epsilon < gap3 kappa trim) :
    1-3*kappa/2+2*epsilon < (1-trim)*(1-kappa) ∧
      2-3*kappa/2+2*epsilon < (1-trim)*(2-kappa) ∧
      2-kappa+(39/16:ℝ)*epsilon < (1-trim)*(2-kappa/2) := by
  unfold gap1 at h1
  unfold gap2 at h2
  unfold gap3 at h3
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem eventually_paid_power {a b c trim : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hgap : a < (1-trim)*b) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      c*(N:ℝ)^(1-trim) ≤ x → (N:ℝ)^a ≤ x^b := by
  have hcpow : 0 < c^b := Real.rpow_pos_of_pos hc _
  filter_upwards [eventually_const_mul_rpow_le_rpow (c^b)⁻¹ hgap] with N hN
  intro x hlow
  have hpaid : (N:ℝ)^a ≤ c^b*(N:ℝ)^((1-trim)*b) := by
    have hm := mul_le_mul_of_nonneg_left hN hcpow.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hcpow.ne', one_mul] using hm
  calc
    _ ≤ c^b*(N:ℝ)^((1-trim)*b) := hpaid
    _ = (c*(N:ℝ)^(1-trim))^b := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _),
        ← Real.rpow_mul (Nat.cast_nonneg N)]
    _ ≤ x^b := Real.rpow_le_rpow
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hlow hb

/-- All three beta-paid powers transport at ONE threshold, with the
original complete scale and the original residue factor left unchanged. -/
theorem exists_beta_paid_completeScale_threshold {c kappa trim epsilon : ℝ}
    (hc : 0 < c) (hk : kappa ≤ 1/8)
    (hg1 : 2*epsilon < gap1 kappa trim)
    (hg2 : 2*epsilon < gap2 kappa trim)
    (hg3 : (39/16:ℝ)*epsilon < gap3 kappa trim) :
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, ∀ x : ℝ,
      c*(N:ℝ)^(1-trim) ≤ x →
      (N:ℝ)^(1-3*kappa/2+2*epsilon) ≤ x^(1-kappa) ∧
      (N:ℝ)^(2-3*kappa/2+2*epsilon) ≤ x^(2-kappa) ∧
      (N:ℝ)^(2-kappa+(39/16:ℝ)*epsilon) ≤ x^(2-kappa/2) := by
  obtain ⟨hg1',hg2',hg3'⟩ := paid_beta_scale_gaps hg1 hg2 hg3
  have h1 := eventually_paid_power hc (by linarith : 0 ≤ 1-kappa) hg1'
  have h2 := eventually_paid_power hc (by linarith : 0 ≤ 2-kappa) hg2'
  have h3 := eventually_paid_power hc (by linarith : 0 ≤ 2-kappa/2) hg3'
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨max 2 N0,le_max_left _ _,?_⟩
  intro N hN x hx
  have hh := hN0 N ((le_max_right _ _).trans hN)
  exact ⟨hh.1 x hx,hh.2.1 x hx,hh.2.2 x hx⟩

/-- W's paid margins dominate the ordinary paid exponents when the
original common kappa<=delta/64 is in force. The actual W second
margin is 15delta/4 BEFORE beta; use the paid W bounds here. -/
theorem W_paid_power_dominates_common {N : ℕ} (hN : 1 < N)
    {delta kappa epsilon : ℝ} (hk0 : 0 < kappa)
    (hk : kappa ≤ delta/64) (heps : 0 ≤ epsilon) :
    (N:ℝ)^(1-3*delta) ≤ (N:ℝ)^(1-3*kappa/2+2*epsilon) ∧
    (N:ℝ)^(2-3*delta) ≤ (N:ℝ)^(2-3*kappa/2+2*epsilon) ∧
    (N:ℝ)^(2-4*delta) ≤ (N:ℝ)^(2-kappa+(39/16:ℝ)*epsilon) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  exact ⟨Real.rpow_le_rpow_of_exponent_le hn (by linarith),
    Real.rpow_le_rpow_of_exponent_le hn (by linarith),
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)⟩

#print axioms beta_scale_gaps_pos
#print axioms exists_joint_beta_payment
#print axioms paid_beta_scale_gaps
#print axioms exists_beta_paid_completeScale_threshold
#print axioms W_paid_power_dominates_common
end
end ImbalancedChen.P5Z.F043V4BetaCompleteScale
