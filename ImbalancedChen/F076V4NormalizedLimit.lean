import ImbalancedChen.F076V4CommonLevel
import ImbalancedChen.F076V4ReciprocalReplacement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! F076.2: exact arithmetic normalization from the remaining
fixed-domain reciprocal mass convergence. The original labels,
prime sets and weights are shared by all three sums; the domain
convergence is an explicit remaining obligation. -/
namespace ImbalancedChen.F076V4NormalizedLimit
open Filter Topology Real
open F076V4CommonLevel F076V4EulerBinding F076V4Normalization
open F076V4ReciprocalReplacement
open scoped BigOperators
noncomputable section

def reciprocalMass {I : Type*} (N : ℕ) (lam : ℝ) (labels : Finset I)
    (S : I → Finset ℕ) (sigma : I → ℝ) : ℝ :=
  ∑ i ∈ labels, sigma i / residual N (primeProduct (S i)) lam *
    (∏ p ∈ S i, 1/(p:ℝ))

theorem replacement_factor_limit (a : ℝ) (k : ℕ) (ha : 0<a) :
    Tendsto (fun N : ℕ => (1+4/((N:ℝ)^a))^k) atTop (nhds 1) := by
  have hz : Tendsto (fun N : ℕ => (N:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun N : ℕ => ((N:ℝ)^a)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hz
  have h4 : Tendsto (fun N : ℕ => 4/((N:ℝ)^a)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hd.const_mul (4:ℝ)
  simpa using (h4.const_add (1:ℝ)).pow k

theorem marked_mass_limit {I : Type*} (lam a : ℝ) (k : ℕ)
    (labels : ℕ → Finset I) (S : ℕ → I → Finset ℕ)
    (sigma : ℕ → I → ℝ) (m : ℝ) (ha : 0<a)
    (hvalid : ∀ᶠ N : ℕ in atTop, ∀ i ∈ labels N,
      (S N i).card≤k ∧ (∀ p ∈ S N i,(N:ℝ)^a≤(p:ℝ)) ∧
      0≤sigma N i ∧ 0<residual N (primeProduct (S N i)) lam)
    (hm : Tendsto (fun N => reciprocalMass N lam (labels N) (S N) (sigma N))
      atTop (nhds m)) :
    Tendsto (fun N => markedMass N lam (labels N) (S N) (sigma N))
      atTop (nhds m) := by
  have hz : Tendsto (fun N : ℕ => (N:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ => (1+4/((N:ℝ)^a))^k *
      reciprocalMass N lam (labels N) (S N) (sigma N)) atTop (nhds m) := by
    simpa only [one_mul] using (replacement_factor_limit a k ha).mul hm
  have hbound : ∀ᶠ N : ℕ in atTop,
    reciprocalMass N lam (labels N) (S N) (sigma N) ≤
      markedMass N lam (labels N) (S N) (sigma N) ∧
    markedMass N lam (labels N) (S N) (sigma N) ≤
      (1+4/((N:ℝ)^a))^k * reciprocalMass N lam (labels N) (S N) (sigma N) := by
    filter_upwards [hvalid,hz.eventually (eventually_ge_atTop (4:ℝ))] with N hv hcap
    exact labelled_sandwich N (labels N) (S N)
      (fun i => sigma N i / residual N (primeProduct (S N i)) lam)
      k ((N:ℝ)^a) hcap (fun i hi => (hv i hi).1)
      (fun i hi => (hv i hi).2.1)
      (fun i hi => div_nonneg (hv i hi).2.2.1 (hv i hi).2.2.2.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hu
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- Literal original normalized theta tends to four times the reciprocal
domain integral once that domain mass convergence is established.
This theorem does not assert existence of the actual geometric cover. -/
theorem normalized_theta_limit {I : Type*} (lam a : ℝ) (k : ℕ)
    (labels : ℕ → Finset I) (S : ℕ → I → Finset ℕ)
    (sigma : ℕ → I → ℝ) (m : ℝ) (ha : 0<a)
    (hvalid : ∀ᶠ N : ℕ in atTop, ∀ i ∈ labels N,
      (S N i).card≤k ∧ (∀ p ∈ S N i,(N:ℝ)^a≤(p:ℝ)) ∧
      0≤sigma N i ∧ 0<residual N (primeProduct (S N i)) lam)
    (hprime : ∀ᶠ N : ℕ in atTop, ∀ i ∈ labels N,
      ∀ p ∈ S N i, Nat.Prime p ∧ 2<p)
    (hm : Tendsto (fun N => reciprocalMass N lam (labels N) (S N) (sigma N))
      atTop (nhds m)) :
    Tendsto (fun N => theta N lam (labels N) (S N) (sigma N) /
      singularNormalization N) atTop (nhds (4*m)) := by
  have ht := normalized_mass_limit
    (fun N => markedMass N lam (labels N) (S N) (sigma N)) m
    (marked_mass_limit lam a k labels S sigma m ha hvalid hm)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ),hvalid,hprime] with N hN hv hp
  exact (normalized_theta N lam (labels N) (S N) (sigma N) hN
    (fun i hi => (hv i hi).2.2.2)
    (fun i hi p h => (hp i hi p h).1)
    (fun i hi p h => (hp i hi p h).2)).symm

#print axioms replacement_factor_limit
#print axioms marked_mass_limit
#print axioms normalized_theta_limit
end
end ImbalancedChen.F076V4NormalizedLimit
