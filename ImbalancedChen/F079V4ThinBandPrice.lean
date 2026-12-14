import ImbalancedChen.F076V4MassDomain
import ImbalancedChen.F076V4UniformMesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! F079.weak: the actual shifted reciprocal-prime price of a thin
Buchstab band. The limit is taken for the literal prime interval
(N^u,N^v], with the Chen denominator p-2 rather than p. This supplies
the analytic O(v-u) band cost; the marked child-count license remains
a separate arithmetic obligation. -/
namespace ImbalancedChen.F079V4ThinBandPrice

open Filter Topology
open F076V4MassDomain F076V4UniformMesh
open MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

def shiftedMass (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ primeInterval N u v, 1/((p:ℝ)-2)

theorem mass_nonneg (N : ℕ) (u v : ℝ) :
    0≤F076V4UniformMesh.mass N u v := by
  unfold F076V4UniformMesh.mass
  apply Finset.sum_nonneg
  intro p hp
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hprime.pos
  positivity

/-- For every fixed positive exponent interval, replacing 1/p by
1/(p-2) has the same limiting reciprocal-prime mass. -/
theorem shifted_mass_limit {u v : ℝ} (hu : 0<u) (huv : u<v) :
    Tendsto (fun N : ℕ => shiftedMass N u v) atTop
      (nhds (Real.log (v/u))) := by
  have hm : Tendsto (fun N : ℕ => F076V4UniformMesh.mass N u v)
      atTop (nhds (Real.log (v/u))) :=
    F076V4UniformMesh.mass_limit hu huv
  have hpow : Tendsto (fun N : ℕ => (N:ℝ)^u) atTop atTop :=
    (tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => ((N:ℝ)^u)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hfactor : Tendsto (fun N : ℕ => 1+4/((N:ℝ)^u)) atTop (nhds 1) := by
    have h4 := hinv.const_mul (4:ℝ)
    have h1 := h4.const_add (1:ℝ)
    simpa [div_eq_mul_inv,mul_comm] using h1
  have hupp : Tendsto (fun N : ℕ =>
      (1+4/((N:ℝ)^u))*F076V4UniformMesh.mass N u v)
      atTop (nhds (Real.log (v/u))) := by
    simpa using hfactor.mul hm
  have hbounds : ∀ᶠ N : ℕ in atTop,
      F076V4UniformMesh.mass N u v≤shiftedMass N u v ∧
      shiftedMass N u v≤
        (1+4/((N:ℝ)^u))*F076V4UniformMesh.mass N u v := by
    filter_upwards [eventually_gt_atTop (1:ℕ),
      hpow.eventually (eventually_ge_atTop (4:ℝ))] with N hN hP
    have hlow : F076V4UniformMesh.mass N u v≤shiftedMass N u v := by
      unfold F076V4UniformMesh.mass shiftedMass
      apply Finset.sum_le_sum
      intro p hp
      have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      obtain ⟨hlo,_hhi⟩ := mem_Ioc_rpowFloor_iff.mp
        (Finset.mem_filter.mp hp).1
      have hPp : (N:ℝ)^u≤(p:ℝ) := le_of_lt hlo
      have hprice := reciprocal_shift_relative hP hPp
      exact sub_nonneg.mp hprice.1
    have hdiff : shiftedMass N u v-F076V4UniformMesh.mass N u v≤
        (4/((N:ℝ)^u))*F076V4UniformMesh.mass N u v := by
      unfold shiftedMass F076V4UniformMesh.mass
      rw [← Finset.sum_sub_distrib]
      calc
        (∑ p ∈ primeInterval N u v,
          (1/((p:ℝ)-2)-1/(p:ℝ))) ≤
          ∑ p ∈ primeInterval N u v,
            (4/((N:ℝ)^u))*(1/(p:ℝ)) := by
              apply Finset.sum_le_sum
              intro p hp
              have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
              obtain ⟨hlo,_hhi⟩ := mem_Ioc_rpowFloor_iff.mp
                (Finset.mem_filter.mp hp).1
              have hPp : (N:ℝ)^u≤(p:ℝ) := le_of_lt hlo
              exact (reciprocal_shift_relative hP hPp).2
        _ = (4/((N:ℝ)^u))*F076V4UniformMesh.mass N u v := by
          change (∑ p ∈ primeInterval N u v,
            (4/((N:ℝ)^u))*(1/(p:ℝ))) =
            (4/((N:ℝ)^u))*(∑ p ∈ primeInterval N u v,1/(p:ℝ))
          rw [Finset.mul_sum]
    have hupp' : shiftedMass N u v≤
        (1+4/((N:ℝ)^u))*F076V4UniformMesh.mass N u v := by
      nlinarith [hdiff]
    exact ⟨hlow,hupp'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hupp
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- The logarithmic price of a band of width delta is at most delta/u. -/
theorem log_band_le {u delta : ℝ} (hu : 0<u) (hdelta : 0<delta) :
    Real.log ((u+delta)/u)≤delta/u := by
  have hpos : 0<(u+delta)/u := div_pos (by linarith) hu
  have hlog := Real.log_le_sub_one_of_pos hpos
  have heq : (u+delta)/u-1=delta/u := by
    field_simp [hu.ne']
    ring
  linarith

/-- The limiting shifted-prime mass in (N^u,N^(u+delta)] is
O(delta), with the explicit constant 1/u. -/
theorem thin_band_limit_bound {u delta : ℝ}
    (hu : 0<u) (hdelta : 0<delta) :
    Tendsto (fun N : ℕ => shiftedMass N u (u+delta)) atTop
      (nhds (Real.log ((u+delta)/u))) ∧
    Real.log ((u+delta)/u)≤delta/u := by
  exact ⟨shifted_mass_limit hu (by linarith),log_band_le hu hdelta⟩


/-- Any marked child contribution bounded termwise by C/(q-2) is
paid by C times the shifted reciprocal-prime band mass. This isolates
the exact arithmetic license needed to turn the analytic band price
into an O(delta) bound for the marked count. -/
theorem finite_child_band_bound (N : ℕ) (u v C : ℝ)
    (child : ℕ → ℝ)
    (hchild : ∀ q ∈ primeInterval N u v,
      child q ≤ C/((q:ℝ)-2)) :
    (∑ q ∈ primeInterval N u v,child q)≤C*shiftedMass N u v := by
  unfold shiftedMass
  calc
    _ ≤ ∑ q ∈ primeInterval N u v,C/((q:ℝ)-2) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hchild q hq
    _ = C*(∑ q ∈ primeInterval N u v,1/((q:ℝ)-2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring

/-- The same O(delta) band price after multiplication by a fixed
nonnegative parent coefficient. -/
theorem scaled_thin_band_limit {u delta C : ℝ}
    (hu : 0<u) (hdelta : 0<delta) (hC : 0≤C) :
    Tendsto (fun N : ℕ => C*shiftedMass N u (u+delta)) atTop
      (nhds (C*Real.log ((u+delta)/u))) ∧
    C*Real.log ((u+delta)/u)≤C*(delta/u) := by
  have hconst : Tendsto (fun _ : ℕ => C) atTop (nhds C) :=
    tendsto_const_nhds
  have hlim := hconst.mul (shifted_mass_limit hu (by linarith))
  exact ⟨by simpa using hlim,
    mul_le_mul_of_nonneg_left (log_band_le hu hdelta) hC⟩


/-- Uniform eventual price for a finite marked child family, provided
each prime child is bounded by its literal Chen weight C/(q-2).
The hypothesis is the exact arithmetic input still to be discharged
from the W1/W2 labelled family. -/
theorem marked_child_band_eventual_cost
    {u delta C eps : ℝ} (hu : 0<u) (hdelta : 0<delta)
    (hC : 0≤C) (heps : 0<eps)
    (child : ℕ → ℕ → ℝ)
    (hchild : ∀ N q, q∈primeInterval N u (u+delta) →
      child N q≤C/((q:ℝ)-2)) :
    ∀ᶠ N : ℕ in atTop,
      (∑ q ∈ primeInterval N u (u+delta),child N q) ≤
        C*(delta/u)+eps := by
  have hlim := (scaled_thin_band_limit hu hdelta hC).1
  have hnear := Metric.tendsto_nhds.1 hlim eps heps
  filter_upwards [hnear] with N hN
  rw [Real.dist_eq,abs_lt] at hN
  have hprice := finite_child_band_bound N u (u+delta) C
    (child N) (fun q hq => hchild N q hq)
  have hlog := log_band_le hu hdelta
  calc
    _ ≤ C*shiftedMass N u (u+delta) := hprice
    _ ≤ C*Real.log ((u+delta)/u)+eps := by linarith [hN.2]
    _ ≤ C*(delta/u)+eps := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left hlog hC) eps

#print axioms mass_nonneg
#print axioms shifted_mass_limit
#print axioms log_band_le
#print axioms thin_band_limit_bound
#print axioms finite_child_band_bound
#print axioms scaled_thin_band_limit
#print axioms marked_child_band_eventual_cost
end
end ImbalancedChen.F079V4ThinBandPrice
