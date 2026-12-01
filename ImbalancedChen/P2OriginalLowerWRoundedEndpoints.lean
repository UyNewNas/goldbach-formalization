import ImbalancedChen.P2OriginalLowerWCover
import ImbalancedChen.P2LowerRoundedCellCoefficientBinding
import ImbalancedChen.ActualPrimeFineWordSlotRegrouping
import ImbalancedChen.Part3ActualCompactInitialSupport

/-!
The lower compiler's original signed fine labels determine the integer
endpoint word. Replacing one retained prime by its endpoint costs at most
one mesh width in the exponent. A prefix square uses at most R+1 widths,
paid by the original W auxiliary level. The physical coefficient on this
cell retains its existing label and small attachment.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedEndpoints

noncomputable section

open P2LowerFiniteCellRounding (label primeLabel primeLabel_halfopen «universe»)
open P2LowerCapPlanIntegerRetention (coordinate coordinate_power)
open P2OriginalLowerCompactStartCapConstructor (CompactStart)
open P2OriginalLowerSelectedCapConstructor (Code)
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2OriginalLowerWCover (W_cover_pays_full_rank)
open Part3.ActualCompactInitialSupport (physical_power_eq_local)

/-- The word of original integer upper endpoints attached to the lower
compiler's exact ordered, occurrence-preserving label list. -/
def roundedEndpointWord (N : ℕ) (tau : ℝ) (d : ℕ) : List ℕ :=
  (label N tau d).map (fun j => actualPrimeFineLabelIntegerUpper N tau j.toNat)

/-- The fixed upper endpoint contains the prime and exceeds it by at
most one fine width. The actual lower signed label is nonnegative on
these physical prime coordinates. -/
theorem prime_at_rounded_endpoint {N p : ℕ} (hN : 1 < (N : ℝ)) (hp : 0 < p)
    {tau : ℝ} (htau : 0 < tau) :
    let upper := actualPrimeFineLabelIntegerUpper N tau (primeLabel N tau p).toNat
    p ≤ upper ∧ (upper : ℝ) ≤ (N : ℝ) ^ tau * p := by
  let j := primeLabel N tau p
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN
  have hpreal : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hcoord : 0 ≤ coordinate N p :=
    div_nonneg (Real.log_nonneg hpreal) (Real.log_pos hN).le
  have hj : 0 ≤ j := Int.floor_nonneg.mpr (div_nonneg hcoord htau.le)
  have hcast : (j.toNat : ℝ) = (j : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hj
  obtain ⟨hlo, hhi⟩ := primeLabel_halfopen N htau p
  have hlo' : (j : ℝ) * tau ≤ coordinate N p := hlo
  have hhi' : coordinate N p ≤ tau * ((j : ℝ) + 1) := by
    rw [mul_comm tau]
    exact hhi.le
  change p ≤ actualPrimeFineLabelIntegerUpper N tau j.toNat ∧
    (actualPrimeFineLabelIntegerUpper N tau j.toNat : ℝ) ≤ (N : ℝ) ^ tau * p
  constructor
  · apply Nat.le_floor
    rw [← coordinate_power hN hp, hcast]
    exact Real.rpow_le_rpow_of_exponent_le hN.le hhi'
  · calc
      _ ≤ (N : ℝ) ^ (tau * ((j.toNat : ℝ) + 1)) :=
        actualPrimeFineLabelIntegerUpper_le_power N j.toNat tau
      _ = (N : ℝ) ^ tau * (N : ℝ) ^ ((j : ℝ) * tau) := by
        rw [hcast, ← Real.rpow_add hNpos]
        congr 1
        ring
      _ ≤ (N : ℝ) ^ tau * p := by
        rw [← coordinate_power hN hp]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN.le hlo')
          (Real.rpow_nonneg hNpos.le _)

/-- One verified physical W witness covers the fixed endpoint list of
its entire original rounded label fibre. The budget is the original
fine width times the maximum number of factors in a prefix square. -/
theorem rounded_fibre_W_endpoint_support (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hW : auxiliary S code e = physical S code e + e)
    {N : ℕ} (hN : 1 < (N : ℝ)) (x : ℝ) (hx : 1 < x)
    {tau : ℝ} (htau : 0 < tau) (R : ℕ) (hwidth : tau * (R + 1) ≤ (e : ℝ))
    {d witness : ℕ} (hlabel : label N tau d = label N tau witness)
    (hlen : witness.primeFactorsList.length ≤ R)
    (hphysical : actualDwellSupport ((N : ℝ) ^ (physical S code e : ℝ))
      witness.primeFactorsList.reverse) :
    actualDwellSupport (x ^ ((Real.log (N : ℝ) / Real.log x) * (auxiliary S code e : ℝ)))
      (roundedEndpointWord N tau d) := by
  let upper := fun p : ℕ => actualPrimeFineLabelIntegerUpper N tau (primeLabel N tau p).toNat
  let ps := witness.primeFactorsList.reverse
  have hlen' : ps.length ≤ R := by simpa only [ps, List.length_reverse] using hlen
  have hsize : ∀ p ∈ ps, (upper p : ℝ) ≤ (N : ℝ) ^ tau * p := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)
    exact (prime_at_rounded_endpoint hN hp'.pos htau).2
  have hbudget : (physical S code e : ℝ) + tau * (R + 1) ≤ (auxiliary S code e : ℝ) := by
    simpa only [one_mul] using W_cover_pays_full_rank S code e he hW 1 tau le_rfl R hwidth
  have hs := actualDwellSupport_upper_inflation hN htau.le id upper ps hlen' hsize
    (by simpa only [List.map_id] using hphysical) hbudget
  rw [← physical_power_eq_local (zero_lt_one.trans hN) hx, roundedEndpointWord, hlabel]
  simpa only [label, List.map_map, Function.comp_def] using hs

/-- Both conclusions use the actual rounded label of the same modulus:
its fixed endpoint list is supported at the original auxiliary level,
and its physical coefficient equals the witness's at the same small factor. -/
theorem original_rounded_W_fibre_endpoint_and_rho (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hW : auxiliary S code e = physical S code e + e)
    (retainEven : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ)) (cap : ℕ)
    (w z L x : ℝ) (hx : 1 < x) {tau : ℝ} (htau : 0 < tau)
    (R : ℕ) (hwidth : tau * (R + 1) ≤ (e : ℝ))
    {d witness small : ℕ} (hsmall : small ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w z) (hwitness : witness ∈ «universe» N cap w z)
    (hlabel : label N tau d = label N tau witness)
    (hlen : witness.primeFactorsList.length ≤ R)
    (hphysical : actualDwellSupport ((N : ℝ) ^ (physical S code e : ℝ))
      witness.primeFactorsList.reverse) :
    actualDwellSupport (x ^ ((Real.log (N : ℝ) / Real.log x) * (auxiliary S code e : ℝ)))
      (roundedEndpointWord N tau d) ∧
    P2LowerFiniteCellBetaCompiler.rho retainEven N cap w z tau L (small * d) =
      P2LowerFiniteCellBetaCompiler.rho retainEven N cap w z tau L (small * witness) := by
  exact ⟨rounded_fibre_W_endpoint_support S code e he hW hN x hx htau R hwidth
    hlabel hlen hphysical,
    P2LowerRoundedCellCoefficientBinding.rho_eq_of_label_eq retainEven N cap w z tau L
      hsmall hd hwitness hlabel⟩

end

end ImbalancedChen.P2OriginalLowerWRoundedEndpoints
