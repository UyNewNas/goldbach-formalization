import ImbalancedChen.P2OriginalLowerWOwnerCandidate
import ImbalancedChen.P2OriginalLowerWRoundedAllocation

/-!
The normal W completion is a genuine alternative to the selected-subproduct
overflow argument. At the original medium U=x^(1/3), a three-slot W atom
can keep its fixed middle key strictly below the critical lower edge. The
original allocator itself supplies the displayed middle slot.
-/

namespace ImbalancedChen.P2OriginalLowerWSuccessfulEdge

noncomputable section

open scoped Classical
open P2LowerFiniteCellRounding (label primeLabel)
open P2LowerCapPlanIntegerRetention (coordinate coordinate_power)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff boxOfCode)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerBoxAuxiliary (auxiliary physical whole_box_auxiliary_dichotomy box_coordinate_bounds)
open P2OriginalLowerWNativeBinding (nativeThirdCode)
open P2OriginalLowerWOwnerCandidate (nativeThirdPoint nativeThirdPoint_in_box)
open P2OriginalLowerWRoundedEndpoints (prime_at_rounded_endpoint)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open Part3.ActualCompactInitialSupport (physical_power_eq_local)
open Part3.ActualWFineWordAdapter (fineSlots fineInitial)
open Part3.ActualWThreeCapacityRun (run putLeft wp)
open Part3.ActualWResidualCompletion (complete)

/-- With the original medium `U=x^(1/3)`, the actual three-slot fine word
uses the successful W run and keeps its original first key strictly below
`x^(2*theta-1)`. The selected-subproduct lower edge belongs to overflow. -/
theorem three_slot_W_success_below_critical_edge (S : CompactStart) {mesh N : ℕ}
    (hN : 1 < (N : ℝ)) (x : ℝ) (hx : 1 < x) (kappa zeta tau : ℝ) (htau : 0 < tau)
    (hq : 1 ≤ Real.log (N : ℝ) / Real.log x)
    (hqUpper : Real.log (N : ℝ) / Real.log x ≤ 1 + kappa)
    (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hkappa : kappa ≤ (e : ℝ) / 4) (hzeta : 0 ≤ zeta) (hzetaSmall : zeta ≤ (e : ℝ) / 64)
    (htauSmall : (Real.log (N : ℝ) / Real.log x) * tau ≤ (e : ℝ) / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (d : ℕ) (p : Fin 3 → ℕ) (hshape : d.primeFactorsList.reverse = [p 0, p 1, p 2])
    (hpcompact : ∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ)) :
    let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
    let q := Real.log (N : ℝ) / Real.log x
    let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
    let A := x ^ (1 / 3 - zeta)
    let B := x ^ (2 * theta - 1)
    let C := x ^ (1 - theta - 2 * zeta) / A
    let key := fun i => (actualPrimeFineLabelIntegerUpper N tau i : ℝ)
    let l := fun i : Fin 3 => (primeLabel N tau (p i)).toNat
    let out := roundedWBins N tau A B C d
    auxiliary S code e = physical S code e + e →
      out.left = [l 1, l 2] ∧ out.middle = [l 0] ∧ out.right = [] ∧ wp key out.middle < B := by
  dsimp only
  intro hW
  let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
  let q := Real.log (N : ℝ) / Real.log x
  let ell : ℝ := auxiliary S code e
  let theta := q * ell + 2 * zeta
  let A := x ^ (1 / 3 - zeta)
  let B := x ^ (2 * theta - 1)
  let C := x ^ (1 - theta - 2 * zeta) / A
  let key := fun i => (actualPrimeFineLabelIntegerUpper N tau i : ℝ)
  let l := fun i : Fin 3 => (primeLabel N tau (p i)).toNat
  let t := nativeThirdPoint S N p
  change 1 ≤ q at hq
  change q ≤ 1 + kappa at hqUpper
  change q * tau ≤ (e : ℝ) / 64 at htauSmall
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN
  have hxpos := zero_lt_one.trans hx
  have hqpos : 0 ≤ q := zero_le_one.trans hq
  have hp : ∀ i, (p i).Prime := by
    intro i
    apply Nat.prime_of_mem_primeFactorsList
    apply List.mem_reverse.mp
    rw [hshape]
    fin_cases i <;> simp
  have ht : inBox (boxOfCode S code) t := nativeThirdPoint_in_box S mesh N p hpcompact
  have hlevel : ell = (physical S code e : ℝ) + (e : ℝ) := by
    change (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ)
    rw [hW, Rat.cast_add]
  obtain ⟨_, _, hc⟩ := whole_box_auxiliary_dichotomy S code e he hmesh 0 (by positivity)
  obtain ⟨_, hgeom⟩ := hc.resolve_left fun hp => by
    have hquarter : ell = (physical S code e : ℝ) + (e : ℝ) / 4 := hp.1
    linarith
  have hfirst := (hgeom t ht).1
  change 9 * (e : ℝ) / 20 ≤ ell - VariableEnvelope.A (t 0) at hfirst
  unfold VariableEnvelope.A at hfirst
  have hgap : (9 / 10 : ℝ) * e ≤ 2 * ell - 1 - coordinate N (p 0) := by
    have hpt : t 0 = coordinate N (p 0) := by simp [t, nativeThirdPoint]
    rw [hpt] at hfirst
    linarith
  have hqgap := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 2 * ell - 1 - coordinate N (p 0) by linarith)
  have hfirstExp : q * (tau + coordinate N (p 0)) < 2 * theta - 1 := by
    dsimp only [theta]
    linarith [hqgap]
  have hk (i : Fin 3) : key (l i) ≤ x ^ (q * (tau + coordinate N (p i))) := by
    calc
      _ ≤ (N : ℝ) ^ tau * (p i : ℝ) := (prime_at_rounded_endpoint hN (hp i).pos htau).2
      _ = (N : ℝ) ^ (tau + coordinate N (p i)) := by
        rw [Real.rpow_add hNpos, coordinate_power hN (hp i).pos]
      _ = _ := physical_power_eq_local hNpos hx _
  have hstrict : key (l 0) < B :=
    (hk 0).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx hfirstExp)
  have hpc1 : coordinate N (p 1) ≤ 19 / 125 := by
    simpa [t, nativeThirdPoint] using (box_coordinate_bounds S code t ht 1).2
  have hpc2 : coordinate N (p 2) ≤ 19 / 125 := by
    simpa [t, nativeThirdPoint] using (box_coordinate_bounds S code t ht 2).2
  have hscaled1 := mul_le_mul_of_nonneg_left hpc1 hqpos
  have hscaled2 := mul_le_mul_of_nonneg_left hpc2 hqpos
  have hfitExp : q * (tau + coordinate N (p 1)) + q * (tau + coordinate N (p 2)) ≤ 1 / 3 - zeta := by
    linarith
  have hfit : key (l 1) * key (l 2) ≤ A := by
    calc
      _ ≤ x ^ (q * (tau + coordinate N (p 1))) * x ^ (q * (tau + coordinate N (p 2))) :=
        mul_le_mul (hk 1) (hk 2) (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (q * (tau + coordinate N (p 1)) + q * (tau + coordinate N (p 2))) :=
        (Real.rpow_add hxpos _ _).symm
      _ ≤ A := Real.rpow_le_rpow_of_exponent_le hx.le hfitExp
  have htwo : 1 ≤ key (l 2) := by
    have h := ((hp 2).one_lt.le).trans (prime_at_rounded_endpoint hN (hp 2).pos htau).1
    change 1 ≤ (actualPrimeFineLabelIntegerUpper N tau (primeLabel N tau (p 2)).toNat : ℝ)
    exact_mod_cast h
  have hone : key (l 1) ≤ A := by
    have h := mul_le_mul_of_nonneg_left htwo (show 0 ≤ key (l 1) from Nat.cast_nonneg _)
    have hle : key (l 1) ≤ key (l 1) * key (l 2) := by simpa only [mul_one] using h
    exact hle.trans hfit
  have hlabels : (label N tau d).map Int.toNat = [l 0, l 1, l 2] := by
    simp only [label, hshape, List.map_cons, List.map_nil, l]
  have hbins : roundedWBins N tau A B C d = ⟨[l 1, l 2], [l 0], []⟩ := by
    dsimp only [key] at hone hfit
    unfold roundedWBins
    rw [hlabels]
    simp [fineSlots, fineInitial, complete, actualTwoCapacityGreedy, actualTwoCapacityStep,
      run, putLeft, wp, hone, hfit]
  change (roundedWBins N tau A B C d).left = _ ∧ (roundedWBins N tau A B C d).middle = _ ∧
    (roundedWBins N tau A B C d).right = _ ∧ wp key (roundedWBins N tau A B C d).middle < B
  rw [hbins]
  exact ⟨rfl, rfl, rfl, by simpa [wp] using hstrict⟩

end

end ImbalancedChen.P2OriginalLowerWSuccessfulEdge
