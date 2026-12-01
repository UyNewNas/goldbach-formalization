import ImbalancedChen.P2OriginalLowerWRoundedEndpoints
import ImbalancedChen.Part3ActualWFineWordAdapter

/-!
The W allocation is run once on the lower compiler's actual rounded
label word. The retained W witness supplies its support and logarithmic
reserves. The output groups depend only on the ordered labels and the
original local capacities, and belong to the existing W completion.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedAllocation

noncomputable section

open P2LowerFiniteCellRounding (label primeLabel «universe»)
open P2LowerCapPlanIntegerRetention (coordinate coordinate_power)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff boxOfCode)
open P2OriginalLowerSelectedCapConstructor (Code)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerBoxAuxiliary (auxiliary physical rescueFloor rescueFloor_le_point
  box_coordinate_bounds)
open P2OriginalLowerWCover (whole_box_local_W_initialization)
open P2OriginalLowerWRoundedEndpoints
open Part3.ActualCompactInitialSupport (physical_power_eq_local)
open Part3.ActualWThreeCapacityRun (Bins Bounded wp)
open Part3.ActualWFineWordAdapter (fineSlots fineSlots_correct flatten)
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation (PrefixSquareBound)

/-- The original W run, frozen on the lower compiler's existing rounded
label list. The caller of the correctness theorem has at least three slots. -/
def roundedWBins (N : ℕ) (tau A B C : ℝ) (d : ℕ) : Bins ℕ :=
  let word := (label N tau d).map Int.toNat
  fineSlots N tau A B C (fun i => (word[i.val]?).getD 0) (word.drop 3)

private theorem local_W_cover_le_cap (S : CompactStart) {mesh : ℕ} (code : Code mesh)
    (e : ℚ) (he : 0 < e) (hW : auxiliary S code e = physical S code e + e)
    (q kappa zeta : ℝ) (hq : 1 ≤ q) (hqUpper : q ≤ 1 + kappa)
    (hkappa : kappa ≤ (e : ℝ) / 4) (hzeta : zeta ≤ (e : ℝ) / 64)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) :
    q * (auxiliary S code e : ℝ) + 2 * zeta ≤ 153 / 256 := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hfloor := rescueFloor_le_point S code t ht
  have hbox0 := (box_coordinate_bounds S code t ht 0).2
  have hbox2 := (box_coordinate_bounds S code t ht 2).1
  have hmax : max (VariableEnvelope.A (t 0)) (VariableEnvelope.B (t 2)) ≤ (153 / 256 : ℝ) := by
    apply max_le
    · unfold VariableEnvelope.A
      linarith
    · unfold VariableEnvelope.B VariableEnvelope.cap
      linarith
  have hphys : (physical S code e : ℝ) = (rescueFloor S code : ℝ) - 2 * (e : ℝ) := by
    simp [physical]
  have haux : (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ) := by
    rw [hW, Rat.cast_add]
  have hell : (auxiliary S code e : ℝ) ≤ 153 / 256 - (e : ℝ) := by
    linarith [hfloor.trans hmax]
  have hscale := mul_le_mul_of_nonneg_left
    (show (auxiliary S code e : ℝ) ≤ 1 by linarith) (sub_nonneg.mpr hq)
  linarith

private theorem rounded_key_le_local {N p : ℕ} (hN : 1 < (N : ℝ)) (hp : 0 < p)
    {tau x : ℝ} (htau : 0 < tau) (hx : 1 < x) :
    let q := Real.log (N : ℝ) / Real.log x
    (actualPrimeFineLabelIntegerUpper N tau (primeLabel N tau p).toNat : ℝ) ≤
      x ^ (q * coordinate N p + q * tau) := by
  let q := Real.log (N : ℝ) / Real.log x
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN
  calc
    _ ≤ (N : ℝ) ^ tau * p := (prime_at_rounded_endpoint hN hp htau).2
    _ = (N : ℝ) ^ (tau + coordinate N p) := by
      rw [Real.rpow_add hNpos, coordinate_power hN hp]
    _ = x ^ (q * (tau + coordinate N p)) := physical_power_eq_local hNpos hx _
    _ = _ := by
      congr 1
      ring

/-- The native W geometry proves all inputs to the original deterministic
three-bin run. Both completion branches apply to the same fixed lower
label word and preserve the actual attached coefficient on this fibre. -/
theorem actual_rounded_W_allocation (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (retainEven : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ)) (cap : ℕ)
    (w z L x : ℝ) (hx : 1 < x) (kappa zeta : ℝ)
    (hq : 1 ≤ Real.log (N : ℝ) / Real.log x)
    (hqUpper : Real.log (N : ℝ) / Real.log x ≤ 1 + kappa)
    (hkappa : kappa ≤ (e : ℝ) / 4) (hzeta : 0 ≤ zeta) (hzetaSmall : zeta ≤ (e : ℝ) / 64)
    {tau : ℝ} (htau : 0 < tau) (htauSmall : (Real.log (N : ℝ) / Real.log x) * tau ≤ (e : ℝ) / 64)
    (R : ℕ) (hwidth : tau * (R + 1) ≤ (e : ℝ))
    {d witness small : ℕ} (hsmall : small ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w z) (hwitness : witness ∈ «universe» N cap w z)
    (hlabel : label N tau d = label N tau witness)
    (hlen : witness.primeFactorsList.length ≤ R)
    (hphysical : actualDwellSupport ((N : ℝ) ^ (physical S code e : ℝ))
      witness.primeFactorsList.reverse)
    (p : Fin 3 → ℕ) (tail : List ℕ)
    (hshape : witness.primeFactorsList.reverse = p 0 :: p 1 :: p 2 :: tail)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t)
    (ht0 : t 0 = coordinate N (p 0)) (ht1 : t 1 = coordinate N (p 1))
    (ht2 : t 2 = coordinate N (p 2)) (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ x ^ (1 / 3 : ℝ)) :
    let q := Real.log (N : ℝ) / Real.log x
    let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
    let B := x ^ (2 * theta - 1)
    let C := x ^ (1 - theta - 2 * zeta) / A
    let U := x ^ (actualSelectedSubproductUpper (1 + 3 * kappa) theta - (2 * theta - 1))
    let D := x ^ (q * (auxiliary S code e : ℝ))
    let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
    let out := roundedWBins N tau A B C d
    (flatten out).Perm ((label N tau d).map Int.toNat) ∧
      (Bounded key A B C out ∨
        (B < wp key out.middle ∧ wp key out.middle ≤ B * U ∧ wp key out.left ≤ A ∧
          wp key out.right ≤ D / (A * wp key out.middle))) ∧
      P2LowerFiniteCellBetaCompiler.rho retainEven N cap w z tau L (small * d) =
        P2LowerFiniteCellBetaCompiler.rho retainEven N cap w z tau L (small * witness) := by
  let q := Real.log (N : ℝ) / Real.log x
  let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
  let B := x ^ (2 * theta - 1)
  let C := x ^ (1 - theta - 2 * zeta) / A
  let U := x ^ (actualSelectedSubproductUpper (1 + 3 * kappa) theta - (2 * theta - 1))
  let D := x ^ (q * (auxiliary S code e : ℝ))
  let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
  let index := fun r => (primeLabel N tau r).toNat
  let labels := fun i : Fin 3 => index (p i)
  let later := tail.map index
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hqpos : 0 ≤ q := zero_le_one.trans hq
  obtain ⟨hfirst, hsecond, hthird⟩ := whole_box_local_W_initialization S code e he heSmall
    hmesh hW q kappa zeta (q * tau) hq hqUpper hkappa hzeta hzetaSmall htauSmall t ht
  have hcap := local_W_cover_le_cap S code e he hW q kappa zeta hq hqUpper hkappa hzetaSmall t ht
  have hC : 1 ≤ C := by
    apply (le_div_iff₀ hApos).mpr
    rw [one_mul]
    apply hAupper.trans (Real.rpow_le_rpow_of_exponent_le hx.le ?_)
    change theta ≤ 153 / 256 at hcap
    linarith
  have hprime : ∀ r ∈ p 0 :: p 1 :: p 2 :: tail, r.Prime := by
    intro r hr
    apply Nat.prime_of_mem_primeFactorsList
    apply List.mem_reverse.mp
    rwa [hshape]
  have hp0 := (hprime (p 0) (by simp)).pos
  have hp1 := (hprime (p 1) (by simp)).pos
  have hlateSort : (p 2 :: tail).Pairwise (· ≥ ·) := by
    have hs : witness.primeFactorsList.reverse.Pairwise (· ≥ ·) :=
      (Nat.primeFactorsList_sorted witness).reverse.pairwise
    rw [hshape] at hs
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
  have hfirstKey : key (labels 0) ≤ B := by
    have hk := rounded_key_le_local hN hp0 htau hx
    rw [← ht0] at hk
    exact hk.trans (Real.rpow_le_rpow_of_exponent_le hx.le hfirst)
  have hsecondKey : key (labels 1) ^ 2 ≤ A * C := by
    have hk := rounded_key_le_local hN hp1 htau hx
    rw [← ht1] at hk
    calc
      _ ≤ (x ^ (q * t 1 + q * tau)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
      _ = x ^ (2 * (q * t 1 + q * tau)) := by
        rw [← Real.rpow_mul_natCast hxpos.le]
        norm_num [mul_comm]
      _ ≤ x ^ (1 - theta - 2 * zeta) := Real.rpow_le_rpow_of_exponent_le hx.le hsecond
      _ = A * C := by
        dsimp [C]
        field_simp
  have hlateKey : ∀ l ∈ labels 2 :: later, key l ≤ U := by
    intro l hl
    have hl' : l ∈ (p 2 :: tail).map index := hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl'
    have hpr := (hprime r (by simp only [List.mem_cons] at hr ⊢; tauto)).pos
    have hle : r ≤ p 2 := by
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hlateSort).1 r hr'
    have hcoord : coordinate N r ≤ t 2 := by
      rw [ht2]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr hpr) (by exact_mod_cast hle)) (Real.log_pos hN).le
    have hs := mul_le_mul_of_nonneg_left hcoord hqpos
    have hbound : q * coordinate N r + q * tau ≤
        actualSelectedSubproductUpper (1 + 3 * kappa) theta - (2 * theta - 1) := by
      change q * t 2 + q * tau ≤
        actualSelectedSubproductUpper (1 + 3 * kappa) theta - (2 * theta - 1) at hthird
      linarith only [hs, hthird]
    exact (rounded_key_le_local hN hpr htau hx).trans (Real.rpow_le_rpow_of_exponent_le hx.le hbound)
  have hkeypos : ∀ l ∈ labels 0 :: labels 1 :: labels 2 :: later, 0 < key l := by
    intro l hl
    have hl' : l ∈ (p 0 :: p 1 :: p 2 :: tail).map index := hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl'
    have hpr := (hprime r hr).pos
    have hu := (prime_at_rounded_endpoint hN hpr htau).1
    change (0 : ℝ) < (actualPrimeFineLabelIntegerUpper N tau (primeLabel N tau r).toNat : ℝ)
    exact_mod_cast hpr.trans_le hu
  have hword : (label N tau d).map Int.toNat = labels 0 :: labels 1 :: labels 2 :: later := by
    rw [hlabel, label, hshape]
    simp only [List.map_cons, List.map_map, Function.comp_def, labels, later, index]
  obtain ⟨hDwell, hρ⟩ := original_rounded_W_fibre_endpoint_and_rho S code e he hW retainEven
    hN cap w z L x hx htau R hwidth hsmall hd hwitness hlabel hlen hphysical
  have hmap : roundedEndpointWord N tau d =
      ((label N tau d).map Int.toNat).map (actualPrimeFineLabelIntegerUpper N tau) := by
    simp [roundedEndpointWord, List.map_map, Function.comp_def]
  change actualDwellSupport D (roundedEndpointWord N tau d) at hDwell
  rw [hmap, hword] at hDwell
  have hfull : PrefixSquareBound key D (labels 0 :: labels 1 :: labels 2 :: later) := by
    intro i hi
    have hh := hDwell i (by simpa only [List.length_map] using hi)
    simpa only [← List.map_take, List.map_map, List.getElem_map, Function.comp_def] using hh
  obtain ⟨hperm, hbounded⟩ := fineSlots_correct N tau labels later hA hC hkeypos
    hfirstKey hsecondKey hlateKey hfull
  have hbins : roundedWBins N tau A B C d = fineSlots N tau A B C labels later := by
    unfold roundedWBins
    rw [hword]
    congr 1
  change (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat) ∧
    (Bounded key A B C (roundedWBins N tau A B C d) ∨ _) ∧ _
  rw [hbins, hword]
  exact ⟨hperm, hbounded, hρ⟩

end

end ImbalancedChen.P2OriginalLowerWRoundedAllocation
