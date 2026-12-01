import ImbalancedChen.P2OriginalLowerWRoundedGroups
import ImbalancedChen.P2OriginalLowerWInheritedSupport
import ImbalancedChen.ActualSelectedPairFactorization

/-!
The three original local analytic monomials for the actual lower W
groups. The complete scale is x, and the second monomial keeps the target
power N^(7/32). The moving residue exponent bounds that target power
using the exact log ratio. Both original completion branches use the
same rounded labels and retain their actual physical coefficient.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedMonomials

noncomputable section

open P2LowerFiniteCellRounding (label «universe»)
open P2LowerCapPlanIntegerRetention (coordinate integerTrace retainEven)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff boxOfCode compactPlan baselineCap)
open P2OriginalLowerSelectedCapConstructor (Code BranchTable)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerBoxAuxiliary (auxiliary physical whole_box_auxiliary_dichotomy box_coordinate_bounds)
open P2OriginalLowerWInheritedSupport (retained_same_cap_W_dwell)
open P2OriginalLowerWRoundedAllocation (roundedWBins actual_rounded_W_allocation)
open P2OriginalLowerWRoundedGroups (actual_rounded_W_group_products)
open Part3.ActualCompactInitialSupport (physical_power_eq_local)
open Part3.ActualWThreeCapacityRun (wp)

/-- The manuscript's three local monomials, with the actual target
factor in the second bound. -/
def LocalFactorBounds (N x zeta A a b c : ℝ) : Prop :=
  A ^ 2 * b * c ^ 2 ≤ x ^ (1 - 4 * zeta) ∧
    N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 4 * zeta) ∧
    (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 39 * zeta / 8)

private theorem cover_pays_moving_residue (S : CompactStart) {mesh : ℕ} (code : Code mesh)
    (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (q kappa zeta : ℝ) (hq : 1 ≤ q) (hqUpper : q ≤ 1 + kappa)
    (hkappa : kappa ≤ (e : ℝ) / 4) (hzeta : zeta ≤ (e : ℝ) / 64)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) :
    let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
    theta ≤ 153 / 256 ∧ 8 * theta + 7 * (1 + 3 * kappa) / 32 ≤ 5 := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hlevel : (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ) := by
    rw [hW, Rat.cast_add]
  obtain ⟨_, _, hc⟩ := whole_box_auxiliary_dichotomy S code e he hmesh kappa hkappa
  obtain ⟨_, hWreserves⟩ := hc.resolve_left fun h => by
    have hquarter : (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ) / 4 := h.1
    linarith
  have hpoint := (hWreserves t ht).2.1
  dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hpoint
  have ht2 := (box_coordinate_bounds S code t ht 2).1
  have hell : (auxiliary S code e : ℝ) ≤ 153 / 256 - (e : ℝ) := by linarith
  have hscale := mul_le_mul_of_nonneg_left
    (show (auxiliary S code e : ℝ) ≤ 1 by linarith) (sub_nonneg.mpr hq)
  exact ⟨by linarith, by linarith⟩

private theorem third_monomial_log {A a b c : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log ((A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2) =
      (23 / 16 : ℝ) * Real.log A + Real.log a +
        (73 / 16 : ℝ) * Real.log b + (39 / 16 : ℝ) * Real.log c := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) ha.ne', Real.log_mul (by positivity) hA.ne',
    Real.log_rpow (div_pos (mul_pos hA hc) hb),
    Real.log_div (mul_ne_zero hA.ne' hc.ne') hb.ne', Real.log_mul hA.ne' hc.ne']
  simp only [Real.log_pow]
  ring

/-- The successful case uses the three original capacities, with the
moving residue charge in its second monomial. -/
private theorem successful_W_moving_bounds {x zeta theta alpha A a b c : ℝ}
    (hx : 1 < x) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (htop : theta ≤ 153 / 256) (hcharge : 8 * theta + 7 * alpha / 32 ≤ 5) (haA : a ≤ A)
    (hbB : b ≤ x ^ (2 * theta - 1)) (hcC : c ≤ x ^ (1 - theta - 2 * zeta) / A) :
    A ^ 2 * b * c ^ 2 ≤ x ^ (1 - 4 * zeta) ∧
      x ^ (7 * alpha / 32) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 4 * zeta) ∧
      (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 39 * zeta / 8) := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hAc : A * c ≤ x ^ (1 - theta - 2 * zeta) := by
    simpa only [mul_comm] using (le_div_iff₀ hA).1 hcC
  have hlogAc := (Real.le_rpow_iff_log_le (mul_pos hA hc) hxpos).1 hAc
  rw [Real.log_mul hA.ne' hc.ne'] at hlogAc
  have hlogb := (Real.le_rpow_iff_log_le hb hxpos).1 hbB
  have hloga := (Real.log_le_log_iff ha hA).2 haA
  have hxlog := (Real.log_pos hx).le
  have hbudget := mul_le_mul_of_nonneg_right hcharge hxlog
  have htopLog := mul_le_mul_of_nonneg_right htop hxlog
  refine ⟨?_, ?_, ?_⟩
  · apply Real.le_rpow_of_log_le hxpos
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hb.ne']
    simp only [Real.log_pow, Nat.cast_ofNat]
    nlinarith only [hlogAc, hlogb]
  · apply Real.le_rpow_of_log_le hxpos
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) ha.ne', Real.log_mul (by positivity) hA.ne',
      Real.log_rpow hxpos]
    simp only [Real.log_pow]
    nlinarith only [hlogAc, hlogb, hloga, hbudget]
  · apply Real.le_rpow_of_log_le hxpos
    rw [third_monomial_log hA ha hb hc]
    nlinarith only [hlogAc, hlogb, hloga, htopLog, hxlog]

private theorem completed_W_local_bounds {N x zeta theta alpha A a b c : ℝ}
    (hN : 0 < N) (hx : 1 < x) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hscale : Real.log N / Real.log x ≤ alpha) (htop : theta ≤ 153 / 256)
    (hcharge : 8 * theta + 7 * alpha / 32 ≤ 5)
    (hcases :
      (a ≤ A ∧ b ≤ x ^ (2 * theta - 1) ∧ c ≤ x ^ (1 - theta - 2 * zeta) / A) ∨
      (x ^ (2 * theta - 1) < b ∧
        b ≤ x ^ (2 * theta - 1) *
          x ^ (actualSelectedSubproductUpper alpha theta - (2 * theta - 1)) ∧
        a ≤ A ∧ c ≤ x ^ (theta - 2 * zeta) / (A * b))) :
    LocalFactorBounds N x zeta A a b c := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hsecond (h : x ^ (7 * alpha / 32) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 4 * zeta)) :
      N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤ x ^ (2 - 4 * zeta) := by
    have hp : N ^ (7 / 32 : ℝ) ≤ x ^ (7 * alpha / 32) := by
      rw [physical_power_eq_local hN hx]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ A * a * b ^ 5 * c ^ 2 by positivity)
    have hproduct : N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤
        x ^ (7 * alpha / 32) * A * a * b ^ 5 * c ^ 2 := by
      simpa only [mul_assoc] using hmul
    exact hproduct.trans h
  rcases hcases with ⟨hleft, hmiddle, hright⟩ | ⟨hlow, hupp, hleft, hright⟩
  · have hfixed := successful_W_moving_bounds hx hA ha hb hc htop hcharge hleft hmiddle hright
    exact ⟨hfixed.1, hsecond hfixed.2.1, hfixed.2.2⟩
  · have hupper : b ≤ x ^ actualSelectedSubproductUpper alpha theta := by
      have hExp : (2 * theta - 1) +
          (actualSelectedSubproductUpper alpha theta - (2 * theta - 1)) =
            actualSelectedSubproductUpper alpha theta := by ring
      rwa [← Real.rpow_add hxpos, hExp] at hupp
    have hcap : A * b * c ≤ x ^ (theta - 2 * zeta) := by
      simpa only [mul_comm] using (le_div_iff₀ (mul_pos hA hb)).1 hright
    have h := selectedPair_monomials hx hA ha hb hc hcap hlow.le hupper hleft
    exact ⟨h.1, hsecond h.2.1, h.2.2⟩

private theorem local_bounds_at_group_products {N x zeta A a b c a' b' c' : ℝ}
    (hN : 0 < N) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (haa : a ≤ a') (hbb : b ≤ b') (hcc : c ≤ c')
    (h : LocalFactorBounds N x zeta A a' b' c') : LocalFactorBounds N x zeta A a b c := by
  have ha' := ha.trans_le haa
  have hb' := hb.trans_le hbb
  have hc' := hc.trans_le hcc
  refine ⟨?_, ?_, ?_⟩
  · calc
      A ^ 2 * b * c ^ 2 ≤ A ^ 2 * b' * c' ^ 2 := by gcongr
      _ ≤ _ := h.1
  · calc
      N ^ (7 / 32 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤
          N ^ (7 / 32 : ℝ) * A * a' * b' ^ 5 * c' ^ 2 := by gcongr
      _ ≤ _ := h.2.1
  · have hmono : (A * c / b) ^ (7 / 16 : ℝ) * A * a * b ^ 5 * c ^ 2 ≤
        (A * c' / b') ^ (7 / 16 : ℝ) * A * a' * b' ^ 5 * c' ^ 2 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [third_monomial_log hA ha hb hc, third_monomial_log hA ha' hb' hc']
      linarith [(Real.log_le_log_iff ha ha').mpr haa, (Real.log_le_log_iff hb hb').mpr hbb,
        (Real.log_le_log_iff hc hc').mpr hcc]
    exact hmono.trans h.2.2

/-- The native retained trace supplies physical support at the actual W
cap. Its one rounded label allocation gives both the packet bounds for
the fixed endpoints and the same bounds for the actual natural factors. -/
theorem actual_rounded_W_group_monomials (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (table : BranchTable mesh) (seedBuffer : ℝ) {N : ℕ} (hN : 1 < (N : ℝ)) (cap : ℕ)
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
    (p : Fin 3 → ℕ) (tail : List ℕ)
    (hshape : witness.primeFactorsList.reverse = p 0 :: p 1 :: p 2 :: tail)
    (htrace :
      let P := compactPlan S table seedBuffer
      let a := (S.epsilon : ℝ)
      let b := (startCutoff S.start : ℝ)
      let seed := baselineCap seedBuffer
      (integerTrace P a b seed N [p 2, p 1, p 0]).cap = (physical S code e : ℝ) ∧
        (integerTrace P a b seed N witness.primeFactorsList).cap = (physical S code e : ℝ) ∧
        retainEven P a b seed N witness.primeFactorsList = true)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t)
    (ht0 : t 0 = coordinate N (p 0)) (ht1 : t 1 = coordinate N (p 1))
    (ht2 : t 2 = coordinate N (p 2)) (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ x ^ (1 / 3 : ℝ)) :
    let q := Real.log (N : ℝ) / Real.log x
    let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
    let B := x ^ (2 * theta - 1)
    let C := x ^ (1 - theta - 2 * zeta) / A
    let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
    let g := roundedWBins N tau A B C d
    let retain := retainEven (compactPlan S table seedBuffer) (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (baselineCap seedBuffer) N
    LocalFactorBounds (N : ℝ) x zeta A (wp key g.left) (wp key g.middle) (wp key g.right) ∧
      P2LowerFiniteCellBetaCompiler.rho retain N cap w z tau L (small * d) =
        P2LowerFiniteCellBetaCompiler.rho retain N cap w z tau L (small * witness) ∧
      ∃ left middle right,
        left ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left ∧
        middle ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle ∧
        right ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right ∧
        left.prod * middle.prod * right.prod = d ∧
        LocalFactorBounds (N : ℝ) x zeta A (left.prod : ℝ) (middle.prod : ℝ) (right.prod : ℝ) := by
  let q := Real.log (N : ℝ) / Real.log x
  let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
  let B := x ^ (2 * theta - 1)
  let C := x ^ (1 - theta - 2 * zeta) / A
  let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
  let g := roundedWBins N tau A B C d
  let retain := retainEven (compactPlan S table seedBuffer) (S.epsilon : ℝ)
    (startCutoff S.start : ℝ) (baselineCap seedBuffer) N
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN
  have hApos := zero_lt_one.trans_le hA
  have hprime : ∀ r ∈ p 0 :: p 1 :: p 2 :: tail, r.Prime := by
    intro r hr
    apply Nat.prime_of_mem_primeFactorsList
    apply List.mem_reverse.mp
    rwa [hshape]
  have hp : ∀ i, (p i).Prime := by
    intro i
    apply hprime
    fin_cases i <;> simp
  have htailPrime : ∀ r ∈ tail, r.Prime := fun r hr => hprime r (by simp [hr])
  have htailSort : tail.Pairwise (· ≥ ·) := by
    have hs : witness.primeFactorsList.reverse.Pairwise (· ≥ ·) :=
      (Nat.primeFactorsList_sorted witness).reverse.pairwise
    rw [hshape] at hs
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).2
  have hword : witness.primeFactorsList.reverse = [p 0, p 1, p 2] ++ tail := hshape
  have hrev : ([p 0, p 1, p 2] ++ tail).reverse = witness.primeFactorsList := by
    rw [← hword, List.reverse_reverse]
  obtain ⟨hheadCap, hwholeCap, hret⟩ := htrace
  have hphysical : actualDwellSupport ((N : ℝ) ^ (physical S code e : ℝ))
      witness.primeFactorsList.reverse := by
    rw [hword]
    exact retained_same_cap_W_dwell S table seedBuffer hN code e he heSmall hmesh hW
      p hp t ht ht0 ht1 ht2 tail htailPrime htailSort hheadCap
      (by simpa only [hrev] using hwholeCap) (by simpa only [hrev] using hret)
  obtain ⟨hperm, hcases, hρ⟩ := actual_rounded_W_allocation S code e he heSmall hmesh hW
    retain hN cap w z L x hx kappa zeta hq hqUpper hkappa hzeta hzetaSmall htau htauSmall
    R hwidth hsmall hd hwitness hlabel hlen hphysical p tail hshape t ht ht0 ht1 ht2 A hA hAupper
  obtain ⟨left, middle, right, hl, hm, hr, hprod, hle, hme, hre⟩ :=
    actual_rounded_W_group_products hN htau hd hperm
  have hpositive (ls word : List ℕ)
      (hls : ls ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word) : (0 : ℝ) < ls.prod := by
    have hp' := actualPrimeSlotBox_prime (actualPrimeFineLabelFinset N tau) word
      (fun _ _ _ hq' => (mem_actualPrimeFineLabelFinset.mp hq').1) ls hls
    exact_mod_cast List.prod_pos (fun r hmem => (hp' r hmem).pos)
  have hlpos := hpositive left g.left hl
  have hmpos := hpositive middle g.middle hm
  have hrpos := hpositive right g.right hr
  obtain ⟨htop, hcharge⟩ := cover_pays_moving_residue S code e he hmesh hW q kappa zeta
    hq hqUpper hkappa hzetaSmall t ht
  have hscale : q ≤ 1 + 3 * kappa := by
    change 1 ≤ q at hq
    change q ≤ 1 + kappa at hqUpper
    linarith
  have hD : q * (auxiliary S code e : ℝ) = theta - 2 * zeta := by
    dsimp [theta]
    ring
  have hkeys : LocalFactorBounds (N : ℝ) x zeta A (wp key g.left) (wp key g.middle) (wp key g.right) := by
    apply completed_W_local_bounds hNpos hx hApos (hlpos.trans_le hle)
      (hmpos.trans_le hme) (hrpos.trans_le hre) hscale htop hcharge
    rcases hcases with hsuccess | ⟨hlow, hupper, hleft, hright⟩
    · exact Or.inl hsuccess
    · change wp key g.right ≤ x ^ (q * (auxiliary S code e : ℝ)) / (A * wp key g.middle) at hright
      rw [hD] at hright
      exact Or.inr ⟨hlow, hupper, hleft, hright⟩
  exact ⟨hkeys, hρ, left, middle, right, hl, hm, hr, hprod,
    local_bounds_at_group_products hNpos hApos hlpos hmpos hrpos hle hme hre hkeys⟩

end

end ImbalancedChen.P2OriginalLowerWRoundedMonomials
