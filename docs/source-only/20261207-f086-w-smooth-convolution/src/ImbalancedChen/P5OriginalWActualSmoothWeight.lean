import ImbalancedChen.P5OriginalPresievedOuterSmoothRow
import ImbalancedChen.P5OriginalWWholeAtomGeometry

/-!
F086: the four actual prefix smooth factors, recognized on the original
disjoint prime alphabet and extended multiplicatively with prime
multiplicity.  This weight is attached to the already normalized W
groups.  The original rough selector and squarefree test are not removed.
-/

namespace ImbalancedChen.P5Z.OriginalWActualSmoothWeight
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells

abbrev prefixPrimeSet (N : ℕ) (aP bP : Fin 4 → ℝ) (i : Fin 4) : Finset ℕ :=
  roughPrimeFinset N (Nat.ceil ((N : ℝ) ^ bP i))
    ((N : ℝ) ^ aP i) ((N : ℝ) ^ bP i)

def primeSmoothWeight (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (p : ℕ) : ℝ :=
  ∏ i : Fin 4, if p ∈ prefixPrimeSet N aP bP i then
    U1011CompactLogIntervalSmoothing.weight inner delta
      (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
      (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
      (Real.log (p : ℝ) / Real.log (N : ℝ))
    else 1

def smoothWeight (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (q : ℕ) : ℝ :=
  if q = 0 then 0 else
    (q.primeFactorsList.map (primeSmoothWeight N aP bP inner delta fine cell)).prod

theorem primeSmoothWeight_bounds (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (p : ℕ) :
    0 ≤ primeSmoothWeight N aP bP inner delta fine cell p ∧
      primeSmoothWeight N aP bP inner delta fine cell p ≤ 1 := by
  have h (i : Fin 4) :
      0 ≤ (if p ∈ prefixPrimeSet N aP bP i then
        U1011CompactLogIntervalSmoothing.weight inner delta
          (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
          (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
          (Real.log (p : ℝ) / Real.log (N : ℝ)) else 1) ∧
      (if p ∈ prefixPrimeSet N aP bP i then
        U1011CompactLogIntervalSmoothing.weight inner delta
          (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
          (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
          (Real.log (p : ℝ) / Real.log (N : ℝ)) else 1) ≤ 1 := by
    split
    · exact U1011CompactLogIntervalSmoothing.bounds inner delta _ _ _
    · norm_num
  constructor
  · exact Finset.prod_nonneg (fun i _ => (h i).1)
  · apply (Finset.prod_le_prod (fun i _ => (h i).1) (fun i _ => (h i).2)).trans_eq
    simp

theorem smoothWeight_one (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) :
    smoothWeight N aP bP inner delta fine cell 1 = 1 := by
  simp [smoothWeight]

theorem smoothWeight_mul (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (m n : ℕ) :
    smoothWeight N aP bP inner delta fine cell (m * n) =
      smoothWeight N aP bP inner delta fine cell m *
        smoothWeight N aP bP inner delta fine cell n := by
  by_cases hm : m = 0
  · subst m
    simp [smoothWeight]
  by_cases hn : n = 0
  · subst n
    simp [smoothWeight]
  simp only [smoothWeight, if_neg hm, if_neg hn, if_neg (Nat.mul_ne_zero hm hn)]
  simpa only [List.map_append, List.prod_append] using
    ((Nat.perm_primeFactorsList_mul hm hn).map
      (primeSmoothWeight N aP bP inner delta fine cell)).prod_eq

theorem smoothWeight_prime (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) {p : ℕ}
    (hp : Nat.Prime p) :
    smoothWeight N aP bP inner delta fine cell p =
      primeSmoothWeight N aP bP inner delta fine cell p := by
  simp [smoothWeight, hp.ne_zero, Nat.primeFactorsList_prime hp]

theorem smoothWeight_bounds (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (q : ℕ) :
    0 ≤ smoothWeight N aP bP inner delta fine cell q ∧
      smoothWeight N aP bP inner delta fine cell q ≤ 1 := by
  have h (ps : List ℕ) :
      0 ≤ (ps.map (primeSmoothWeight N aP bP inner delta fine cell)).prod ∧
      (ps.map (primeSmoothWeight N aP bP inner delta fine cell)).prod ≤ 1 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      have hp := primeSmoothWeight_bounds N aP bP inner delta fine cell p
      exact ⟨mul_nonneg hp.1 ih.1,
        (mul_le_mul hp.2 ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩
  unfold smoothWeight
  split
  · norm_num
  · exact h q.primeFactorsList

theorem primeSmoothWeight_eq_one (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) {p : ℕ}
    (hp : ∀ i, p ∉ prefixPrimeSet N aP bP i) :
    primeSmoothWeight N aP bP inner delta fine cell p = 1 := by
  simp [primeSmoothWeight, hp]

theorem primeSmoothWeight_of_below (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) {p : ℕ} {z : ℝ}
    (hp : (p : ℝ) < z) (hcut : ∀ i, z ≤ (N : ℝ) ^ aP i) :
    primeSmoothWeight N aP bP inner delta fine cell p = 1 := by
  apply primeSmoothWeight_eq_one
  intro i hmem
  have hlo := (mem_roughPrimeFinset.mp hmem).2.2.2.1
  exact (not_lt_of_ge ((hcut i).trans hlo)) hp

theorem primeSmoothWeight_on_prefix (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) {i : Fin 4} {p : ℕ}
    (hdis : ∀ i j : Fin 4, i ≠ j →
      Disjoint (prefixPrimeSet N aP bP i) (prefixPrimeSet N aP bP j))
    (hp : p ∈ prefixPrimeSet N aP bP i) :
    primeSmoothWeight N aP bP inner delta fine cell p =
      U1011CompactLogIntervalSmoothing.weight inner delta
        (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
        (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
        (Real.log (p : ℝ) / Real.log (N : ℝ)) := by
  rw [primeSmoothWeight, Finset.prod_eq_single i]
  · exact if_pos hp
  · intro j _ hji
    apply if_neg
    intro hj
    exact Finset.disjoint_left.mp (hdis j i hji) hj hp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem smoothWeight_small (N : ℕ) (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    {cap e : ℕ} {w : ℝ} (he : e ∈ actualSmallRosserSupport N cap w)
    (hcut : ∀ i, w ≤ (N : ℝ) ^ aP i) :
    smoothWeight N aP bP inner delta fine cell e = 1 := by
  have hs := actualSmallRosserSupport_smallPrimeSupportedAt N cap w he
  rw [smoothWeight, if_neg hs.1]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact primeSmoothWeight_of_below N aP bP inner delta fine cell
    (hs.2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)) hcut

open U11Integral
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters OriginalOrdinaryCommonBetaModel
open OriginalOrdinaryResidualArithmeticFactor
open OriginalPresievedOuterAtomSupport OriginalPresievedOuterAtomCoefficient
open OriginalPresievedOuterAtomArithmetic OriginalPresievedOuterSmoothRow
open U1011FourDimensionalSmoothBoxAtoms U1011CompactLogIntervalSmoothing

/-- The actual W common-alphabet disjointness supplies the four prefix
prime-set disjointness needed below; it is not a new geometric premise. -/
theorem prefixPrimeSet_disjoint_of_alphabet (N cap : ℕ) (w Z : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ)
    (hdis : ∀ i k : ℕ, i ≠ k →
      Disjoint (OriginalWWholeAtomNormalized.labelSet N cap w Z aP bP aR bR i)
        (OriginalWWholeAtomNormalized.labelSet N cap w Z aP bP aR bR k)) :
    ∀ i k : Fin 4, i ≠ k →
      Disjoint (prefixPrimeSet N aP bP i) (prefixPrimeSet N aP bP k) := by
  intro i k hik
  have hv : i.val ≠ k.val := fun h => hik (Fin.ext h)
  simpa [OriginalWWholeAtomNormalized.labelSet, prefixPrimeSet, i.isLt, k.isLt]
    using hdis i.val k.val hv

/-- On the original prefix/small/retained-rough support, the completely
multiplicative smooth weight is exactly the four original prefix factors.
The rough selector is a premise on the SAME d; it is not derived from
the padded W endpoint allocation. -/
theorem smoothWeight_actual_physical_product
    {N cap e d : ℕ} {w Z L : ℝ}
    (aP bP : Fin 4 → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    (hdis : ∀ i k : Fin 4, i ≠ k →
      Disjoint (prefixPrimeSet N aP bP i) (prefixPrimeSet N aP bP k))
    (hwZ : w ≤ Z) (hcut : ∀ i, Z ≤ (N : ℝ) ^ aP i)
    (t : Fin 4 → ℕ) (ht : t ∈ actualPrimeBoxTuples N aP bP)
    (he : e ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    smoothWeight N aP bP inner delta fine cell ((∏ i, t i) * (e * d)) =
      ∏ i : Fin 4, weight inner delta
        (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
        (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
        (Real.log (t i : ℝ) / Real.log (N : ℝ)) := by
  have htP (i : Fin 4) : t i ∈ prefixPrimeSet N aP bP i := by
    exact (mem_roughPrimeFinset_iff_of_cutoff_le_cap (Nat.le_ceil _)).mpr
      (mem_actualPrimeBoxTuples_iff.mp ht i)
  have heG : smoothWeight N aP bP inner delta fine cell e = 1 :=
    smoothWeight_small N aP bP inner delta fine cell he (fun i => hwZ.trans (hcut i))
  have hdG : smoothWeight N aP bP inner delta fine cell d = 1 := by
    rw [smoothWeight, if_neg (fixedRoughSupport_squarefree _ _ _ _ _ hd).ne_zero]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    apply primeSmoothWeight_of_below N aP bP inner delta fine cell
      (mem_roughPrimeUniverse_upper
      (fixedRoughSupport_primeFactors_mem (ordinaryRetainOdd L) N cap w Z hd
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))) hcut
  have hprod : ∀ S : Finset (Fin 4),
      smoothWeight N aP bP inner delta fine cell (∏ i ∈ S, t i) =
        ∏ i ∈ S, smoothWeight N aP bP inner delta fine cell (t i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using smoothWeight_one N aP bP inner delta fine cell
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        smoothWeight_mul N aP bP inner delta fine cell, ih]
  have hprefix : smoothWeight N aP bP inner delta fine cell (∏ i, t i) =
      ∏ i : Fin 4, weight inner delta
        (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
        (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
        (Real.log (t i : ℝ) / Real.log (N : ℝ)) := by
    rw [hprod]
    apply Finset.prod_congr rfl
    intro i _
    rw [smoothWeight_prime N aP bP inner delta fine cell
      (mem_actualPrimeBoxTuples_iff.mp ht i).1]
    exact primeSmoothWeight_on_prefix N aP bP inner delta fine cell hdis (htP i)
  rw [smoothWeight_mul N aP bP inner delta fine cell,
    smoothWeight_mul N aP bP inner delta fine cell, heG, hdG,
    one_mul, mul_one, hprefix]

/-- Direct all-q consumer of the accepted physical fibre identity. The
SAME outerSigma is its multiplicative smooth weight times the original
prefix/small/retained-rough fibre sum. The rough selector, rank sign and
common beta remain literal, including zero beta and rough rank zero. -/
theorem actual_outerSigma_eq_smoothWeight_rank_beta_fibres {n N : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} (hN : 1 < N) (heta : 0 < eta)
    (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : Grid n) (hj : j ∈ selectedCells n)
    (aP bP : Fin 4 → ℝ)
    (hsep : ∀ i : Fin 3, bP i.succ ≤ aP i.castSucc)
    (hcut : ∀ i, (cutoffExponent (boxPolicy (gridBox n j))
      (gridBox n j) eta : ℝ) ≤ aP i)
    (hdis : ∀ i k : Fin 4, i ≠ k →
      Disjoint (prefixPrimeSet N aP bP i) (prefixPrimeSet N aP bP k))
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (q : ℕ) :
    let p := boxPolicy (gridBox n j)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
    let w := (N : ℝ) ^ (nu * epsilon ^ 2)
    let betaLevel := (N : ℝ) ^ (nu * epsilon)
    let small := actualSmallRosserSupport N (Nat.ceil Z) w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N (Nat.ceil Z) w Z
    outerSigma n eta j N w (nu * epsilon) aP bP inner delta fine cell q =
      smoothWeight N aP bP inner delta fine cell q *
        ∑ t ∈ actualPrimeBoxTuples N aP bP, ∑ e ∈ small, ∑ d ∈ rough,
          if (∏ i, t i) * (e * d) = q then
            (-1 : ℝ) ^ d.primeFactors.card *
              (if Even d.primeFactors.card then
                actualSmallRosserPlus N (Nat.ceil Z) w betaLevel e
              else actualSmallRosserMinus N (Nat.ceil Z) w betaLevel e)
          else 0 := by
  dsimp only
  let p := boxPolicy (gridBox n j)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
  let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  have hwZ : w ≤ Z :=
    (common_parameters_on_selected_cell hN hnu heps heBudget j hj).1
  have hzcut (i : Fin 4) : Z ≤ (N : ℝ) ^ aP i :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) (hcut i)
  rw [actual_outerSigma_eq_rank_beta_smooth_fibres hN heta hnu heps heBudget
    j hj aP bP hsep hcut inner delta fine cell q]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hmod : (∏ i, t i) * (e * d) = q
  · simp only [if_pos hmod]
    have hG := smoothWeight_actual_physical_product aP bP inner delta fine cell
      hdis hwZ hzcut t ht he hd
    rw [hmod] at hG
    rw [← hG]
    ring
  · simp only [if_neg hmod, mul_zero]

end
end ImbalancedChen.P5Z.OriginalWActualSmoothWeight
