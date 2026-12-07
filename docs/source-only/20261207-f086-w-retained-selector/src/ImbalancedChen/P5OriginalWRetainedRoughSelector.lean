import ImbalancedChen.P5OriginalWWholeAtomSmoothConvolution
import ImbalancedChen.P5OriginalPresievedRoughPrimeSlots

/-!
F086: the original retained-rough test as a function of the complete
physical modulus. The existing canonicalSlots supplies the extractor.
Recovery is proved on the full squarefree W Cartesian box, before the
original retention test is imposed. The global squarefree test remains
in the W consumer; no whole-family coverage or analytic estimate is
asserted here.
-/

namespace ImbalancedChen.P5Z.OriginalWRetainedRoughSelector
noncomputable section
open Classical
open scoped BigOperators
open OriginalPresievedRoughPrimeSlots OriginalOrdinaryCommonBetaModel
open OriginalWActualSmoothWeight OriginalWWholeAtomSmoothConvolution
open OriginalWWholeAtomCoefficientRegroup OriginalWWholeAtomGroups
open OriginalWWholeAtomNormalized OriginalWWholeAtomBetaConvolution
open PresievedFineLabelPrimeBoxes SelectedRealEndpointSupport
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenPolicyBank.BoxCertificates
open Part3.ActualWThreeCapacityRun ActualNormalizedPrimeLabelCoefficient

/-- Keep the original rough support, tested on its canonical part of the
complete modulus. This test alone is not a physical-support predicate:
the consumer retains its complete-modulus squarefree test separately. -/
def retainedRoughTest (N cap : ℕ) (w Z L : ℝ) (H : ℕ → ℝ) (q : ℕ) : ℝ :=
  if (canonicalSlots N cap w Z q).prod ∈
      fixedRoughSupport (ordinaryRetainOdd L) N cap w Z then H q else 0

private theorem prime_list_rough {Z : ℝ} (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ Z ≤ (p : ℝ)) :
    RoughPrimeSupportedAt Z ps.prod := by
  have hprime := fun p hp' => (hp p hp').1
  have hperm := Nat.primeFactorsList_unique (rfl : ps.prod = ps.prod) hprime
  refine ⟨?_, ?_⟩
  · exact Nat.ne_of_gt (List.prod_pos (fun p hp' => (hp p hp').1.pos))
  · intro p hpf
    exact (hp p (hperm.mem_iff.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hpf))).2

/-- The band component is recovered without assuming that d is retained.
This is used in both branches of the literal retention test. -/
private theorem canonicalSlots_prod_of_band {N cap a e d : ℕ} {w Z : ℝ}
    (ha : RoughPrimeSupportedAt Z a) (he : SmallPrimeSupportedAt w e)
    (hd : Squarefree d)
    (hdU : ∀ p ∈ d.primeFactors, p ∈ roughPrimeUniverse N cap w Z) :
    (canonicalSlots N cap w Z (e * (a * d))).prod = d := by
  have hset : (canonicalSlots N cap w Z (e * (a * d))).toFinset =
      d.primeFactors := by
    ext p
    simp only [canonicalSlots, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hpU, hp⟩
      rw [Nat.primeFactors_mul he.1 (mul_ne_zero ha.1 hd.ne_zero),
        Nat.primeFactors_mul ha.1 hd.ne_zero] at hp
      rcases Finset.mem_union.mp hp with hpe | hpad
      · exact False.elim ((not_lt_of_ge (mem_roughPrimeUniverse_lower hpU)) (he.2 p hpe))
      · rcases Finset.mem_union.mp hpad with hpa | hpd
        · exact False.elim ((not_lt_of_ge (ha.2 p hpa)) (mem_roughPrimeUniverse_upper hpU))
        · exact hpd
    · intro hp
      refine ⟨hdU p hp, ?_⟩
      rw [Nat.primeFactors_mul he.1 (mul_ne_zero ha.1 hd.ne_zero),
        Nat.primeFactors_mul ha.1 hd.ne_zero]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have hprod : (∏ p ∈ (canonicalSlots N cap w Z (e * (a * d))).toFinset, p) =
      (canonicalSlots N cap w Z (e * (a * d))).prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p)
      (canonicalSlots_nodup N cap w Z (e * (a * d)))
  rw [← hprod, hset]
  exact Nat.prod_primeFactors_of_squarefree hd

/-- On the same original t/e/d support as the accepted physical fibre
identity, the complete-modulus test keeps precisely the original term.
No nonzero beta, positive rough rank, or new geometric separation is
assumed. The cutoff is the original row cutoff below every prefix. -/
theorem retainedRoughTest_actual_physical_product {N cap e d : ℕ} {w Z L : ℝ}
    (aP bP : Fin 4 → ℝ) (H : ℕ → ℝ)
    (hcut : ∀ i, Z ≤ (N : ℝ) ^ aP i)
    (t : Fin 4 → ℕ) (ht : t ∈ actualPrimeBoxTuples N aP bP)
    (he : e ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    retainedRoughTest N cap w Z L H ((∏ i, t i) * (e * d)) =
      H ((∏ i, t i) * (e * d)) := by
  have htR : RoughPrimeSupportedAt Z (∏ i, t i) := by
    simpa only [List.prod_ofFn] using prime_list_rough (Z := Z) (List.ofFn t) (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hi := mem_actualPrimeBoxTuples_iff.mp ht i
      exact ⟨hi.1, (hcut i).trans hi.2.2.1⟩)
  have hrecover := canonicalSlots_prod_of_band htR
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w he)
    (fixedRoughSupport_squarefree (ordinaryRetainOdd L) N cap w Z hd)
    (fun p hp => fixedRoughSupport_primeFactors_mem (ordinaryRetainOdd L) N cap w Z hd hp)
  have hmul : (∏ i, t i) * (e * d) = e * ((∏ i, t i) * d) := by ac_rfl
  unfold retainedRoughTest
  rw [hmul, hrecover, if_pos hd]

open U1011OriginalSixteenCommonSmallParameters (selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters
open OriginalPresievedOuterAtomCoefficient OriginalPresievedOuterSmoothRow

/-- On every modulus, the complete-modulus retained-rough test preserves
the same actual frozen outer coefficient. The accepted physical fibre
identity supplies the original prefix/small/retained-rough support, so
no nonzero coefficient or beta premise is needed. This is a consumer of
that actual row, not a decomposition of its whole family into W atoms. -/
theorem actual_outerSigma_mul_retainedRoughTest {n N : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} (hN : 1 < N) (heta : 0 < eta)
    (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : Grid n) (hj : j ∈ selectedCells n)
    (a b : Fin 4 → ℝ)
    (hsep : ∀ i : Fin 3, b i.succ ≤ a i.castSucc)
    (hcut : ∀ i, (cutoffExponent (boxPolicy (gridBox n j))
      (gridBox n j) eta : ℝ) ≤ a i)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    (H : ℕ → ℝ) (q : ℕ) :
    let p := boxPolicy (gridBox n j)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
    let w := (N : ℝ) ^ (nu * epsilon ^ 2)
    outerSigma n eta j N w (nu * epsilon) a b inner delta fine cell q *
        retainedRoughTest N (Nat.ceil Z) w Z L H q =
      outerSigma n eta j N w (nu * epsilon) a b inner delta fine cell q * H q := by
  dsimp only
  let p := boxPolicy (gridBox n j)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
  let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  have hzcut (i : Fin 4) : Z ≤ (N : ℝ) ^ a i :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) (hcut i)
  have hrow := actual_outerSigma_eq_rank_beta_smooth_fibres
    hN heta hnu heps heBudget j hj a b hsep hcut inner delta fine cell q
  simp only [hrow]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hmod : (∏ i, t i) * (e * d) = q
  · simp only [if_pos hmod]
    have hkeep := retainedRoughTest_actual_physical_product a b H hzcut t ht he hd
    rw [hmod] at hkeep
    rw [hkeep]
  · simp only [if_neg hmod, zero_mul]

/-- Recovery on every squarefree member of the original W Cartesian
box, including rough products rejected by the original retention gates.
The cutoff Z below all four prefix intervals is the original physical
row condition, stronger than the small-factor cutoff w used by regroup. -/
theorem canonicalSlots_whole_atom_product {r : ℕ}
    (N cap : ℕ) (w Z : ℝ) (aP bP : Fin 4 → ℝ)
    (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (hcut : ∀ i, Z ≤ (N : ℝ) ^ aP i)
    {e : ℕ} (he : e ∈ actualSmallRosserSupport N cap w)
    {ps : List ℕ}
    (hps : ps ∈ actualPrimeSlotBox
      (atomSlotSets N cap w Z aP bP aR bR labels) (wholeLabels r))
    (hsf : Squarefree (e * ps.prod)) :
    (canonicalSlots N cap w Z (e * ps.prod)).prod = (ps.drop 4).prod := by
  let P := atomSlotSets N cap w Z aP bP aR bR labels
  let prefixWord : List (Fin 4 ⊕ Fin r) := [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
  let tail : List (Fin 4 ⊕ Fin r) := (List.finRange r).map Sum.inr
  change ps ∈ actualPrimeSlotBox P (prefixWord ++ tail) at hps
  obtain ⟨ts, hts, rs, hrs, rfl⟩ := (actualPrimeSlotBox_mem_append P prefixWord tail ps).mp hps
  have hlen : ts.length = 4 := by
    simpa [prefixWord] using actualPrimeSlotBox_length P prefixWord ts hts
  have htdata : ∀ p ∈ ts, Nat.Prime p ∧ Z ≤ (p : ℝ) :=
    actualPrimeSlotBox_forall P prefixWord (fun p => Nat.Prime p ∧ Z ≤ (p : ℝ)) (by
      intro i hi p hp
      cases i with
      | inl j =>
        change p ∈ roughPrimeFinset N (Nat.ceil ((N : ℝ) ^ bP j))
          ((N : ℝ) ^ aP j) ((N : ℝ) ^ bP j) at hp
        have h := mem_roughPrimeFinset.mp hp
        exact ⟨h.2.1, (hcut j).trans h.2.2.2.1⟩
      | inr j => simp [prefixWord] at hi) ts hts
  have hrdata : ∀ p ∈ rs, p ∈ roughPrimeUniverse N cap w Z :=
    actualPrimeSlotBox_forall P tail (fun p => p ∈ roughPrimeUniverse N cap w Z) (by
      intro i hi p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      change p ∈ finePrimeSet N cap w Z (aR (labels j)) (bR (labels j)) at hp
      simpa only [← roughPrimeUniverse_toFinset N cap w Z, List.mem_toFinset]
        using (Finset.mem_filter.mp hp).1) rs hrs
  have hd : Squarefree rs.prod := hsf.squarefree_of_dvd (by
    rw [List.prod_append]
    exact ⟨e * ts.prod, by ac_rfl⟩)
  have hperm := Nat.primeFactorsList_unique (rfl : rs.prod = rs.prod)
    (fun p hp => mem_roughPrimeUniverse_prime (hrdata p hp))
  have hdU (p : ℕ) (hp : p ∈ rs.prod.primeFactors) : p ∈ roughPrimeUniverse N cap w Z :=
    hrdata p (hperm.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
  have hrecover := canonicalSlots_prod_of_band (prime_list_rough ts htdata)
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w he) hd hdU
  simpa [List.prod_append, List.drop_append, ← hlen] using hrecover

/-- The retained part of the SAME fixed W Cartesian atom has the old
smooth three-group coefficients, with the original rough support tested
on the complete modulus. The groups, rank sign, within-label factorials,
common beta and global squarefree restriction are unchanged. This is a
fixed-atom identity, not the still-missing whole-family decomposition. -/
theorem W_whole_atom_retained_smooth_beta_regroup {r : ℕ}
    (N cap : ℕ) (B : Box) (eta : ℚ) (w Z betaLevel A L : ℝ)
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    (H : ℕ → ℝ)
    (htrace : Trace (initial N bP (fun i => bR (labels i)) A) (input r)
      (groups N B eta bP (fun i => bR (labels i)) A))
    (hdis : ∀ i j : ℕ, i ≠ j →
      Disjoint (labelSet N cap w Z aP bP aR bR i)
        (labelSet N cap w Z aP bP aR bR j))
    (hwZ : w ≤ Z) (hcut : ∀ i, Z ≤ (N : ℝ) ^ aP i) :
    let P := atomSlotSets N cap w Z aP bP aR bR labels
    let Q := labelSet N cap w Z aP bP aR bR
    let out := groups N B eta bP (fun i => bR (labels i)) A
    let R1 := (actualPrimeSlotBox P out.left).image List.prod
    let R2 := (actualPrimeSlotBox P out.middle).image List.prod
    let R3 := (actualPrimeSlotBox P out.right).image List.prod
    let g1 := groupBlocks (out.left.map (occurrenceLabel labels))
    let g2 := groupBlocks (out.middle.map (occurrenceLabel labels))
    let g3 := groupBlocks (out.right.map (occurrenceLabel labels))
    let G := smoothWeight N aP bP inner delta fine cell
    let gamma1 := fun q => G q * gamma Q g1 q
    let gamma2 := fun q => G q * gamma Q g2 q
    let gamma3 := fun q => G q * gamma Q g3 q
    let c := (-1 : ℝ) ^ r / ((∏ i ∈ (List.ofFn labels).toFinset,
      ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
    let small := actualSmallRosserSupport N cap w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
    let beta := fun e => if Even r then actualSmallRosserPlus N cap w betaLevel e
      else actualSmallRosserMinus N cap w betaLevel e
    let rho3 := smallRoughRho small R3 gamma3 beta beta
    let F := fun m : ℕ => if Squarefree m then H m else 0
    let Fret := fun m : ℕ => if Squarefree m then retainedRoughTest N cap w Z L H m else 0
    (∀ q, |gamma1 q| ≤ 1 ∧ |gamma2 q| ≤ 1 ∧ |rho3 q| ≤ 1) ∧
    (∑ e ∈ small, ∑ ps ∈ (actualPrimeSlotBox P (wholeLabels r)).filter
        (fun ps => (ps.drop 4).prod ∈ rough),
      c * beta e * G ps.prod * F (e * ps.prod)) =
      ∑ a ∈ R1, ∑ b ∈ R2, ∑ m ∈ smallRoughModuli small R3,
        (c * (actualPrimeLabelBlocksFactorial g1 : ℝ) *
          (actualPrimeLabelBlocksFactorial g2 : ℝ) *
          (actualPrimeLabelBlocksFactorial g3 : ℝ)) *
          gamma1 a * gamma2 b * rho3 m * Fret (a * b * m) := by
  dsimp only
  have hbase := W_whole_atom_smooth_beta_regroup N cap B eta w Z betaLevel A
    aP bP aR bR labels inner delta fine cell (retainedRoughTest N cap w Z L H)
    htrace hdis (fun i => hwZ.trans (hcut i))
  refine ⟨hbase.1, ?_⟩
  rw [← hbase.2]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ps hps
  by_cases hsf : Squarefree (e * ps.prod)
  · have hrecover := canonicalSlots_whole_atom_product N cap w Z aP bP aR bR labels
      hcut he hps hsf
    by_cases hr : (ps.drop 4).prod ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
    · simp [retainedRoughTest, hsf, hrecover, hr]
    · simp [retainedRoughTest, hsf, hrecover, hr]
  · simp [hsf]

end
end ImbalancedChen.P5Z.OriginalWRetainedRoughSelector
