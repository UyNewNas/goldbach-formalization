import ImbalancedChen.ActualPrimeDisjointLabelProducts
import ImbalancedChen.ActualUpperPolicyFiniteBridge
import ImbalancedChen.OrdinaryRosserFirstExitPolicy

/-!
# Weighted marked whole-box coefficients with the common small beta

Frozen 1106, `coef:tensor-identity`. A fixed prime label assigns a weight
to each prime. On the disjoint labelled alphabet this includes the four
separate marked smooth weights. Prime factorization recovers that product
of weights without identifying distinct marked tuples.

The original residual factorial is paid in the exterior scalar. The
existing group slot factorial bounds give three one-bounded sequences.
The actual plus/minus small Rosser coefficient, selected by the parity of
the total original residual rank, is attached entirely to the third group.
The physical squarefree condition remains on the complete modulus.
-/

namespace ImbalancedChen.Part3.MarkedWholeBoxTensor

open Finset
open scoped BigOperators
open Classical

noncomputable section

/-- The product of the one-prime weights, with every prime occurrence. -/
def primeWeight (V : ℕ → ℝ) (q : ℕ) : ℝ :=
  (q.primeFactorsList.map V).prod

private theorem primeWeight_of_word (V : ℕ → ℝ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) : primeWeight V ps.prod = (ps.map V).prod :=
  (((Nat.primeFactorsList_unique rfl hp).map V).prod_eq).symm

private theorem primeWeight_mul (V : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight V (a * b) = primeWeight V a * primeWeight V b := by
  simpa only [primeWeight, List.map_append, List.prod_append] using
    ((Nat.perm_primeFactorsList_mul ha hb).map V).prod_eq

private theorem primeWeight_abs_le_one (V : ℕ → ℝ)
    (hV : ∀ p, p.Prime → |V p| ≤ 1) (q : ℕ) : |primeWeight V q| ≤ 1 := by
  have aux (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) : |(ps.map V).prod| ≤ 1 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul]
      exact (mul_le_mul (hV p (hp p (by simp)))
        (ih (fun a ha => hp a (List.mem_cons_of_mem p ha))) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  exact aux _ (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

/-- The product support of a whole, fixed Cartesian group. -/
def groupSupport {ι : Type*} (B : ι → Finset ℕ) (slots : List ι) : Finset ℕ :=
  (actualPrimeSlotBox B slots).image List.prod

/-- The normalized convolution of the prime slots with their marked weights. -/
def groupCoefficient {ι : Type*} (B : ι → Finset ℕ) (V : ℕ → ℝ) (slots : List ι)
    (q : ℕ) : ℝ :=
  actualNormalizedPrimeTupleCoefficient (actualPrimeSlotBox B slots) slots.length q *
    primeWeight V q

/-- Exactly the common small weight in the physical row. Parity is that of
the entire original residual word, even when the third group is empty. -/
def beta (N cap : ℕ) (w L : ℝ) (rank : ℕ) : ℕ → ℝ :=
  if 0 ≤ (-1 : ℝ) ^ rank then actualSmallRosserPlus N cap w L
  else actualSmallRosserMinus N cap w L

private theorem beta_abs_le_one (N cap : ℕ) (w L : ℝ) (rank e : ℕ) :
    |beta N cap w L rank e| ≤ 1 := by
  unfold beta
  split
  · exact actualSmallRosserPlus_abs_le_one N cap w L e
  · exact actualSmallRosserMinus_abs_le_one N cap w L e

/-- The previously defined physical coefficient on a retained residual
rank uses the same common small weight as the whole-box expansion. -/
private theorem actual_row_coefficient_at_residual_rank
    (retain : List ℕ → Bool) (N cap : ℕ) (w z L : ℝ)
    {e d : ℕ} (he : e ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ fixedRoughSupport retain N cap w z) :
    actualSmallRoughRho retain N cap w z L (e * d) =
      (-1 : ℝ) ^ d.primeFactorsList.length * beta N cap w L d.primeFactorsList.length e := by
  unfold actualSmallRoughRho
  rw [smallRoughRho_mul
    (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt N cap w h)
    (fun _ h => fixedRoughSupport_roughPrimeSupportedAt retain N cap w z h)
    _ _ _ he hd]
  have hval : fixedRoughCoefficient retain N cap w z d = (-1 : ℝ) ^ d.primeFactorsList.length := by
    have hmem := hd
    unfold fixedRoughSupport at hmem
    unfold fixedRoughCoefficient oddFirstExitRetainedCoefficient
    rw [if_pos hmem, ArithmeticFunction.moebius_apply_of_squarefree
       (fixedRoughSupport_squarefree retain N cap w z hd), ArithmeticFunction.cardFactors_apply]
    push_cast
    norm_num
  unfold smallRoughPairCoefficient signAttachedCoefficient beta
  rw [hval]
  split <;> rfl

private theorem groupSupport_rough {ι : Type*} (B : ι → Finset ℕ) (slots : List ι) {w : ℝ}
    (hB : ∀ i ∈ slots, ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ))
    {q : ℕ} (hq : q ∈ groupSupport B slots) : RoughPrimeSupportedAt w q := by
  obtain ⟨ps, hps, rfl⟩ := mem_image.mp hq
  have hprime := actualPrimeSlotBox_prime B slots (fun i hi p hp => (hB i hi p hp).1) ps hps
  refine ⟨Nat.ne_of_gt (List.prod_pos (fun p hp => (hprime p hp).pos)), ?_⟩
  intro p hp
  exact actualPrimeSlotBox_forall B slots (fun p => w ≤ (p : ℝ))
    (fun i hi q hq => (hB i hi q hq).2) ps hps p
    ((Nat.primeFactorsList_unique rfl hprime).mem_iff.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))

theorem abs_groupCoefficient_le_one {ι : Type*} (B : ι → Finset ℕ) (V : ℕ → ℝ)
    (slots : List ι) (hprime : ∀ i ∈ slots, ∀ p ∈ B i, p.Prime)
    (hV : ∀ p, p.Prime → |V p| ≤ 1) (q : ℕ) : |groupCoefficient B V slots q| ≤ 1 := by
  unfold groupCoefficient
  rw [abs_mul]
  exact (mul_le_mul (actualPrimeSlotBox_normalized_abs_le_one B slots hprime q)
    (primeWeight_abs_le_one V hV q) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The original small and third-group product supports are joined
by their actual product, with a unique small/rough factorization. -/
def attachedGroupSupport {ι : Type*} (B : ι → Finset ℕ) (slots : List ι)
    (N cap : ℕ) (w : ℝ) : Finset ℕ :=
  smallRoughModuli (actualSmallRosserSupport N cap w) (groupSupport B slots)

/-- Attaching a fixed choice of common small beta to the third group. -/
def attachedGroupCoefficient {ι : Type*} (B : ι → Finset ℕ) (V : ℕ → ℝ) (slots : List ι)
    (N cap : ℕ) (w L : ℝ) (rank : ℕ) (q : ℕ) : ℝ :=
  smallRoughRho (actualSmallRosserSupport N cap w) (groupSupport B slots)
    (groupCoefficient B V slots) (beta N cap w L rank) (beta N cap w L rank) q

theorem abs_attachedGroupCoefficient_le_one {ι : Type*} (B : ι → Finset ℕ) (V : ℕ → ℝ)
    (slots : List ι) (N cap : ℕ) (w L : ℝ) (rank : ℕ)
    (hB : ∀ i ∈ slots, ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ))
    (hV : ∀ p, p.Prime → |V p| ≤ 1) (q : ℕ) :
    |attachedGroupCoefficient B V slots N cap w L rank q| ≤ 1 := by
  by_cases hq : q ∈ attachedGroupSupport B slots N cap w
  · obtain ⟨⟨e, d⟩, hx, rfl⟩ := mem_image.mp hq
    obtain ⟨he, hd⟩ := mem_product.mp hx
    exact abs_smallRoughRho_mul_le_one
      (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt N cap w h)
      (fun _ h => groupSupport_rough B slots hB h)
      _ _ _
      (fun d _ => abs_groupCoefficient_le_one B V slots (fun i hi p hp => (hB i hi p hp).1) hV d)
      (fun e _ => beta_abs_le_one N cap w L rank e) (fun e _ => beta_abs_le_one N cap w L rank e)
      he hd
  · unfold attachedGroupCoefficient
    rw [smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hq, abs_zero]
    exact zero_le_one


theorem groupSupport_coprime_target {ι : Type*} (B : ι → Finset ℕ) (slots : List ι)
    (N : ℕ) (hB : ∀ i ∈ slots, ∀ p ∈ B i, Nat.Coprime p N)
    {q : ℕ} (hq : q ∈ groupSupport B slots) : Nat.Coprime q N := by
  obtain ⟨ps, hps, rfl⟩ := mem_image.mp hq
  exact Nat.coprime_list_prod_left_iff.mpr (actualPrimeSlotBox_forall B slots _ hB ps hps)

theorem attachedGroupSupport_coprime_target {ι : Type*} (B : ι → Finset ℕ) (slots : List ι)
    (N cap : ℕ) (w : ℝ) (hB : ∀ i ∈ slots, ∀ p ∈ B i, Nat.Coprime p N)
    {q : ℕ} (hq : q ∈ attachedGroupSupport B slots N cap w) : Nat.Coprime q N := by
  obtain ⟨⟨e, d⟩, hpair, rfl⟩ := mem_image.mp hq
  obtain ⟨he, hd⟩ := mem_product.mp hpair
  exact (actualSmallRosserSupport_coprime_target N cap w he).mul_left
    (groupSupport_coprime_target B slots N hB hd)

private theorem sum_attachedGroupCoefficient {ι : Type*} (B : ι → Finset ℕ) (V : ℕ → ℝ)
    (slots : List ι) (N cap : ℕ) (w L : ℝ) (rank : ℕ)
    (hB : ∀ i ∈ slots, ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ))
    (F : ℕ → ℝ) :
    (∑ q ∈ attachedGroupSupport B slots N cap w,
      attachedGroupCoefficient B V slots N cap w L rank q * F q) =
    ∑ d ∈ groupSupport B slots, ∑ e ∈ actualSmallRosserSupport N cap w,
      groupCoefficient B V slots d * beta N cap w L rank e * F (e * d) := by
  unfold attachedGroupSupport attachedGroupCoefficient
  rw [sum_smallRoughRho_mul
    (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt N cap w h)
    (fun _ h => groupSupport_rough B slots hB h)]
  unfold smallRoughPairs
  rw [sum_product, sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  simp only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self]


private theorem groupSupport_ne_zero {ι : Type*} (B : ι → Finset ℕ) (slots : List ι)
    (hB : ∀ i ∈ slots, ∀ p ∈ B i, p.Prime) {q : ℕ}
    (hq : q ∈ groupSupport B slots) : q ≠ 0 := by
  obtain ⟨ps, hps, rfl⟩ := mem_image.mp hq
  exact Nat.ne_of_gt (List.prod_pos (fun p hp => (actualPrimeSlotBox_prime B slots hB ps hps p hp).pos))

def squarefreeTest (H : ℕ → ℝ) (q : ℕ) : ℝ :=
  if Squarefree q then H q else 0

/-- The signed marked rectangle with the original residual divisor
`Mres` expands into three separate convolutions. The scalar retains the
original residual sign and only restores the group normalizations.
The same complete-modulus test includes all cross-group collisions. -/
private theorem wholeBox_signed_tensor {ι : Type*} (B : ι → Finset ℕ) (V : ℕ → ℝ)
    (whole s₁ s₂ s₃ : List ι) (hperm : whole.Perm (s₁ ++ s₂ ++ s₃))
    (N cap rank Mres : ℕ) (w L : ℝ) (H : ℕ → ℝ)
    (hB : ∀ i ∈ whole, ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ)) :
    let c := ((-1 : ℝ) ^ rank) / Mres
    (∑ ps ∈ actualPrimeSlotBox B whole, c *
      (ps.map V).prod * ∑ e ∈ actualSmallRosserSupport N cap w,
        beta N cap w L rank e * squarefreeTest H (e * ps.prod)) =
      ∑ a ∈ groupSupport B s₁, ∑ b ∈ groupSupport B s₂,
        ∑ d ∈ attachedGroupSupport B s₃ N cap w,
          (c * (s₁.length.factorial : ℝ) * (s₂.length.factorial : ℝ) * (s₃.length.factorial : ℝ)) *
            groupCoefficient B V s₁ a * groupCoefficient B V s₂ b *
            attachedGroupCoefficient B V s₃ N cap w L rank d * squarefreeTest H (a * b * d) := by
  intro c
  let F (n : ℕ) := primeWeight V n * ∑ e ∈ actualSmallRosserSupport N cap w,
    beta N cap w L rank e * squarefreeTest H (e * n)
  let M := c * (s₁.length.factorial : ℝ) * (s₂.length.factorial : ℝ) * (s₃.length.factorial : ℝ)
  let T (s : List ι) := actualPrimeSlotBox B s
  let A (s : List ι) := actualNormalizedPrimeTupleCoefficient (T s) s.length
  have hB' (s : List ι) (hs : ∀ i ∈ s, i ∈ whole) :
      ∀ i ∈ s, ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ) :=
    fun i hi p hp => hB i (hs i hi) p hp
  have h₁ := hB' s₁ (fun i hi => hperm.symm.mem_iff.mp (by simp [hi]))
  have h₂ := hB' s₂ (fun i hi => hperm.symm.mem_iff.mp (by simp [hi]))
  have h₃ := hB' s₃ (fun i hi => hperm.symm.mem_iff.mp (by simp [hi]))
  calc
    _ = ∑ ps ∈ T whole, c * F ps.prod := by
      apply sum_congr rfl
      intro ps hps
      dsimp only [F]
      rw [primeWeight_of_word V ps
        (actualPrimeSlotBox_prime B whole (fun i hi p hp => (hB i hi p hp).1) ps hps)]
      rw [mul_assoc]
    _ = ∑ ps ∈ T s₁, ∑ qs ∈ T s₂, ∑ rs ∈ T s₃, c * F (ps.prod * qs.prod * rs.prod) := by
      dsimp only [T]
      rw [actualPrimeSlotBox_product_sum_perm B hperm (fun n => c * F n), List.append_assoc,
        actualPrimeSlotBox_product_sum_append B s₁ (s₂ ++ s₃) (fun n => c * F n)]
      apply sum_congr rfl
      intro ps _
      simpa only [Nat.mul_assoc] using actualPrimeSlotBox_product_sum_append B s₂ s₃
        (fun n => c * F (ps.prod * n))
    _ = ∑ a ∈ groupSupport B s₁, ∑ b ∈ groupSupport B s₂, ∑ d ∈ groupSupport B s₃,
        M * A s₁ a * A s₂ b * A s₃ d * F (a * b * d) :=
      actualPrimeTuple_threeGroup_sum_normalized (T s₁) (T s₂) (T s₃)
        s₁.length s₂.length s₃.length c F
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      let K := M * groupCoefficient B V s₁ a * groupCoefficient B V s₂ b
      have ha0 := groupSupport_ne_zero B s₁ (fun i hi p hp => (h₁ i hi p hp).1) ha
      have hb0 := groupSupport_ne_zero B s₂ (fun i hi p hp => (h₂ i hi p hp).1) hb
      calc
        _ = ∑ d ∈ groupSupport B s₃, ∑ e ∈ actualSmallRosserSupport N cap w,
            groupCoefficient B V s₃ d * beta N cap w L rank e *
              (K * squarefreeTest H (a * b * (e * d))) := by
          apply sum_congr rfl
          intro d hd
          have hd0 := groupSupport_ne_zero B s₃ (fun i hi p hp => (h₃ i hi p hp).1) hd
          dsimp only [F]
          rw [primeWeight_mul V (mul_ne_zero ha0 hb0) hd0, primeWeight_mul V ha0 hb0]
          simp only [mul_assoc, mul_sum]
          apply sum_congr rfl
          intro e _
          rw [show e * (a * (b * d)) = a * (b * (e * d)) by ac_rfl]
          dsimp only [A, T, K, groupCoefficient]
          ring
        _ = ∑ d ∈ attachedGroupSupport B s₃ N cap w,
            attachedGroupCoefficient B V s₃ N cap w L rank d *
              (K * squarefreeTest H (a * b * d)) :=
          (sum_attachedGroupCoefficient B V s₃ N cap w L rank h₃
            (fun d => K * squarefreeTest H (a * b * d))).symm
        _ = _ := by
          apply sum_congr rfl
          intro d _
          dsimp only [K, M]
          ring


/-- Exact physical marked rectangle. The four marked slots stay ordered
and carry independent weights. The residual word is divided only by
the original repeated-label factorial. With the original entire-box
retention gate, the left side uses the literal actual presieved row. -/
private theorem four_marked_ordered_row_tensor {ι : Type*}
    (B : ι → Finset ℕ) (V : ℕ → ℝ) (marked : Fin 4 → ι)
    (residualBlocks : List (ι × ℕ)) (s₁ s₂ s₃ : List ι)
    (retain : List ℕ → Bool) (N cap : ℕ) (w z L : ℝ) (H : ℕ → ℝ)
    (hperm : (List.ofFn marked ++ actualPrimeLabelBlocksWord residualBlocks).Perm
      (s₁ ++ s₂ ++ s₃))
    (hB : ∀ i ∈ List.ofFn marked ++ actualPrimeLabelBlocksWord residualBlocks,
      ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ))
    (hretained : ∀ rs ∈ actualPrimeSlotBox B (actualPrimeLabelBlocksWord residualBlocks),
      Squarefree rs.prod → rs.prod ∈ fixedRoughSupport retain N cap w z) :
    let marks := List.ofFn marked
    let rough := actualPrimeLabelBlocksWord residualBlocks
    let Mres := actualPrimeLabelBlocksFactorial residualBlocks
    let c := (-1 : ℝ) ^ rough.length / Mres
    (∑ ps ∈ actualPrimeSlotBox B marks, ∑ rs ∈ actualPrimeSlotBox B rough,
      ((ps ++ rs).map V).prod / (Mres : ℝ) *
        ∑ e ∈ actualSmallRosserSupport N cap w,
          actualSmallRoughRho retain N cap w z L (e * rs.prod) *
            squarefreeTest H (e * (ps.prod * rs.prod))) =
      ∑ a ∈ groupSupport B s₁, ∑ b ∈ groupSupport B s₂,
        ∑ d ∈ attachedGroupSupport B s₃ N cap w,
          (c * (s₁.length.factorial : ℝ) * (s₂.length.factorial : ℝ) * (s₃.length.factorial : ℝ)) *
            groupCoefficient B V s₁ a * groupCoefficient B V s₂ b *
            attachedGroupCoefficient B V s₃ N cap w L rough.length d * squarefreeTest H (a * b * d) := by
  intro marks rough Mres c
  let F (n : ℕ) := c * primeWeight V n *
    ∑ e ∈ actualSmallRosserSupport N cap w, beta N cap w L rough.length e * squarefreeTest H (e * n)
  have hprime (ps : List ℕ) (hps : ps ∈ actualPrimeSlotBox B (marks ++ rough)) :
      ∀ p ∈ ps, p.Prime :=
    actualPrimeSlotBox_prime B _ (fun i hi p hp => (hB i hi p hp).1) ps hps
  calc
    _ = ∑ ps ∈ actualPrimeSlotBox B marks, ∑ rs ∈ actualPrimeSlotBox B rough,
        F (ps.prod * rs.prod) := by
      apply sum_congr rfl
      intro ps hps
      apply sum_congr rfl
      intro rs hrs
      have hboth : ps ++ rs ∈ actualPrimeSlotBox B (marks ++ rough) :=
        (actualPrimeSlotBox_mem_append B marks rough _).mpr ⟨ps, hps, rs, hrs, rfl⟩
      have hweight : primeWeight V (ps.prod * rs.prod) = ((ps ++ rs).map V).prod := by
        rw [← List.prod_append]
        exact primeWeight_of_word V _ (hprime _ hboth)
      dsimp only [F]
      rw [hweight, mul_sum, mul_sum]
      apply sum_congr rfl
      intro e he
      by_cases hsf : Squarefree (e * (ps.prod * rs.prod))
      · have hrsf : Squarefree rs.prod :=
          hsf.squarefree_of_dvd ((dvd_mul_left rs.prod ps.prod).trans (dvd_mul_left _ _))
        have hret := hretained rs hrs hrsf
        have hrank : rs.prod.primeFactorsList.length = rough.length :=
          (Nat.primeFactorsList_unique rfl
            (actualPrimeSlotBox_prime B rough
              (fun i hi p hp => (hB i (List.mem_append_right _ hi) p hp).1) rs hrs)).length_eq.symm.trans
            (actualPrimeSlotBox_length B rough rs hrs)
        rw [actual_row_coefficient_at_residual_rank retain N cap w z L he hret, hrank]
        dsimp only [c]
        ring
      · simp [squarefreeTest, hsf]
    _ = ∑ ps ∈ actualPrimeSlotBox B (marks ++ rough), F ps.prod :=
      (actualPrimeSlotBox_product_sum_append B marks rough F).symm
    _ = _ := by
      have ht := wholeBox_signed_tensor B V (marks ++ rough) s₁ s₂ s₃ hperm
        N cap rough.length Mres w L H hB
      dsimp only at ht
      convert ht using 2
      rename_i ps hps
      dsimp only [F, c]
      rw [primeWeight_of_word V _ (hprime _ hps)]



private theorem ordinary_retained_of_box_gate
    (N cap : ℕ) (w z D : ℝ) (hD : 1 < D) (rs : List ℕ)
    (halphabet : ∀ p ∈ rs, p ∈ roughPrimeUniverse N cap w z)
    (hsf : Squarefree rs.prod)
    (hgate : ordinaryRosserPrefixAdmissible false D rs.reverse) :
    rs.prod ∈ fixedRoughSupport (ordinaryParityRosserPolicy false D false) N cap w z := by
  let carrier := roughPrimeUniverse N cap w z
  have hprime : ∀ p ∈ carrier, p.Prime := fun _ hp => mem_roughPrimeUniverse_prime hp
  have hnd := actualPrimeVector_nodup_of_squarefree rs
    (fun p hp => hprime p (halphabet p hp)) hsf
  have hCarrierND : carrier.Nodup := roughPrimeUniverse_nodup N cap w z
  have hprod (xs : List ℕ) (hn : xs.Nodup) : (∏ p ∈ xs.toFinset, p) = xs.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) hn
  have hdiv : rs.prod ∣ carrier.prod := by
    have hsub : rs.toFinset ⊆ carrier.toFinset :=
      fun p hp => List.mem_toFinset.mpr (halphabet p (List.mem_toFinset.mp hp))
    rw [← hprod rs hnd, ← hprod carrier hCarrierND]
    exact Finset.prod_dvd_prod_of_subset rs.toFinset carrier.toFinset id hsub
  have hCarrierNe : carrier.prod ≠ 0 := by
    apply List.prod_ne_zero
    exact fun hp => (hprime 0 hp).ne_zero rfl
  have hpf : rs.prod.primeFactors = rs.toFinset := by
    rw [← hprod rs hnd]
    exact Nat.primeFactors_prod (fun p hp => hprime p (halphabet p (List.mem_toFinset.mp hp)))
  rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    _ (ordinaryParityRosserPolicy_upper_even D) N cap w z]
  change rs.prod ∈ firstExitRetainedModuli (ordinaryParityRosserPolicy false D) carrier
  rw [ordinaryParityRosserRetainedModuli_eq false D hD carrier
    (roughPrimeUniverse_pairwise_gt N cap w z) hprime (by simp)]
  apply (mem_ordinaryRosserRetainedModuli_iff false D hD carrier
    (roughPrimeUniverse_pairwise_gt N cap w z) hprime _).mpr
  refine ⟨Nat.mem_divisors.mpr ⟨hdiv, hCarrierNe⟩, ?_⟩
  simpa only [ordinaryRosserPrefixAdmissible, List.prod_reverse, List.toFinset_reverse,
    Bool.false_eq_true, if_false, hpf] using hgate

/-- The physical marked signed sum on each fixed admissible rectangle.
Each original residual modulus is counted once on the left. Only its
ordered residual slots are divided by their original label factorials
when passing to the three independent convolutions. -/
theorem four_marked_physical_row_tensor {ι : Type*}
    (B : ι → Finset ℕ) (V : ℕ → ℝ) (marked : Fin 4 → ι)
    (residualBlocks : List (ι × ℕ)) (s₁ s₂ s₃ : List ι)
    (N cap : ℕ) (w z D L : ℝ) (H : ℕ → ℝ) (hD : 1 < D)
    (hperm : (List.ofFn marked ++ actualPrimeLabelBlocksWord residualBlocks).Perm
      (s₁ ++ s₂ ++ s₃))
    (hB : ∀ i ∈ List.ofFn marked ++ actualPrimeLabelBlocksWord residualBlocks,
      ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ))
    (hpositive : ∀ b ∈ residualBlocks, 0 < b.2)
    (hdisjoint : residualBlocks.Pairwise (fun b c => Disjoint (B b.1) (B c.1)))
    (halphabet : ∀ i ∈ actualPrimeLabelBlocksWord residualBlocks,
      ∀ p ∈ B i, p ∈ roughPrimeUniverse N cap w z)
    (hgate : ∀ rs ∈ actualPrimeSlotBox B (actualPrimeLabelBlocksWord residualBlocks),
      Squarefree rs.prod → ordinaryRosserPrefixAdmissible false D rs.reverse) :
    let marks := List.ofFn marked
    let rough := actualPrimeLabelBlocksWord residualBlocks
    let Mres := actualPrimeLabelBlocksFactorial residualBlocks
    let c := (-1 : ℝ) ^ rough.length / Mres
    (∑ ps ∈ actualPrimeSlotBox B marks, ∑ d ∈ groupSupport B rough,
      primeWeight V (ps.prod * d) *
        ∑ e ∈ actualSmallRosserSupport N cap w,
          actualSmallRoughRho (ordinaryParityRosserPolicy false D false) N cap w z L (e * d) *
            squarefreeTest H (e * (ps.prod * d))) =
      ∑ a ∈ groupSupport B s₁, ∑ b ∈ groupSupport B s₂,
        ∑ d ∈ attachedGroupSupport B s₃ N cap w,
          (c * (s₁.length.factorial : ℝ) * (s₂.length.factorial : ℝ) * (s₃.length.factorial : ℝ)) *
            groupCoefficient B V s₁ a * groupCoefficient B V s₂ b *
            attachedGroupCoefficient B V s₃ N cap w L rough.length d * squarefreeTest H (a * b * d) := by
  intro marks rough Mres c
  let retain := ordinaryParityRosserPolicy false D false
  have hretained (rs : List ℕ) (hrs : rs ∈ actualPrimeSlotBox B rough)
      (hsf : Squarefree rs.prod) : rs.prod ∈ fixedRoughSupport retain N cap w z :=
    ordinary_retained_of_box_gate N cap w z D hD rs
      (actualPrimeSlotBox_forall B rough (fun p => p ∈ roughPrimeUniverse N cap w z)
        halphabet rs hrs) hsf (hgate rs hrs hsf)
  have hrough : ∀ i ∈ rough, ∀ p ∈ B i, p.Prime :=
    fun i hi p hp => (hB i (List.mem_append_right _ hi) p hp).1
  have hmarks : ∀ i ∈ marks, ∀ p ∈ B i, p.Prime :=
    fun i hi p hp => (hB i (List.mem_append_left _ hi) p hp).1
  have hblocks : ∀ b ∈ residualBlocks, ∀ p ∈ B b.1, p.Prime := by
    intro b hb p hp
    apply hrough b.1 ?_ p hp
    apply List.mem_flatMap.mpr
    exact ⟨b, hb, List.mem_replicate.mpr ⟨Nat.ne_of_gt (hpositive b hb), rfl⟩⟩
  let F (a d : ℕ) := primeWeight V (a * d) *
    ∑ e ∈ actualSmallRosserSupport N cap w,
      actualSmallRoughRho retain N cap w z L (e * d) * squarefreeTest H (e * (a * d))
  have hμ (a d : ℕ) : (ArithmeticFunction.moebius d : ℝ) *
      ((ArithmeticFunction.moebius d : ℝ) * F a d) = F a d := by
    by_cases hsf : Squarefree d
    · rw [← mul_assoc, ← pow_two]
      have hsq : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      rw [hsq, one_mul]
    · have h0 : F a d = 0 := by
        dsimp only [F]
        apply mul_eq_zero.mpr
        right
        apply sum_eq_zero
        intro e _
        have hbad : ¬Squarefree (e * (a * d)) :=
          fun h => hsf (h.squarefree_of_dvd ((dvd_mul_left d a).trans (dvd_mul_left _ _)))
        simp [squarefreeTest, hbad]
      rw [h0, mul_zero, mul_zero]
  calc
    _ = ∑ ps ∈ actualPrimeSlotBox B marks,
        (∑ rs ∈ actualPrimeSlotBox B rough, F ps.prod rs.prod) / (Mres : ℝ) := by
      apply sum_congr rfl
      intro ps _
      unfold groupSupport
      have h := actualPrimeLabelBlocks_moebius_sum_disjoint B residualBlocks 1
        (fun d => (ArithmeticFunction.moebius d : ℝ) * F ps.prod d) hblocks hdisjoint
      simp only [one_mul, hμ] at h
      exact h.symm
    _ = _ := by
      rw [← four_marked_ordered_row_tensor B V marked residualBlocks s₁ s₂ s₃
        retain N cap w z L H hperm hB hretained]
      apply sum_congr rfl
      intro ps hps
      rw [sum_div]
      apply sum_congr rfl
      intro rs hrs
      dsimp only [F]
      have hp : ∀ p ∈ ps ++ rs, p.Prime := by
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact actualPrimeSlotBox_prime B marks hmarks ps hps p h
        · exact actualPrimeSlotBox_prime B rough hrough rs hrs p h
      rw [← List.prod_append, primeWeight_of_word V _ hp]
      ring

end
end ImbalancedChen.Part3.MarkedWholeBoxTensor
