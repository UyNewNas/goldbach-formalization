import ImbalancedChen.P3BAll16WholeCellGeometry
import ImbalancedChen.P5OriginalJointCommonBetaModel
import ImbalancedChen.Part3DistributionTargets

/-!
F043, `coef:tensor-identity`: for a certified original C whole cell the
same signed prime-product discrepancy is a three-factor tensor. Its modulus
image is a subset of the original joint carrier, with each complete
physical modulus occurring once.
-/

namespace ImbalancedChen.P5Z.All16MarkedCommonFineSource
noncomputable section

open Classical Finset Set
open scoped BigOperators
open ImbalancedChen.Part3 ImbalancedChen.Part3.MarkedWholeBoxTensor
open OriginalOrdinaryPresievedSigma OriginalOrdinaryCommonBetaModel
open OriginalJointPresievedCompiler OriginalJointCommonBetaModel
open OriginalCommonBetaActualParameters
open U1011OriginalSixteenArithmeticProducts
open PresievedRoughGateMeshReserve All16FineMeshGateScalar
open ActualInnerMeshSeparatedGamma All16InnerCartesianDictionary
open ActualInnerPerLabelGamma (multiplicity gamma three_group_sum_per_label)
open SameWholeAssignmentPerLabel (support attachedSupport attachedGamma attached_fullq_sum)
open private ordinary_retained_of_box_gate actual_row_coefficient_at_residual_rank
  from ImbalancedChen.P3BMarkedWholeBoxTensor

private abbrev Tuple (r : ℕ) := ℕ × ((Fin 4 → ℕ) × (Fin r → ℕ))

private def tuplesInCell {n m r : ℕ} (N : ℕ) (η : ℚ) (ω : ℝ)
    (c : CoarseGrid n) (a : Grid 4 m) (j : Grid r m) : Finset (Tuple r) :=
  actualSmallRosserSupport N (cellCap n N η c) ((N : ℝ) ^ ω) ×ˢ
    (commonVectors N m 4 a ×ˢ commonVectors N m r j)

private def cellMark {r : ℕ} (x : Tuple r) : Mark :=
  ⟨pack x.2.1, x.1 * (List.ofFn x.2.2).prod⟩

def wholeCellModuli {n m r : ℕ} (N : ℕ) (η : ℚ) (ω : ℝ)
    (c : CoarseGrid n) (a : Grid 4 m) (j : Grid r m) : Finset ℕ :=
  (tuplesInCell N η ω c a j).image (modulus ∘ cellMark)

private theorem physical_residual_word {n N m r : ℕ} (hN : 1 < N)
    {η : ℚ} {ω : ℝ} {M : Set (ℝ × ℝ)}
    {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell η ω M c a j) {u : Fin r → ℕ} (hu : u ∈ commonVectors N m r j) :
    let ps := List.ofFn u
    ps.Pairwise (· > ·) ∧
      (∀ p ∈ ps, p ∈ roughPrimeUniverse N (cellCap n N η c) ((N : ℝ) ^ ω) (cellZ n N η c)) ∧
      ordinaryRosserPrefixAdmissible false ((N : ℝ) ^ cellEll n η c) ps.reverse := by
  have hbox := whole_residual_original_box hN h hu
  obtain ⟨ho, hg⟩ := inner_list_original_gates hN _ _ _ h.inner (List.ofFn u) hbox
  refine ⟨ho, ?_, hg⟩
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have hmem := ((mesh_box_dictionary hN _ _ j u).mp hbox).1 i
  exact mem_roughPrimeUniverse.mpr (mem_roughPrimeFinset.mp hmem)

private theorem cell_mark_data {n N m r : ℕ} (hN : 1 < N) {η : ℚ} (hη : 0 < η)
    {ω L : ℝ} {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell η ω M c a j)
    (x : Tuple r) (hx : x ∈ tuplesInCell N η ω c a j) :
    let w := (N : ℝ) ^ ω
    let cap := cellCap n N η c
    let z := cellZ n N η c
    let D := (N : ℝ) ^ cellEll n η c
    cellMark x ∈ jointMarks n N η w (nativeMask M N) ∧
      (List.ofFn x.2.2).prod ∈ fixedRoughSupport (ordinaryRetainOdd D) N cap w z ∧
      rowCoefficient n N η w L (cellMark x).1 (cellMark x).2 =
        (-1 : ℝ) ^ r * beta N cap w L r x.1 := by
  intro w cap z D
  obtain ⟨he, hv⟩ := mem_product.mp hx
  obtain ⟨hp, hu⟩ := mem_product.mp hv
  have ht := whole_prefix_actual hN h hp
  have ho := whole_prefix_owner hN h hp
  have hz : U1011OriginalSixteenJointNearCapCompiler.Z n N η (pack x.2.1) = z := by
    simp only [U1011OriginalSixteenJointNearCapCompiler.Z,
      U1011OriginalSixteenStaticNativeCompiler.selectedPolicy,
      U1011OriginalSixteenStaticNativeCompiler.ownerBox, ho,
      U1011OriginalSixteenJointNearCapCompiler.rowZ, z, cellZ, cellZeta]
  have hD : U1011OriginalSixteenJointNearCapCompiler.D n N η (pack x.2.1) = D := by
    simp only [U1011OriginalSixteenJointNearCapCompiler.D,
      U1011OriginalSixteenStaticNativeCompiler.selectedPolicy,
      U1011OriginalSixteenStaticNativeCompiler.ownerBox, ho,
      U1011OriginalSixteenJointNearCapCompiler.rowD, D, cellEll]
  have hD1 : 1 < D := hD ▸ (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN hη ht).2.1
  obtain ⟨ho, hrough, hgate⟩ := physical_residual_word hN h hu
  let ps := List.ofFn x.2.2
  have hprime : ∀ p ∈ ps, Nat.Prime p := fun p hp => mem_roughPrimeUniverse_prime (hrough p hp)
  have hsf := list_prod_squarefree_of_nodup_primes ps ho.nodup hprime
  have hd : ps.prod ∈ fixedRoughSupport (ordinaryRetainOdd D) N cap w z :=
    ordinary_retained_of_box_gate N cap w z D hD1 ps hrough hsf hgate
  have hlen : ps.prod.primeFactorsList.length = r := by
    have hh := Nat.primeFactorsList_unique (rfl : ps.prod = ps.prod) hprime
    simpa only [ps, List.length_ofFn] using hh.length_eq.symm
  refine ⟨?_, hd, ?_⟩
  · apply mem_sigma.mpr
    refine ⟨ht, ?_⟩
    change x.1 * ps.prod ∈ rowSupport n N η w (pack x.2.1)
    rw [rowSupport, hz, hD]
    exact mem_image.mpr ⟨(x.1, ps.prod), mem_product.mpr ⟨he, hd⟩, rfl⟩
  · change rowCoefficient n N η w L (pack x.2.1) (x.1 * ps.prod) = _
    rw [rowCoefficient, hz, hD]
    change actualSmallRoughRho (ordinaryRetainOdd D) N cap w z L (x.1 * ps.prod) = _
    rw [actual_row_coefficient_at_residual_rank _ _ _ _ _ _ he hd, hlen]

private theorem whole_cell_modulus_injective {n N m r : ℕ} (hN : 1 < N) {η : ℚ} (hη : 0 < η)
    {ω : ℝ} {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell η ω M c a j)
    (hw : ∀ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N (nativeMask M N),
      (N : ℝ) ^ ω ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N η t) :
    Set.InjOn (modulus ∘ (cellMark : Tuple r → Mark)) (tuplesInCell N η ω c a j : Set (Tuple r)) := by
  intro x hx y hy hq
  let w := (N : ℝ) ^ ω
  let cap := cellCap n N η c
  let z := cellZ n N η c
  let D := (N : ℝ) ^ cellEll n η c
  obtain ⟨hxm, hxr, _⟩ := cell_mark_data hN hη (L := 1) h x hx
  obtain ⟨hym, hyr, _⟩ := cell_mark_data hN hη (L := 1) h y hy
  have hmark := joint_modulus_injective hN hη (nativeMask M N) hw hxm hym hq
  have hp : x.2.1 = y.2.1 := by
    simpa only [cellMark, slots_pack] using congrArg (fun m : Mark => slots m.1) hmark
  have hd : (x.1, (List.ofFn x.2.2).prod) = (y.1, (List.ofFn y.2.2).prod) :=
    smallRough_factorization_unique
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w (mem_product.mp hx).1)
      (fixedRoughSupport_roughPrimeSupportedAt (ordinaryRetainOdd D) N cap w z hxr)
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w (mem_product.mp hy).1)
      (fixedRoughSupport_roughPrimeSupportedAt (ordinaryRetainOdd D) N cap w z hyr)
      (congrArg (fun m : Mark => m.2) hmark)
  have hxu := (mem_product.mp (mem_product.mp hx).2).2
  have hyu := (mem_product.mp (mem_product.mp hy).2).2
  obtain ⟨hsx, hrx, _⟩ := physical_residual_word hN h hxu
  obtain ⟨hsy, hry, _⟩ := physical_residual_word hN h hyu
  have hperm : (List.ofFn x.2.2).Perm (List.ofFn y.2.2) := by
    have hpx := Nat.primeFactorsList_unique
      (show (List.ofFn x.2.2).prod = (List.ofFn x.2.2).prod from rfl)
      (fun p hp => mem_roughPrimeUniverse_prime (hrx p hp))
    have hpy := Nat.primeFactorsList_unique
      (show (List.ofFn y.2.2).prod = (List.ofFn x.2.2).prod from (congrArg Prod.snd hd).symm)
      (fun p hp => mem_roughPrimeUniverse_prime (hry p hp))
    exact hpx.trans hpy.symm
  have he : x.1 = y.1 := congrArg (fun ab : ℕ × ℕ => ab.1) hd
  have hsx' := (hsx.imp (fun hab => hab.le)).sortedGE
  have hsy' := (hsy.imp (fun hab => hab.le)).sortedGE
  exact Prod.ext he (Prod.ext hp (List.ofFn_injective (hperm.eq_of_sortedGE hsx' hsy')))

/-- The physical marked modulus sum tested against a real function. The
three groups permute the original occurrence word. -/
theorem whole_cell_signed_modulus_tensor {n N m r : ℕ} (hN : 1 < N)
    {η : ℚ} (hη : 0 < η) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hbudget : ε < epsilonBudget n η ν)
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell η (ν * ε ^ 2) M c a j)
    (hω : ν * ε ^ 2 ≤ cellZeta n η c)
    (s₁ s₂ s₃ : List (Fin (m + 1))) (hperm : (fullWord a j).Perm (s₁ ++ s₂ ++ s₃))
    (H : ℕ → ℝ) :
    let w := (N : ℝ) ^ (ν * ε ^ 2)
    let L := (N : ℝ) ^ (ν * ε)
    let cap := cellCap n N η c
    let B := commonAlphabet N m
    let Q := wholeCellModuli N η (ν * ε ^ 2) c a j
    let ρ := jointPresievedSigma n N η w L (nativeMask M N)
    Q ⊆ jointSupport n N η w (nativeMask M N) ∧
      (∑ q ∈ Q, ρ q * H q) =
        ∑ x ∈ support B s₁, ∑ y ∈ support B s₂,
          ∑ d ∈ attachedSupport B s₃ N cap w,
            (((-1 : ℝ) ^ r / (meshMultiplicity j : ℝ)) * (multiplicity s₁ : ℝ) *
              (multiplicity s₂ : ℝ) * (multiplicity s₃ : ℝ)) *
            gamma B s₁ x * gamma B s₂ y * attachedGamma B s₃ N cap r w L d *
              H (x * y * d) := by
  intro w L cap B Q ρ
  let ω := ν * ε ^ 2
  let S := tuplesInCell N η ω c a j
  have hw (t : Four) (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (nativeMask M N)) : w ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N η t :=
    (parameters_on_joint_row hN hη hν hε hbudget ht).1
  have hS (x : Tuple r) (hx : x ∈ S) := cell_mark_data hN hη (L := L) h x hx
  have hinj := whole_cell_modulus_injective hN hη h hw
  constructor
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨cellMark x, (hS x hx).1, rfl⟩
  have hB : ∀ i ∈ fullWord a j, ∀ p ∈ B i, p.Prime ∧ w ≤ (p : ℝ) := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
    intro i hi p hp
    have hmem := (mem_filter.mp hp)
    refine ⟨(mem_roughPrimeFinset.mp hmem.1).2.1, ?_⟩
    have hpoint : ω ≤ logPrimeMeshPoint 0 1 m i.val := by
      rcases List.mem_append.mp hi with ha | hj
      · obtain ⟨f, rfl⟩ := List.mem_ofFn.mp ha
        exact hω.trans (h.markedLower f)
      · obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hj
        exact h.residualLower f
    exact (Real.rpow_le_rpow_of_exponent_le hn hpoint).trans hmem.2.1
  let c₀ := (-1 : ℝ) ^ r / (meshMultiplicity j : ℝ)
  let scalar := c₀ * (multiplicity s₁ : ℝ) * (multiplicity s₂ : ℝ) * (multiplicity s₃ : ℝ)
  let E₀ := actualSmallRosserSupport N cap w
  let G (e b : ℕ) := beta N cap w L r e * H (e * b)
  calc
    (∑ q ∈ Q, ρ q * H q) =
        ∑ x ∈ S, ρ (modulus (cellMark x)) * H (modulus (cellMark x)) := by
      change (∑ q ∈ S.image (modulus ∘ (cellMark : Tuple r → Mark)), ρ q * H q) = _
      exact sum_image hinj
    _ = ∑ ps ∈ actualPrimeSlotBox B (fullWord a j), c₀ * ∑ e ∈ E₀, G e ps.prod := by
      have hmul := inner_mesh_multiplicity_one _ h.inner
      have hrow : ∀ x ∈ S, ρ (modulus (cellMark x)) = (-1 : ℝ) ^ r * beta N cap w L r x.1 := by
        intro x hx
        change jointPresievedSigma n N η w L (nativeMask M N) (modulus (cellMark x)) = _
        rw [jointSigma_eq_row hN hη hw (hS x hx).1, (hS x hx).2.2]
      have hproduct (p : Fin 4 → ℕ) (u : Fin r → ℕ) (e : ℕ) :
          modulus (cellMark (e,p,u)) = e * (List.ofFn p ++ List.ofFn u).prod := by
        change fullPrefix (pack p) * (e * (List.ofFn u).prod) = _
        rw [fullPrefix_pack, List.prod_append]
        simp only [List.prod_ofFn]
        ring
      calc
        _ = ∑ x ∈ S, ((-1 : ℝ) ^ r * beta N cap w L r x.1) *
            H (modulus (cellMark x)) := by
          apply sum_congr rfl
          intro x hx
          rw [hrow x hx]
        _ = _ := by
          simp only [S, tuplesInCell, sum_product, hproduct, c₀, hmul, Nat.cast_one, div_one,
            E₀, G]
          simp_rw [mul_sum, ← mul_assoc]
          let T (e b : ℕ) := ((-1 : ℝ) ^ r * beta N cap w L r e) * H (e * b)
          change (∑ e ∈ actualSmallRosserSupport N cap w, ∑ p ∈ commonVectors N m 4 a,
              ∑ u ∈ commonVectors N m r j, T e (List.ofFn p ++ List.ofFn u).prod) =
            ∑ ps ∈ actualPrimeSlotBox B (fullWord a j), ∑ e ∈ actualSmallRosserSupport N cap w,
              T e ps.prod
          rw [sum_comm (s := actualPrimeSlotBox B (fullWord a j))]
          apply sum_congr rfl
          intro e _
          rw [fullWord, actualPrimeSlotBox_product_sum_append B _ _ (T e)]
          change (∑ p ∈ commonVectors N m 4 a, ∑ u ∈ commonVectors N m r j,
              T e (List.ofFn p ++ List.ofFn u).prod) =
            ∑ ps ∈ meshPrimeBox N N 1 N m a, ∑ us ∈ meshPrimeBox N N 1 N m j,
              T e (ps.prod * us.prod)
          simp_rw [← vectors_sum_list N m r j]
          rw [← vectors_sum_list N m 4 a]
          simp only [List.prod_append]
    _ = ∑ e ∈ E₀, ∑ ps ∈ actualPrimeSlotBox B (fullWord a j), c₀ * G e ps.prod := by
      simp_rw [mul_sum]
      exact sum_comm
    _ = ∑ e ∈ E₀, ∑ x ∈ support B s₁, ∑ y ∈ support B s₂, ∑ d ∈ support B s₃,
        scalar * gamma B s₁ x * gamma B s₂ y * gamma B s₃ d * G e (x * y * d) := by
      apply sum_congr rfl
      intro e _
      rw [actualPrimeSlotBox_product_sum_perm B hperm (fun p => c₀ * G e p), List.append_assoc,
        actualPrimeSlotBox_product_sum_append B s₁ (s₂ ++ s₃) (fun p => c₀ * G e p)]
      have hadd (ps : List ℕ) := actualPrimeSlotBox_product_sum_append B s₂ s₃
        (fun p => c₀ * G e (ps.prod * p))
      simp_rw [hadd, ← Nat.mul_assoc]
      exact three_group_sum_per_label B s₁ s₂ s₃ c₀ (G e)
    _ = ∑ x ∈ support B s₁, ∑ y ∈ support B s₂, ∑ e ∈ E₀, ∑ d ∈ support B s₃,
        scalar * gamma B s₁ x * gamma B s₂ y * gamma B s₃ d * G e (x * y * d) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      have hlabels (i : Fin (m + 1)) (hi : i ∈ s₃) : i ∈ fullWord a j :=
        hperm.symm.mem_iff.mp (List.mem_append.mpr (Or.inr hi))
      have hf := attached_fullq_sum B s₃ N cap r w L
        (fun i hi p hp => (hB i (hlabels i hi) p hp).1)
        (fun i hi p hp => (hB i (hlabels i hi) p hp).2)
        (fun d => H (x * y * d))
      simpa only [scalar, c₀, E₀, G, mul_sum, mul_assoc, mul_left_comm, mul_comm] using
        congrArg (fun t : ℝ => scalar * gamma B s₁ x * gamma B s₂ y * t) hf.symm

/-- Exact signed PP for one original certified ALL16 marked cell. The
same physical moduli appear in the count and its primitive mean. The only
choice of three groups is a permutation of the original occurrence word. -/
theorem whole_cell_signed_PP_tensor {n N m r k P : ℕ} (hN : 1 < N)
    {η : ℚ} (hη : 0 < η) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hbudget : ε < epsilonBudget n η ν)
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell η (ν * ε ^ 2) M c a j)
    (hω : ν * ε ^ 2 ≤ cellZeta n η c)
    (s₁ s₂ s₃ : List (Fin (m + 1))) (hperm : (fullWord a j).Perm (s₁ ++ s₂ ++ s₃))
    (W : (Fin k → Fin (P + 1)) → ℝ) :
    let w := (N : ℝ) ^ (ν * ε ^ 2)
    let L := (N : ℝ) ^ (ν * ε)
    let cap := cellCap n N η c
    let B := commonAlphabet N m
    let Q := wholeCellModuli N η (ν * ε ^ 2) c a j
    let ρ := jointPresievedSigma n N η w L (nativeMask M N)
    let H (q : ℕ) := ∑ t ∈ labelledPrimeTuples k P, W t *
      ((if Nat.ModEq q (labelledProduct t) N then (1 : ℝ) else 0) -
        (if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0) / (Nat.totient q : ℝ))
    Q ⊆ jointSupport n N η w (nativeMask M N) ∧
      primeProductSignedError k P N Q ρ W =
        ∑ x ∈ support B s₁, ∑ y ∈ support B s₂,
          ∑ d ∈ attachedSupport B s₃ N cap w,
            (((-1 : ℝ) ^ r / (meshMultiplicity j : ℝ)) * (multiplicity s₁ : ℝ) *
              (multiplicity s₂ : ℝ) * (multiplicity s₃ : ℝ)) *
            gamma B s₁ x * gamma B s₂ y * attachedGamma B s₃ N cap r w L d *
              H (x * y * d) := by
  intro w L cap B Q ρ H
  exact whole_cell_signed_modulus_tensor hN hη hν hε hbudget h hω s₁ s₂ s₃ hperm H

end
end ImbalancedChen.P5Z.All16MarkedCommonFineSource
