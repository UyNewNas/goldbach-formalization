import ImbalancedChen.F043V4PhysicalRetainedRawRow
import ImbalancedChen.ActualPrimeFineWordMultiplicity

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
Exact owner partition of the literal original unrestricted rough tuple
box, including repeated primes. The owner map is explicit because the
historical twoFineOwner definition is missing. The partition and the
M_res/k! identity hold for any map, but the historical choice still
must be bound; no source equivalence or analytic licence is assumed.
-/
namespace ImbalancedChen.P5Z.F043V4OwnerInterleavings
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open F043V4RetainedRawRow
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryPresievedSigma
open U1011OriginalSixteenArithmeticProducts

def rawBox (N cap k : ℕ) (w Z : ℝ) : Finset (List ℕ) :=
  actualPrimeSlotBox (fun _ : Unit => roughPrimeFinset N cap w Z) (List.replicate k ())

def ownerAlphabet (N cap : ℕ) (w Z : ℝ) (owner : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (roughPrimeFinset N cap w Z).filter (fun p => owner p = i)

def ownerWords (N cap k : ℕ) (w Z : ℝ) (owner : ℕ → ℕ) : Finset (List ℕ) :=
  (rawBox N cap k w Z).image (List.map owner)

def ownerMres (J : List ℕ) : ℕ := actualPrimeFineWordMultiplicity J

def ownerAtomRawFibre (N cap : ℕ) (w Z : ℝ) (owner : ℕ → ℕ)
    (J : List ℕ) (d : ℕ) : ℝ :=
  (actualPrimeTupleCoefficient (actualPrimeSlotBox (ownerAlphabet N cap w Z owner) J) d : ℝ) /
    (ownerMres J : ℝ)

private theorem slotBox_cons_mem {ι : Type*} (B : ι → Finset ℕ) (i : ι)
    (J : List ι) (p : ℕ) (ps : List ℕ) :
    p :: ps ∈ actualPrimeSlotBox B (i :: J) ↔
      p ∈ B i ∧ ps ∈ actualPrimeSlotBox B J := by
  constructor
  · intro h
    obtain ⟨⟨q, qs⟩, hmem, heq⟩ := Finset.mem_image.mp h
    obtain ⟨hq, hqs⟩ := Finset.mem_product.mp hmem
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    exact ⟨hq, hqs⟩
  · rintro ⟨hp, hps⟩
    exact Finset.mem_image.mpr ⟨(p, ps), Finset.mem_product.mpr ⟨hp, hps⟩, rfl⟩

/-- The fibre of the actual coordinatewise owner map is a WHOLE
Cartesian box with precisely the same half-open-owner prime sets. -/
theorem ownerBox_mem_iff (N cap : ℕ) (w Z : ℝ) (owner : ℕ → ℕ)
    (J ps : List ℕ) :
    ps ∈ actualPrimeSlotBox (ownerAlphabet N cap w Z owner) J ↔
      ps ∈ rawBox N cap J.length w Z ∧ ps.map owner = J := by
  induction J generalizing ps with
  | nil => simp [rawBox, actualPrimeSlotBox]
  | cons i J ih =>
    cases ps with
    | nil => simp [actualPrimeSlotBox, rawBox]
    | cons p ps =>
      simp only [rawBox, List.length_cons, List.replicate_succ, slotBox_cons_mem,
        ownerAlphabet, Finset.mem_filter, List.map_cons, List.cons.injEq]
      have h := ih ps
      unfold rawBox at h
      rw [h]
      tauto

theorem ownerWords_length {N cap k : ℕ} {w Z : ℝ} {owner : ℕ → ℕ}
    {J : List ℕ} (hJ : J ∈ ownerWords N cap k w Z owner) :
    J.length = k := by
  obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp hJ
  rw [List.length_map]
  simpa only [List.length_replicate] using
    actualPrimeSlotBox_length (fun _ : Unit => roughPrimeFinset N cap w Z)
      (List.replicate k ()) ps hps

theorem ownerMres_pos (J : List ℕ) : 0 < ownerMres J := by
  unfold ownerMres actualPrimeFineWordMultiplicity
  exact Finset.prod_pos (fun i _ => Nat.factorial_pos (J.count i))

/-- Partition every raw product fibre by the complete owner word.
No squarefree restriction or quotient of the ordered tuples is used. -/
theorem raw_fibre_count_by_owner (N cap k : ℕ) (w Z : ℝ)
    (owner : ℕ → ℕ) (d : ℕ) :
    (actualPrimeTupleCoefficient (rawBox N cap k w Z) d : ℝ) =
      ∑ J ∈ ownerWords N cap k w Z owner,
        (actualPrimeTupleCoefficient (actualPrimeSlotBox (ownerAlphabet N cap w Z owner) J) d : ℝ) := by
  let T := (rawBox N cap k w Z).filter (fun ps => ps.prod = d)
  have hmaps : ∀ ps ∈ T, ps.map owner ∈ ownerWords N cap k w Z owner := by
    intro ps hp
    exact Finset.mem_image.mpr ⟨ps, (Finset.mem_filter.mp hp).1, rfl⟩
  calc
    _ = ∑ ps ∈ T, (1 : ℝ) := by
      simp [T, actualPrimeTupleCoefficient]
    _ = ∑ J ∈ ownerWords N cap k w Z owner,
          ∑ ps ∈ T.filter (fun ps => ps.map owner = J), (1 : ℝ) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hlen := ownerWords_length hJ
      have hf : T.filter (fun ps => ps.map owner = J) =
          (actualPrimeSlotBox (ownerAlphabet N cap w Z owner) J).filter
            (fun ps => ps.prod = d) := by
        ext ps
        simp only [T, Finset.mem_filter, ownerBox_mem_iff, hlen]
        tauto
      rw [hf]
      simp [actualPrimeTupleCoefficient]

/-- The original residual interleaving scalar M_res/k! restores the
within-owner factorial exactly once, including rank zero. -/
theorem raw_normalized_fibre_by_Mres (N cap k : ℕ) (w Z : ℝ)
    (owner : ℕ → ℕ) (d : ℕ) :
    actualNormalizedPrimeTupleCoefficient (rawBox N cap k w Z) k d =
      ∑ J ∈ ownerWords N cap k w Z owner,
        ((ownerMres J : ℝ) / (k.factorial : ℝ)) *
          ownerAtomRawFibre N cap w Z owner J d := by
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  calc
    _ = (∑ J ∈ ownerWords N cap k w Z owner,
          (actualPrimeTupleCoefficient (actualPrimeSlotBox (ownerAlphabet N cap w Z owner) J) d : ℝ)) /
          (k.factorial : ℝ) := by
      rw [← raw_fibre_count_by_owner N cap k w Z owner d]
      rfl
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro J hJ
      have hM : (ownerMres J : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (ownerMres_pos J))
      unfold ownerAtomRawFibre
      field_simp <;> ring

/-- Same original gate and common beta, outside the owner fibre. -/
theorem retained_raw_signed_row_by_owner (N cap k : ℕ) (w Z L B : ℝ)
    (owner : ℕ → ℕ) (e d : ℕ) :
    retainedRawRow N cap k w Z L B e d =
      ∑ J ∈ ownerWords N cap k w Z owner,
        (if retainedGate L d then (-1 : ℝ) ^ k else 0) *
          rankBeta N cap k w B e *
          ((ownerMres J : ℝ) / (k.factorial : ℝ)) *
          ownerAtomRawFibre N cap w Z owner J d := by
  unfold retainedRawRow
  change _ * actualNormalizedPrimeTupleCoefficient (rawBox N cap k w Z) k d = _
  rw [raw_normalized_fibre_by_Mres N cap k w Z owner d, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  ring

/-- Apply the exact owner sum to the original physical ALL16 row.
The map is still explicit: the historical two-fine choice must be
identified before this can replace the missing historical module. -/
theorem physical_joint_row_by_owner {n N e d : ℕ} {eta : ℚ}
    {w B : ℝ} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (heta : 0 < eta) {t : Four}
    (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E)
    (he : e ∈ actualSmallRosserSupport N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w)
    (hd : d ∈ fixedRoughSupport
      (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w
      (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
    (owner : ℕ → ℕ) :
    let Z := U1011OriginalSixteenJointNearCapCompiler.Z n N eta t
    let L := U1011OriginalSixteenJointNearCapCompiler.D n N eta t
    let cap := Nat.ceil Z
    let k := d.primeFactors.card
    rowCoefficient n N eta w B t (e * d) =
      ∑ J ∈ ownerWords N cap k w Z owner,
        (if retainedGate L d then (-1 : ℝ) ^ k else 0) *
          rankBeta N cap k w B e *
          ((ownerMres J : ℝ) / (k.factorial : ℝ)) *
          ownerAtomRawFibre N cap w Z owner J d := by
  dsimp only
  rw [physical_joint_row_retained_raw_value hN heta ht he hd,
    retained_raw_signed_row_by_owner]

#print axioms physical_joint_row_by_owner
#print axioms ownerBox_mem_iff
#print axioms raw_fibre_count_by_owner
#print axioms raw_normalized_fibre_by_Mres
#print axioms retained_raw_signed_row_by_owner
end
end ImbalancedChen.P5Z.F043V4OwnerInterleavings
