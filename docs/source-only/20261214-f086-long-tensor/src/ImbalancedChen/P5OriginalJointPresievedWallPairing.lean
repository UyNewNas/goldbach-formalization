import ImbalancedChen.P5OriginalJointPresievedWallCarrier
import ImbalancedChen.P1ActualMovingAffineWallMass
import ImbalancedChen.ActualPrimeBoxMass

/-! F086 V4: inject the projected remainder carrier into the dependent
product of the original marked prime vector and its canonical rough vector.
This removes multiplicity before any product-mass estimate is attempted.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set
open scoped BigOperators
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalPresievedRoughRank OriginalPresievedRoughPrimeSlots
open All16MarkedCommonFineAssembly

abbrev WallPairType (R : ℕ) :=
  Σ r : Fin (R+1), (Fin 4 → ℕ) × (Fin r.val → ℕ)

abbrev AdoptedWallCarrier (n N m Q : ℕ) (eta : ℚ) (nu epsilon : ℝ) :=
  {z : RoughWallMark // z ∈ roughWallCarrier (rankBound nu epsilon)
    n N m Q eta (nu*epsilon^2) ((N:ℝ)^(nu*epsilon))
      FullMask.P1E0E1.pairRegion}

noncomputable def wallWitnessExists {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :=
  roughWallCarrier_actual_vectors hN heta hnu he heBudget z.property

noncomputable def wallRank {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) : ℕ :=
  Classical.choose (wallWitnessExists hN heta hnu he heBudget z)

theorem wallRank_le {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
    wallRank hN heta hnu he heBudget z ≤ rankBound nu epsilon :=
  (Classical.choose_spec (wallWitnessExists hN heta hnu he heBudget z)).1

noncomputable def wallVector {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
    Fin (wallRank hN heta hnu he heBudget z) → ℕ :=
  Classical.choose ((Classical.choose_spec
    (wallWitnessExists hN heta hnu he heBudget z)).2.2)

theorem wallVector_spec {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
    List.ofFn (wallVector hN heta hnu he heBudget z) =
      rowSlots n N eta ((N:ℝ)^(nu*epsilon^2)) z.val.1 z.val.2 ∧
    (List.ofFn (wallVector hN heta hnu he heBudget z)).prod = z.val.2 ∧
    StrictAnti (wallVector hN heta hnu he heBudget z) ∧
    slots z.val.1 ∈ actualPrimeBoxTuples N
      (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) ∧
    wallVector hN heta hnu he heBudget z ∈ actualPrimeBoxTuples N
      (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) ∧
    roughWallWeight z.val =
      (∏ i : Fin 4,1/((slots z.val.1 i:ℝ)-1)) *
        (∏ i : Fin (wallRank hN heta hnu he heBudget z),
          1/((wallVector hN heta hnu he heBudget z i:ℝ)-1)) ∧
    (slots z.val.1 ∈ primeAffineWallStrip (markWallLinear n)
      (markWallHeight n eta)
      (2*logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m) ∨
     wallVector hN heta hnu he heBudget z ∈
       primeAffineWallStrip (roughWallLinear (wallRank hN heta hnu he heBudget z) n)
        (roughWallHeight (wallRank hN heta hnu he heBudget z) n eta (nu*epsilon^2))
        (roughWallWidthFactor (wallRank hN heta hnu he heBudget z) *
          logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m)) := by
  exact Classical.choose_spec ((Classical.choose_spec
    (wallWitnessExists hN heta hnu he heBudget z)).2.2)

theorem wallVector_prod {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
    (List.ofFn (wallVector hN heta hnu he heBudget z)).prod=z.val.2 :=
  (wallVector_spec hN heta hnu he heBudget z).2.1

def wallPairOfCarrier {R n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) : WallPairType R :=
  ⟨⟨wallRank hN heta hnu he heBudget z,
      Nat.lt_succ_of_le ((wallRank_le hN heta hnu he heBudget z).trans hR)⟩,
    (slots z.val.1, wallVector hN heta hnu he heBudget z)⟩

theorem wallPairOfCarrier_injective {R n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R) :
    Function.Injective (wallPairOfCarrier (R := R) hN heta hnu he heBudget hR) := by
  intro z z' hpair
  apply Subtype.ext
  have hr := congrArg (fun x : WallPairType R => x.1.val) hpair
  cases hr
  have hp := congrArg (fun x : WallPairType R => x.2.1) hpair
  have hu := congrArg (fun x : WallPairType R => x.2.2) hpair
  exact roughWallMark_eq_of_words hp hu
    (wallVector_prod hN heta hnu he heBudget z)
    (wallVector_prod hN heta hnu he heBudget z')

def wallPairWeight {R : ℕ} (x : WallPairType R) : ℝ :=
  (∏ i : Fin 4, 1/((x.2.1 i:ℝ)-1)) *
    (∏ i : Fin x.1.val, 1/((x.2.2 i:ℝ)-1))

theorem wallPairWeight_nonneg {R N : ℕ} {rho : ℝ} (x : WallPairType R)
    (hp : x.2.1 ∈ actualPrimeBoxTuples N
      (fun _ : Fin 4 => wallPrimeFloor rho) (fun _ => (59/250:ℝ)))
    (hu : x.2.2 ∈ actualPrimeBoxTuples N
      (fun _ : Fin x.1.val => wallPrimeFloor rho) (fun _ => (59/250:ℝ))) :
    0 ≤ wallPairWeight x := by
  unfold wallPairWeight
  exact mul_nonneg (actualPrimeBoxWeight_nonneg hp)
    (actualPrimeBoxWeight_nonneg hu)


def wallPairCarrier {R n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R) :
    Finset (WallPairType R) :=
  (roughWallCarrier (rankBound nu epsilon) n N m Q eta
    (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion).attach.image
      (wallPairOfCarrier hN heta hnu he heBudget hR)

def allWallPairs {R N : ℕ} (rho : ℝ) : Finset (WallPairType R) :=
  Finset.univ.filter (fun x =>
    x.2.1 ∈ actualPrimeBoxTuples N
      (fun _ : Fin 4 => wallPrimeFloor rho) (fun _ => (59/250:ℝ)) ∧
    x.2.2 ∈ actualPrimeBoxTuples N
      (fun _ : Fin x.1.val => wallPrimeFloor rho) (fun _ => (59/250:ℝ)))

def wallPairOnWall {R n N m : ℕ} (eta : ℚ) (rho : ℝ)
    (x : WallPairType R) : Prop :=
  x.2.1 ∈ primeAffineWallStrip (markWallLinear n) (markWallHeight n eta)
    (2*logPrimeMeshStep (wallPrimeFloor rho) (59/250) m) ∨
  x.2.2 ∈ primeAffineWallStrip (roughWallLinear x.1.val n)
    (roughWallHeight x.1.val n eta rho)
    (roughWallWidthFactor x.1.val *
      logPrimeMeshStep (wallPrimeFloor rho) (59/250) m)

theorem wallPairWeight_eq_roughWallWeight {R n N m Q : ℕ}
    {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
    wallPairWeight (wallPairOfCarrier hN heta hnu he heBudget hR z) =
      roughWallWeight z.val := by
  have hs := wallVector_spec hN heta hnu he heBudget z
  have hw := hs.2.2.2.2.2.1
  exact hw.symm

theorem wallPairCarrier_subset_allWallPairs {R n N m Q : ℕ}
    {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R) :
    wallPairCarrier hN heta hnu he heBudget hR ⊆
      allWallPairs (R := R) N (nu*epsilon^2) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have hs := wallVector_spec hN heta hnu he heBudget z
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hs.2.2.2.1,hs.2.2.2.2.1⟩⟩

theorem wallPairCarrier_on_wall {R n N m Q : ℕ}
    {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R) :
    wallPairCarrier hN heta hnu he heBudget hR ⊆
      (allWallPairs (R := R) N (nu*epsilon^2)).filter
        (wallPairOnWall n m eta (nu*epsilon^2)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have hs := wallVector_spec hN heta hnu he heBudget z
  exact Finset.mem_filter.mpr ⟨wallPairCarrier_subset_allWallPairs
    hN heta hnu he heBudget hR (Finset.mem_image.mpr ⟨z,hz,rfl⟩),
    hs.2.2.2.2.2.2⟩

theorem roughWallMass_eq_wallPairCarrierMass {R n N m Q : ℕ}
    {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R) :
    roughWallMass (rankBound nu epsilon) n N m Q eta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion =
    ∑ x ∈ wallPairCarrier hN heta hnu he heBudget hR, wallPairWeight x := by
  unfold roughWallMass wallPairCarrier
  rw [Finset.sum_attach]
  rw [Finset.sum_image (wallPairOfCarrier_injective hN heta hnu he heBudget hR).injOn]
  apply Finset.sum_congr rfl
  intro z hz
  exact wallPairWeight_eq_roughWallWeight hN heta hnu he heBudget hR z


theorem wallPairWeight_nonneg_of_mem_allWallPairs {R N : ℕ} {rho : ℝ}
    {x : WallPairType R} (hx : x ∈ allWallPairs (R := R) N rho) :
    0 ≤ wallPairWeight x := by
  obtain ⟨_,hp,hu⟩ := Finset.mem_filter.mp hx
  exact wallPairWeight_nonneg x hp hu

theorem roughWallMass_le_wallPairMajorants
    {R n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hR : rankBound nu epsilon ≤ R) :
    roughWallMass (rankBound nu epsilon) n N m Q eta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion ≤
      (∑ x ∈ allWallPairs (R := R) N (nu*epsilon^2),
        if x.2.1 ∈ primeAffineWallStrip (markWallLinear n)
          (markWallHeight n eta)
          (2*logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m)
        then wallPairWeight x else 0) +
      (∑ x ∈ allWallPairs (R := R) N (nu*epsilon^2),
        if x.2.2 ∈ primeAffineWallStrip (roughWallLinear x.1.val n)
          (roughWallHeight x.1.val n eta (nu*epsilon^2))
          (roughWallWidthFactor x.1.val *
            logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m)
        then wallPairWeight x else 0) := by
  rw [roughWallMass_eq_wallPairCarrierMass hN heta hnu he heBudget hR]
  let A := allWallPairs (R := R) N (nu*epsilon^2)
  let C := wallPairCarrier hN heta hnu he heBudget hR
  let P := fun x : WallPairType R =>
    x.2.1 ∈ primeAffineWallStrip (markWallLinear n) (markWallHeight n eta)
      (2*logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m)
  let Qw := fun x : WallPairType R =>
    x.2.2 ∈ primeAffineWallStrip (roughWallLinear x.1.val n)
      (roughWallHeight x.1.val n eta (nu*epsilon^2))
      (roughWallWidthFactor x.1.val *
        logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m)
  have hsub : C ⊆ A.filter (fun x => P x ∨ Qw x) := by
    simpa only [A,P,Qw,wallPairOnWall] using
      wallPairCarrier_on_wall hN heta hnu he heBudget hR
  have hnonneg : ∀ x ∈ A, 0 ≤ wallPairWeight x :=
    fun x hx => wallPairWeight_nonneg_of_mem_allWallPairs hx
  calc
    _ ≤ ∑ x ∈ A.filter (fun x => P x ∨ Qw x), wallPairWeight x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x hx hnot
      exact hnonneg x hx
    _ = ∑ x ∈ A, if P x ∨ Qw x then wallPairWeight x else 0 := by
      simp [Finset.sum_filter]
    _ ≤ ∑ x ∈ A, (if P x then wallPairWeight x else 0) +
          (if Qw x then wallPairWeight x else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hp : P x
      · by_cases hq : Qw x
        · exact le_add_of_nonneg_right (hnonneg x hx)
        · simp [hp,hq]
      · by_cases hq : Qw x
        · simp [hp,hq]
        · simp [hp,hq]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      rfl

#print axioms wallRank_le
#print axioms wallVector_spec
#print axioms wallPairOfCarrier_injective
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
