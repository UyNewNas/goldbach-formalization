import ImbalancedChen.P5OriginalJointPresievedWallCarrier
import ImbalancedChen.P1ActualMovingAffineWallMass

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

def wallWitnessExists {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
    ∃ r : ℕ, r≤rankBound nu epsilon ∧ ∃ u : Fin r → ℕ,
      (List.ofFn u).prod=z.val.2 := by
  obtain ⟨r,hr,u,hprod,_,_,_,_,_,_⟩ :=
    roughWallCarrier_actual_vectors hN heta hnu he heBudget z.property
  exact ⟨r,hr,u,hprod⟩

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
  Classical.choose (Classical.choose_spec
    (wallWitnessExists hN heta hnu he heBudget z)).2

theorem wallVector_prod {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
    (List.ofFn (wallVector hN heta hnu he heBudget z)).prod=z.val.2 :=
  Classical.choose_spec (Classical.choose_spec
    (wallWitnessExists hN heta hnu he heBudget z)).2

theorem wallVector_full_spec {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) :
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
  obtain ⟨r,hr,u,hprod,hanti,hmark,hrough,hweight,hwall⟩ :=
    roughWallCarrier_mem_fixed_wall_union hN heta hnu he heBudget z.property
  have hRank : wallRank hN heta hnu he heBudget z = r := by
    unfold wallRank
    congr 1
    apply Subsingleton.elim
  have hVector : wallVector hN heta hnu he heBudget z = hRank ▸ u := by
    unfold wallVector
    congr 1
    apply Subsingleton.elim
  subst r
  subst u
  exact ⟨hanti,hmark,hrough,hweight,hwall⟩

def wallPairOfCarrier {R n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (z : AdoptedWallCarrier n N m Q eta nu epsilon) : WallPairType R :=
  ⟨⟨wallRank hN heta hnu he heBudget z, by
      have h := wallRank_le hN heta hnu he heBudget z
      exact Nat.lt_succ_of_le (h.trans (Nat.le_of_lt_succ (Nat.lt_succ_self R)))⟩,
    (slots z.val.1, wallVector hN heta hnu he heBudget z)⟩

theorem wallPairOfCarrier_injective {R n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu) :
    Function.Injective (wallPairOfCarrier (R := R) hN heta hnu he heBudget) := by
  intro z z' hpair
  apply Subtype.ext
  have hr := congrArg (fun x : WallPairType R => x.1.val) hpair
  have hp := congrArg (fun x : WallPairType R => x.2.1) hpair
  have hu := congrArg (fun x : WallPairType R => x.2.2) hpair
  have hprod := wallVector_prod hN heta hnu he heBudget z
  have hprod' := wallVector_prod hN heta hnu he heBudget z'
  exact roughWallMark_eq_of_words hp hu hprod hprod'

def wallPairWeight {R : ℕ} (x : WallPairType R) : ℝ :=
  (∏ i : Fin 4, 1/((x.2.1 i:ℝ)-1)) *
    (∏ i : Fin x.1.val, 1/((x.2.2 i:ℝ)-1))

theorem wallPairWeight_nonneg {R : ℕ} (x : WallPairType R)
    (hp : x.2.1 ∈ actualPrimeBoxTuples 2
      (fun _ => (1:ℝ)) (fun _ => (2:ℝ))) : 0 ≤ wallPairWeight x := by
  unfold wallPairWeight
  positivity

#print axioms wallRank_le
#print axioms wallVector_prod
#print axioms wallPairOfCarrier_injective
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
