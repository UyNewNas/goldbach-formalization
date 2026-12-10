import ImbalancedChen.P5ZU1011OriginalFifteenJointNativeRows
import ImbalancedChen.ActualPrimeBoxMass

/-! F086 S1: direct finite transport of the original unpaired U10+U11
selector. Reuse the original reversed slots, logarithm/rpow equivalences
and full-totient bijection proof. The exact joint selector already
contains all three order tests, the p3 upper wall and the p4 upper wall.
No paired harmonic stack, limit, or analytic distribution premise. -/
namespace ImbalancedChen.P5Z.U1011NativeUnpairedPrimeBox
noncomputable section
open Set Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenArithmeticProducts
open U1011OriginalFifteenJointNativeRows P5U1011JointOverlap

def unslots (p : Fin 4 → ℕ) : Four := ((p 3,p 2),(p 1,p 0))

theorem unslots_slots (t : Four) : unslots (slots t)=t := by
  rcases t with ⟨⟨p1,p2⟩,⟨p3,p4⟩⟩
  rfl

theorem slots_unslots (p : Fin 4 → ℕ) : slots (unslots p)=p := by
  funext i
  fin_cases i <;> rfl

theorem slots_injective : Function.Injective slots := by
  intro t u h
  have hh := congrArg unslots h
  simpa only [unslots_slots] using hh

def unpairedDomain : Set LogFour :=
  {v | (417/5000 : ℝ) ≤ v 3 ∧ v 3 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0 ∧
    v 1 < (19/125 : ℝ) ∧ v 0 < (59/250 : ℝ)}

def physicalJoint (N : ℕ) (p : Fin 4 → ℕ) : Prop :=
  (N : ℝ)^(417/5000 : ℝ) ≤ (p 3 : ℝ) ∧ p 3 < p 2 ∧ p 2 < p 1 ∧ p 1 < p 0 ∧
    (p 1 : ℝ) < (N : ℝ)^(19/125 : ℝ) ∧ (p 0 : ℝ) < (N : ℝ)^(59/250 : ℝ)

theorem unslots_joint_iff (N : ℕ) (p : Fin 4 → ℕ) :
    unslots p ∈ jointSelector N (fun _ => False) ↔
      (∀ i, p i ∈ chenAdditivePrimeCarrier N) ∧ physicalJoint N p := by
  simp only [jointSelector, chenY1011JointPrimeSelector, Finset.mem_filter,
    Finset.mem_product, unslots, physicalJoint, Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true, not_false_eq_true, or_true]
  tauto

theorem log_unpairedDomain_iff_physicalJoint {N : ℕ} (hN : 1 < N)
    (p : Fin 4 → ℕ) (hp : ∀ i, 0 < p i) :
    actualPrimeTupleLog N p ∈ unpairedDomain ↔ physicalJoint N p := by
  have hNr : (1 : ℝ)<N := by exact_mod_cast hN
  have hlow (a : ℝ) (i : Fin 4) :
      a≤actualPrimeTupleLog N p i ↔ (N : ℝ)^a≤(p i : ℝ) := by
    have h := (Real.rpow_le_rpow_left_iff hNr :
      (N : ℝ)^a≤(N : ℝ)^(actualPrimeTupleLog N p i) ↔ a≤actualPrimeTupleLog N p i)
    simpa only [actualPrimeTupleLog_rpow hN p hp] using h.symm
  have hhigh (a : ℝ) (i : Fin 4) :
      actualPrimeTupleLog N p i<a ↔ (p i : ℝ)<(N : ℝ)^a := by
    have h := (Real.rpow_lt_rpow_left_iff hNr :
      (N : ℝ)^(actualPrimeTupleLog N p i)<(N : ℝ)^a ↔ actualPrimeTupleLog N p i<a)
    simpa only [actualPrimeTupleLog_rpow hN p hp] using h.symm
  have horder (i j : Fin 4) : actualPrimeTupleLog N p i<actualPrimeTupleLog N p j ↔ p i<p j := by
    have h := (Real.rpow_lt_rpow_left_iff hNr :
      (N : ℝ)^(actualPrimeTupleLog N p i)<(N : ℝ)^(actualPrimeTupleLog N p j) ↔
        actualPrimeTupleLog N p i<actualPrimeTupleLog N p j)
    have hh : actualPrimeTupleLog N p i<actualPrimeTupleLog N p j ↔ (p i : ℝ)<p j := by
      simpa only [actualPrimeTupleLog_rpow hN p hp] using h.symm
    exact hh.trans Nat.cast_lt
  simp only [unpairedDomain, Set.mem_ofPred_eq, physicalJoint]
  rw [horder 3 2, horder 2 1, horder 1 0, hlow (417 / 5000) 3,
    hhigh (19 / 125) 1, hhigh (59 / 250) 0]

def boxTuples (N : ℕ) : Finset (Fin 4 → ℕ) :=
  actualPrimeBoxTuples N (fun _ : Fin 4 => (417/5000 : ℝ)) (fun _ => (59/250 : ℝ))

def jointTuples (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (boxTuples N).filter (fun p => actualPrimeTupleLog N p ∈ unpairedDomain)

theorem unslots_mem_joint_iff_jointTuples {N : ℕ} (hN : 1 < N) (p : Fin 4 → ℕ) :
    unslots p ∈ jointSelector N (fun _ => False) ↔ p ∈ jointTuples N := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hupper : (N : ℝ)^(59/250 : ℝ) < N := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hNr
      (by norm_num : (59/250 : ℝ) < 1)
  constructor
  · intro ht
    obtain ⟨hc,hphy⟩ := (unslots_joint_iff N p).1 ht
    have hp : ∀ i, Nat.Prime (p i) := fun i => (mem_chenAdditivePrimeCarrier.mp (hc i)).2.1
    have hd := (log_unpairedDomain_iff_physicalJoint hN p (fun i => (hp i).pos)).2 hphy
    apply Finset.mem_filter.mpr
    refine ⟨?_, hd⟩
    apply (mem_actualPrimeBoxTuples_log_iff hN _ _ p).2
    refine ⟨fun i => ⟨hp i,(hp i).coprime_iff_not_dvd.mp (mem_chenAdditivePrimeCarrier.mp (hc i)).2.2⟩, ?_⟩
    have hcube := joint_coordinates_cube hN ht
    simpa only [coordinates, slots_unslots, U1011OriginalFifteenNativeGridCells.cube,
      U1011OriginalFifteenNativeGridCells.lower, U1011OriginalFifteenNativeGridCells.upper,
      Rat.cast_div, Rat.cast_ofNat] using hcube
  · intro hp
    obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hp
    have hi := mem_actualPrimeBoxTuples_iff.mp hb
    apply (unslots_joint_iff N p).2
    refine ⟨?_, (log_unpairedDomain_iff_physicalJoint hN p (fun i => (hi i).1.pos)).1 hd⟩
    intro i
    apply mem_chenAdditivePrimeCarrier.mpr
    refine ⟨?_,(hi i).1,(hi i).1.coprime_iff_not_dvd.mpr (hi i).2.1⟩
    exact_mod_cast (hi i).2.2.2.trans hupper

def nativeUnpaired (N : ℕ) (f : LogFour → ℝ) : ℝ :=
  ∑ t ∈ jointSelector N (fun _ => False), f (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ)

theorem nativeUnpaired_eq_actualPrimeBox {N : ℕ} (hN : 1<N) (f : LogFour → ℝ) :
    nativeUnpaired N f=actualPrimeBoxTestSum N (fun _ : Fin 4 => (417/5000 : ℝ))
      (fun _ => (59/250 : ℝ)) (unpairedDomain.indicator f) := by
  calc
    _ = ∑ p ∈ jointTuples N, (∏ i,1/((p i : ℝ)-1))*f (actualPrimeTupleLog N p) := by
      unfold nativeUnpaired
      refine Finset.sum_bij (fun t _ => slots t) ?_ ?_ ?_ ?_
      · intro t ht
        apply (unslots_mem_joint_iff_jointTuples hN (slots t)).1
        simpa only [unslots_slots] using ht
      · intro t _ u _ htu
        exact slots_injective htu
      · intro p hp
        exact ⟨unslots p,(unslots_mem_joint_iff_jointTuples hN p).2 hp,slots_unslots p⟩
      · intro t ht
        have hj := ht
        have hpbox : slots t ∈ boxTuples N :=
          (Finset.mem_filter.mp ((unslots_mem_joint_iff_jointTuples hN (slots t)).1
            (by simpa only [unslots_slots] using ht))).1
        have htot := actualPrimeBoxTuple_reciprocalTotient hpbox (slots_strictAnti hj).injective
        change f (actualPrimeTupleLog N (slots t))/(Nat.totient (∏ i,slots t i) : ℝ)=_
        calc
          _ = (1/(Nat.totient (∏ i,slots t i) : ℝ))*f (actualPrimeTupleLog N (slots t)) := by ring
          _ = _ := by rw [htot]
    _ = _ := by
      unfold jointTuples boxTuples actualPrimeBoxTestSum
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hd : actualPrimeTupleLog N p ∈ unpairedDomain <;> simp [hd]

end
end ImbalancedChen.P5Z.U1011NativeUnpairedPrimeBox
