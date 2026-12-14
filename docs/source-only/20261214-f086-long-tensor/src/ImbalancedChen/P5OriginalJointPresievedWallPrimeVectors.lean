import ImbalancedChen.P5OriginalJointPresievedWallBetaMass
import ImbalancedChen.P5OriginalJointPresievedMovingStrip
import ImbalancedChen.ActualPrimeBoxMass

/-! F086 V4: the projected rough wall carrier is still a genuine arithmetic
prime carrier. The small beta coordinate no longer appears in the wall
mass. Both original prime words and their positive log floor are retained.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen.Certificates.PairedV2
open U11Integral U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalPresievedRoughRank OriginalPresievedRoughPrimeSlots
open All16PhysicalOwnerDiscrepancy All16ActualInnerWallReconstruction
open All16MarkedCommonFineSource All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve

def wallPrimeFloor (rho : ℝ) : ℝ := min rho (417/5000)

theorem wallPrimeFloor_pos {rho : ℝ} (hrho : 0<rho) :
    0 < wallPrimeFloor rho := lt_min hrho (by norm_num)

theorem wallPrimeFloor_lt_one (rho : ℝ) : wallPrimeFloor rho < 1 :=
  (min_le_right _ _).trans_lt (by norm_num)

/-- The original full marked word and its actual canonical rough word
are in the common positive-floor prime boxes. Their product totients
are the actual rough projected weight, with NO extra factorial. -/
theorem roughWallCarrier_actual_vectors {n N m Q : ℕ}
    {eta : ℚ} {nu epsilon : ℝ} {z : RoughWallMark}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hz : z ∈ roughWallCarrier (rankBound nu epsilon) n N m Q eta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion) :
    ∃ r : ℕ, r ≤ rankBound nu epsilon ∧
      r = z.2.primeFactors.card ∧
      ∃ u : Fin r → ℕ,
        List.ofFn u = rowSlots n N eta ((N:ℝ)^(nu*epsilon^2)) z.1 z.2 ∧
        (List.ofFn u).prod = z.2 ∧
        StrictAnti u ∧
        slots z.1 ∈ actualPrimeBoxTuples N
          (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) ∧
        u ∈ actualPrimeBoxTuples N
          (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) ∧
        roughWallWeight z =
          (∏ i : Fin 4,1/((slots z.1 i:ℝ)-1)) *
            (∏ i : Fin r,1/((u i:ℝ)-1)) ∧
        let c := U1011OriginalFifteenNativeGridCells.owner n (coordinates N z.1)
        let v := coordinates N z.1
        let x := actualPrimeTupleLog N u
        prefixWall m v ∨ ownerWall n m c v ∨
        wallReserve r 0 1 (cellEll n eta c) m x ∨
        (∃ i, |x i - nu*epsilon^2| ≤ wallWidth m) ∨
        (∃ i, |x i - cellZeta n eta c| ≤ wallWidth m) ∨
        (∃ i, |v i - cellZeta n eta c| ≤ wallWidth m) := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  have haR := (Finset.mem_filter.mp ha).1
  have hnz := (Finset.mem_filter.mp ha).2.2
  have haP := (Finset.mem_filter.mp haR).1
  obtain ⟨ht,hed⟩ := Finset.mem_sigma.mp haP
  obtain ⟨hes,hd⟩ := Finset.mem_product.mp hed
  have hj := (Finset.mem_filter.mp ht).1
  obtain ⟨r,hr,u,hslots,hwall⟩ :=
    active_adopted_remainder_on_wall hN heta hnu he heBudget haR hnz
  have hlen : r = a.2.2.primeFactors.card := by
    calc
      r = (List.ofFn u).length := by simp
      _ = (rowSlots n N eta ((N:ℝ)^(nu*epsilon^2)) a.1 a.2.2).length := by rw [hslots]
      _ = a.2.2.primeFactors.card := by
        simpa [rowSlots] using canonicalSlots_length hd
  have hprod : (List.ofFn u).prod = a.2.2 := by
    rw [hslots]
    exact canonicalSlots_prod hd
  have huAnti : StrictAnti u := by
    apply List.pairwise_ofFn.mp
    rw [hslots]
    exact canonicalSlots_descending _ _ _ _ _
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hZ := (parameters_on_joint_row hN heta hnu he heBudget ht).2.1
  have hZN : U1011OriginalSixteenJointNearCapCompiler.Z n N eta a.1 ≤
      (N:ℝ)^(59/250:ℝ) := hZ
  have hmarkedBox : slots a.1 ∈ actualPrimeBoxTuples N
      (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) := by
    apply mem_actualPrimeBoxTuples_iff.mpr
    intro i
    have hp := mem_chenAdditivePrimeCarrier.mp (slots_carrier hj i)
    have hb := U1011OriginalFifteenJointNativeRows.joint_coordinates_cube hN hj
    have hi := mem_logPrimeBox.mp hb i
    have hlo : wallPrimeFloor (nu*epsilon^2) ≤ coordinates N a.1 i :=
      (min_le_right _ _).trans hi.1
    have hhi : coordinates N a.1 i < (59/250:ℝ) := hi.2
    have hpow := actualPrimeTupleLog_rpow hN (slots a.1) (slots_pos hj) i
    refine ⟨hp.2.1,hp.2.1.coprime_iff_not_dvd.mp hp.2.2,?_,?_⟩
    · rw [← hpow]
      exact Real.rpow_le_rpow_of_exponent_le hn.le hlo
    · calc
        (slots a.1 i:ℝ) = (N:ℝ)^coordinates N a.1 i := hpow.symm
        _ < (N:ℝ)^(59/250:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn hhi
  have hroughBox : u ∈ actualPrimeBoxTuples N
      (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) := by
    apply mem_actualPrimeBoxTuples_iff.mpr
    intro i
    have hm : u i ∈ rowSlots n N eta ((N:ℝ)^(nu*epsilon^2)) a.1 a.2.2 := by
      rw [← huWord]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have hp := canonicalSlots_prime_data hm
    refine ⟨hp.1,hp.2.1,?_,?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hn.le (min_le_left _ _)).trans hp.2.2.1
    · calc
        (u i:ℝ) < U1011OriginalSixteenJointNearCapCompiler.Z n N eta a.1 := hp.2.2.2
        _ ≤ (N:ℝ)^(59/250:ℝ) := hZN
  have hpTot := actualPrimeBoxTuple_reciprocalTotient hmarkedBox
    (slots_strictAnti hj).injective
  have huTot := actualPrimeBoxTuple_reciprocalTotient hroughBox huAnti.injective
  rw [← List.prod_ofFn, hprod] at huTot
  refine ⟨r,hr,hlen,u,hslots,hprod,huAnti,hmarkedBox,hroughBox,?_,?_⟩
  · change 1/(Nat.totient (fullPrefix a.1):ℝ)*(1/(Nat.totient a.2.2:ℝ)) = _
    rw [fullPrefix,hpTot,huTot]
  · exact hwall

/-- A marked vector and a residual product identify the projected source.
It is safe to use the same tuple once per geometric wall, and sum wall
majorants even when different walls overlap. -/
theorem roughWallMark_eq_of_words {r : ℕ} {z z' : RoughWallMark}
    {u u' : Fin r → ℕ}
    (hp : slots z.1 = slots z'.1) (hu : u = u')
    (hd : (List.ofFn u).prod = z.2)
    (hd' : (List.ofFn u').prod = z'.2) : z = z' := by
  apply Prod.ext
  · have h := congrArg pack hp
    simpa only [pack_slots] using h
  · rw [← hd,← hd',hu]

#print axioms roughWallCarrier_actual_vectors
#print axioms roughWallMark_eq_of_words
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
