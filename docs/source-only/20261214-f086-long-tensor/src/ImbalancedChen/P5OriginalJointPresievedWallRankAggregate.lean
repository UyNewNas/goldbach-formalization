import ImbalancedChen.P5OriginalJointPresievedWallFamilies
import ImbalancedChen.P5OriginalJointPresievedProductWallMass

/-!
F086 V4. Actual rankwise wall mass using the ORIGINAL [0,1] fine mesh.
The positive prime-box floor is an arithmetic restriction, not the
fine mesh interval. We never enumerate all functions Fin r → Nat by
Finset.univ (that type is infinite for r>0). Each rank is a filter of
the actual finite projected carrier. SOURCE ONLY / UNCOMPILED.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open scoped Classical BigOperators
open Set
open ImbalancedChen.Certificates.PairedV2
open U11Integral U1011OriginalSixteenArithmeticProducts
open OriginalCommonBetaActualParameters OriginalPresievedRoughRank
open OriginalPresievedRoughPrimeSlots All16MarkedCommonFineSource
open All16MarkedCommonFineAssembly PresievedRoughGateMeshReserve

def actualWallBox (N k : ℕ) (rho : ℝ) : Finset (Fin k → ℕ) :=
  actualPrimeBoxTuples N (fun _ => wallPrimeFloor rho) (fun _ => (59/250:ℝ))

def actualWallBoxMass (N k : ℕ) (rho : ℝ) : ℝ :=
  actualPrimeBoxMass N (fun _ : Fin k => wallPrimeFloor rho) (fun _ => (59/250:ℝ))

def actualWordWeight {k : ℕ} (p : Fin k → ℕ) : ℝ :=
  ∏ i, 1/((p i:ℝ)-1)

def markWallPred (n N m : ℕ) (eta : ℚ) (p : Fin 4 → ℕ) : Prop :=
  actualPrimeTupleLog N p ∈ primeAffineWallStrip (markWallLinear n)
    (markWallHeight n eta) (2*wallWidth m)

def roughWallPred (r n N m : ℕ) (eta : ℚ) (rho : ℝ) (p : Fin r → ℕ) : Prop :=
  actualPrimeTupleLog N p ∈ primeAffineWallStrip (roughWallLinear r n)
    (roughWallHeight r n eta rho)
    ((2+∑ g : GateSlot r, ‖row g‖)*wallWidth m)

def markedStripMass (n N m : ℕ) (eta : ℚ) (rho : ℝ) : ℝ :=
  actualPrimeAffineWallStripMass N (fun _ : Fin 4 => wallPrimeFloor rho)
    (fun _ => (59/250:ℝ)) (markWallLinear n) (markWallHeight n eta) (2*wallWidth m)

def residualStripMass (r n N m : ℕ) (eta : ℚ) (rho : ℝ) : ℝ :=
  actualPrimeAffineWallStripMass N (fun _ : Fin r => wallPrimeFloor rho)
    (fun _ => (59/250:ℝ)) (roughWallLinear r n) (roughWallHeight r n eta rho)
    ((2+∑ g : GateSlot r, ‖row g‖)*wallWidth m)

/-- Fix the actual residual rank before choosing its canonical vector.
All widths are exactly those supplied by rejected_wholeCell_wall_union. -/
theorem actual_wall_rank_witness
    {n N m Q r : ℕ} {eta : ℚ} {nu epsilon : ℝ} {z : RoughWallMark}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hbudget : epsilon < epsilonBudget n eta nu)
    (hz : z ∈ roughWallCarrier (rankBound nu epsilon) n N m Q eta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion)
    (hrank : z.2.primeFactors.card = r) :
    ∃ u : Fin r → ℕ,
      (List.ofFn u).prod = z.2 ∧
      slots z.1 ∈ actualWallBox N 4 (nu*epsilon^2) ∧
      u ∈ actualWallBox N r (nu*epsilon^2) ∧
      roughWallWeight z = actualWordWeight (slots z.1)*actualWordWeight u ∧
      (markWallPred n N m eta (slots z.1) ∨
        roughWallPred r n N m eta (nu*epsilon^2) u) := by
  obtain ⟨s,hs,hsrank,u,hword,hprod,hanti,hp,hu,hw,hwall⟩ :=
    roughWallCarrier_actual_vectors hN heta hnu he hbudget hz
  have hsr : s = r := hsrank.trans hrank
  subst s
  refine ⟨u,hprod,hp,hu,hw,?_⟩
  rcases hwall with hpref | howner | hgate | hlo | hhi | hzeta
  · exact Or.inl (prefixWall_mem_affineStrip eta hpref)
  · exact Or.inl (ownerWall_mem_affineStrip eta howner)
  · obtain ⟨g,hg,hgd⟩ := hgate
    exact Or.inr (roughGate_mem_affineStrip hg hgd)
  · obtain ⟨i,hi⟩ := hlo
    exact Or.inr (roughLower_mem_affineStrip hi)
  · obtain ⟨i,hi⟩ := hhi
    exact Or.inr (roughUpper_mem_affineStrip hi)
  · obtain ⟨i,hi⟩ := hzeta
    exact Or.inl (markedZeta_mem_affineStrip hi)

/-- No factorial and no multiplicity from other ranks: restrict the
source to one rank, and choose its literal arithmetic prime words. -/
theorem actual_wall_rank_mass_le
    {n N m Q r : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hbudget : epsilon < epsilonBudget n eta nu) :
    (∑ z ∈ (roughWallCarrier (rankBound nu epsilon) n N m Q eta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion).filter
      (fun z => z.2.primeFactors.card = r), roughWallWeight z) ≤
    markedStripMass n N m eta (nu*epsilon^2)*actualWallBoxMass N r (nu*epsilon^2) +
    actualWallBoxMass N 4 (nu*epsilon^2)*residualStripMass r n N m eta (nu*epsilon^2) := by
  classical
  let S := (roughWallCarrier (rankBound nu epsilon) n N m Q eta
    (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion).filter
    (fun z => z.2.primeFactors.card = r)
  have hex (z : {z // z ∈ S}) := actual_wall_rank_witness
    hN heta hnu he hbudget (Finset.mem_filter.mp z.property).1
      (Finset.mem_filter.mp z.property).2
  let f : {z // z ∈ S} → (Fin 4 → ℕ) := fun z => slots z.val.1
  let g : {z // z ∈ S} → (Fin r → ℕ) := fun z => Classical.choose (hex z)
  have hgSpec (z : {z // z ∈ S}) := Classical.choose_spec (hex z)
  have hinj : Set.InjOn (fun z => (f z,g z)) (S.attach : Set {z // z ∈ S}) := by
    intro z hz z' hz' hh
    apply Subtype.ext
    exact roughWallMark_eq_of_words (congrArg Prod.fst hh) (congrArg Prod.snd hh)
      (hgSpec z).1 (hgSpec z').1
  have hf : ∀ z ∈ S.attach, f z ∈ actualWallBox N 4 (nu*epsilon^2) :=
    fun z _ => (hgSpec z).2.1
  have hg : ∀ z ∈ S.attach, g z ∈ actualWallBox N r (nu*epsilon^2) :=
    fun z _ => (hgSpec z).2.2.1
  have hcover : ∀ z ∈ S.attach,
      markWallPred n N m eta (f z) ∨ roughWallPred r n N m eta (nu*epsilon^2) (g z) :=
    fun z _ => (hgSpec z).2.2.2.2
  have hsum := sum_product_wall_cover_le
    (actualWallBox N 4 (nu*epsilon^2)) (actualWallBox N r (nu*epsilon^2))
    S.attach f g actualWordWeight actualWordWeight (markWallPred n N m eta)
    (roughWallPred r n N m eta (nu*epsilon^2)) hinj hf hg hcover
    (fun p hp => actualPrimeBoxWeight_nonneg hp)
    (fun p hp => actualPrimeBoxWeight_nonneg hp)
  change (∑ z ∈ S, roughWallWeight z) ≤ _
  calc
    _ = ∑ z ∈ S.attach, actualWordWeight (f z)*actualWordWeight (g z) := by
      calc
        _ = ∑ z ∈ S.attach, roughWallWeight z.val := (Finset.sum_attach S roughWallWeight).symm
        _ = _ := Finset.sum_congr rfl (fun z _ => (hgSpec z).2.2.2.1)
    _ ≤ _ := by
      simpa only [actualWallBox,actualWordWeight,markWallPred,roughWallPred,
        markedStripMass,residualStripMass,actualWallBoxMass,
        actualPrimeAffineWallStripMass,actualPrimeBoxMass] using hsum

/-- The rank partition is an exact finite identity. The upper rank is
derived from the actual prime word, not from a surrogate vector bank. -/
theorem actual_rough_wall_mass_le_rank_sum
    {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hbudget : epsilon < epsilonBudget n eta nu) :
    roughWallMass (rankBound nu epsilon) n N m Q eta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion ≤
    ∑ r ∈ Finset.range (rankBound nu epsilon+1),
      (markedStripMass n N m eta (nu*epsilon^2)*actualWallBoxMass N r (nu*epsilon^2) +
        actualWallBoxMass N 4 (nu*epsilon^2)*residualStripMass r n N m eta (nu*epsilon^2)) := by
  classical
  let S := roughWallCarrier (rankBound nu epsilon) n N m Q eta
    (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion
  let T := Finset.range (rankBound nu epsilon+1)
  have hmaps : ∀ z ∈ S, z.2.primeFactors.card ∈ T := by
    intro z hz
    obtain ⟨r,hr,hrank,_⟩ := roughWallCarrier_actual_vectors hN heta hnu he hbudget hz
    exact Finset.mem_range.mpr (by omega)
  have hpart : (∑ z ∈ S, roughWallWeight z) =
      ∑ r ∈ T, ∑ z ∈ S.filter (fun z => z.2.primeFactors.card = r), roughWallWeight z := by
    symm
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_eq_single_of_mem (z.2.primeFactors.card) (hmaps z hz)]
    · simp
    · intro r hr hne
      simp [Ne.symm hne]
  change (∑ z ∈ S, roughWallWeight z) ≤ _
  rw [hpart]
  apply Finset.sum_le_sum
  intro r hr
  exact actual_wall_rank_mass_le hN heta hnu he hbudget

#print axioms actual_wall_rank_witness
#print axioms actual_wall_rank_mass_le
#print axioms actual_rough_wall_mass_le_rank_sum
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
