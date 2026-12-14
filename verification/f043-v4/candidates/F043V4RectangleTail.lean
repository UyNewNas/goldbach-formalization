import ImbalancedChen.F043V4ComplementCount
import ImbalancedChen.P5OriginalJointPresievedArithmeticSupport

/-!
F043.11.rev1. SOURCE CANDIDATE.
Tail payment for the SAME full right-closed rectangle and blockScales
used by the live medium atom.  In particular the unit has scale 1,
not the historical native tail's scale 1/2.  Use the actual common-beta
physical coefficient, not native all-prime sigma.  The exact product N
row is paid separately via the frozen subunit support exponent.
-/
namespace ImbalancedChen.P5Z.F043V4RectangleTail
noncomputable section
open Classical MeasureTheory
open scoped BigOperators
open ImbalancedChen
open ActualCompleteModulusFourierTail CompleteProductTailDivisorBudgets
open ActualHBPostModulusLogCutoff ActualAllRankOccurrenceFourierBridge
open ActualEuclideanPhysicalFourier AllRankMixedOperatorBudget
open AdmissibleAllRankIntegerGeometricFamily
open OrderedFactorTupleRectangleReindex
open HBRightClosedDyadicRoles (Block)
open P4BUpperPairOrderedRowGeometry (blockScales blockScales_pos)
open F043V4AtlasRowDictionary (rectangle_chart_integer)
open ActualRoughHeathBrownWords (Role)
open ImbalancedChen.PrimeProducts.MellinInsertion20261028
open OriginalJointPresievedCompiler OriginalJointPresievedArithmeticSupport
open OriginalCommonBetaActualParameters

def rectTail {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (S : Finset (Fin t → ℕ)) (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
    (Q : Finset ℕ) (rho : ℕ → ℂ) (H : ℝ) : ℂ :=
  exactDiscrepancy S Q rho completeProduct N
    (fun y => hbSlots Z ys rs y * (integerChartWeight F N k own R trim y:ℂ)) -
  exactDiscrepancy S Q rho completeProduct N
    (fun y => hbSlots Z ys rs y *
      truncatedPhysical t (actualEuclideanChart F N k own (blockScales bs) R trim) H
        (WithLp.toLp 2 (logOccurrence (blockScales bs) y)))

/-- The original post-modulus tail bound, with the proven unit-safe
plateau in place of strict lower endpoint hypotheses. -/
theorem rectangle_tail_mass_bound {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (S : Finset (Fin t → ℕ)) (hS : S⊆rectangle bs)
    (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
    (Q : Finset ℕ) (rho : ℕ → ℂ) (J : ℕ) (Cρ : ℝ) (hρ : 0≤Cρ)
    (hrho : ∀ q∈effectiveModuli Q,‖rho q‖≤Cρ*tau q^J)
    (H : ℝ) (hH : 0<H) :
    ‖rectTail F N k own R trim bs S Z ys rs Q rho H‖ ≤
      ((t:ℝ)*mixedD t (actualEuclideanChart F N k own (blockScales bs) R trim)/H)*
      fullTailMass S (hbSlots Z ys rs) completeProduct Q rho N J Cρ := by
  unfold rectTail
  apply discrepancy_tail_le S (hbSlots Z ys rs) completeProduct Q rho N J Cρ _
    hρ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mixedD_nonneg t _)) hH.le) hrho
  intro y hy
  rw [←rectangle_chart_integer F N k own R trim bs y (hS hy)]
  exact actual_uniform_truncation_error t _
    (actualEuclideanChart_smooth F N k own (blockScales bs) R trim)
    (actualEuclideanChart_compact F N k own (blockScales bs) R trim) H hH _

/-- Effective support deletes only coefficients that are identically
zero as arithmetic functions.  The original displayed jointSupport
can contain zero coefficients outside the physical support cap. -/
def activeQ (n N : ℕ) (eta : ℚ) (w B : ℝ) (E : ℕ×ℕ → Prop) : Finset ℕ :=
  (jointSupport n N eta w E).filter (fun q => jointPresievedSigma n N eta w B E q≠0)

def jointRho (n N : ℕ) (eta : ℚ) (w B : ℝ) (E : ℕ×ℕ → Prop) (q : ℕ) : ℂ :=
  (jointPresievedSigma n N eta w B E q:ℂ)

theorem joint_discrepancy_activeQ {ι : Type*} (S : Finset ι)
    (n N : ℕ) (eta : ℚ) (w B : ℝ) (E : ℕ×ℕ → Prop)
    (P : ι → ℕ) (a : ι → ℂ) :
    exactDiscrepancy S (jointSupport n N eta w E) (jointRho n N eta w B E) P N a =
      exactDiscrepancy S (activeQ n N eta w B E) (jointRho n N eta w B E) P N a := by
  unfold exactDiscrepancy functional
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hnot
  have hz : jointPresievedSigma n N eta w B E q=0 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨hq,hn⟩)
  simp [jointRho,hz]

/-- Derive the actual nonzero common-beta support and one-bound.
No transfer of the historical all-prime native sigma licence. -/
theorem active_joint_profile {n N : ℕ} {eta : ℚ} {nu0 epsilon : ℝ}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu0) (he : 0<epsilon)
    (heb : epsilon<epsilonBudget n eta nu0) (E : ℕ×ℕ → Prop) :
    let w := (N:ℝ)^(nu0*epsilon^2)
    let B := (N:ℝ)^(nu0*epsilon)
    let Q := activeQ n N eta w B E
    let D := ⌊(N:ℝ)^(153/256:ℝ)⌋₊
    1≤D ∧ (D:ℝ)≤(N:ℝ)^(153/256:ℝ) ∧ (D:ℝ)≤N ∧
      effectiveModuli Q⊆Finset.Icc 1 D ∧
      (∀ q∈effectiveModuli Q,Squarefree q) ∧
      (∀ q∈effectiveModuli Q,‖jointRho n N eta w B E q‖≤1) := by
  dsimp only
  have hn : (1:ℝ)≤N := by exact_mod_cast hN.le
  have hpow : 0≤(N:ℝ)^(153/256:ℝ) := by positivity
  have hf := Nat.floor_le hpow
  have hD : (⌊(N:ℝ)^(153/256:ℝ)⌋₊:ℝ)≤N :=
    hf.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (153/256:ℝ)≤1))
  have hp (q : ℕ) (hq : q∈effectiveModuli
      (activeQ n N eta ((N:ℝ)^(nu0*epsilon^2)) ((N:ℝ)^(nu0*epsilon) ) E)) :=
    actual_joint_arithmetic_support hN heta hnu he heb E
      (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  refine ⟨(Nat.le_floor_iff hpow).mpr (by
    simpa using Real.one_le_rpow hn (by norm_num : (0:ℝ)≤153/256)),hf,hD,?_,?_,?_⟩
  · intro q hq
    exact Finset.mem_Icc.mpr ⟨(hp q hq).1,
      (Nat.le_floor_iff hpow).mpr (hp q hq).2.2.2.2.le⟩
  · intro q hq
    exact (hp q hq).2.1
  · intro q hq
    simpa only [jointRho,Complex.norm_real,Real.norm_eq_abs] using (hp q hq).2.2.2.1

/-- One actual mixed-moment payment with all three components retained:
nonzero distance, exact product N, and reciprocal totient. -/
theorem rectangle_tail_paid {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (S : Finset (Fin t → ℕ)) (hS : S⊆rectangle bs)
    (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
    (Q : Finset ℕ) (rho : ℕ → ℂ) (D J : ℕ) (Cρ CD X : ℝ)
    (hρ : 0≤Cρ) (hCD : 0≤CD) (hX : 1≤X) (hN : 0<N) (hNX : (N:ℝ)≤X)
    (hD : 1≤D) (hDX : (D:ℝ)≤6*X)
    (hQ : effectiveModuli Q⊆Finset.Icc 1 D)
    (hsq : ∀ q∈effectiveModuli Q,Squarefree q)
    (hrho : ∀ q∈effectiveModuli Q,‖rho q‖≤Cρ*tau q^J)
    (hprod : ∀ y∈S,(completeProduct y:ℝ)≤6*X)
    (accuracy E : ℕ)
    (hder : mixedD t (actualEuclideanChart F N k own (blockScales bs) R trim)≤
      CD*logScale X^E) :
    ‖rectTail F N k own R trim bs S Z ys rs Q rho
      (selectedCutoff X accuracy E (paymentExponent t J))‖≤
      (t:ℝ)*CD*Cρ*(massConstant J*X+(D:ℝ)*tau N^t)/logScale X^(accuracy+3) := by
  let H := selectedCutoff X accuracy E (paymentExponent t J)
  have hH : 0<H := zero_lt_one.trans_le (selectedCutoff_one_le hX _ _ _)
  have hmass := actual_hb_mass_polylog S Z ys rs hX N D J hN hNX hD hDX
    (fun y hy => ⟨fun a => owns_pos ((mem_rectangle bs y).mp (hS hy) a),hprod y hy⟩)
    Q rho hQ hsq Cρ hρ hrho
  have herr := rectangle_tail_mass_bound F N k own R trim bs S hS Z ys rs
    Q rho J Cρ hρ hrho H hH
  have hδ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hder (Nat.cast_nonneg t)) hH.le
  have hmass0 : 0≤fullTailMass S (hbSlots Z ys rs) completeProduct Q rho N J Cρ := by
    unfold fullTailMass nonzeroMoment fibreMass tupleMass rhoMass rhoMeanMass
    positivity
  apply herr.trans
  calc
    _ ≤ ((t:ℝ)*(CD*logScale X^E)/H)*
        (Cρ*(massConstant J*X+(D:ℝ)*tau N^t)*logScale X^paymentExponent t J) :=
      mul_le_mul hδ hmass hmass0 (by positivity)
    _ = (Cρ*(massConstant J*X+(D:ℝ)*tau N^t))*
        (((t:ℝ)*CD*logScale X^E/H)*logScale X^paymentExponent t J) := by ring
    _ = _ := by dsimp only [H]; rw [selected_cutoff_payment hX]; ring

#print axioms rectangle_tail_mass_bound
#print axioms joint_discrepancy_activeQ
#print axioms active_joint_profile
#print axioms rectangle_tail_paid
end
end ImbalancedChen.P5Z.F043V4RectangleTail
