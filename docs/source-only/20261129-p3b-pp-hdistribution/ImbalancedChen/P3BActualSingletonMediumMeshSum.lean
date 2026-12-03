import ImbalancedChen.P3BAll16WholeCellPartition
import ImbalancedChen.P3BActualSingletonAll16Medium

/-! The certified-cell term of F043 on a logarithmic fine mesh.
The local ALL16 Medium return pays the entire number of original cells. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset MeasureTheory Part3
open scoped BigOperators Topology
open HBRightClosedDyadicRoles ActualRoughHeathBrownWords ActualHBDyadicOccurrenceFamily
open ActualHBMediumBranchPartition
open All16MarkedCommonFineSource All16MarkedFineScalarBudget All16ComputedWholeWordAssignment
open U1011OriginalFifteenMediumNumericGates OriginalCommonBetaActualParameters
open Part3.M001.F041Drappeau20261203 P3BActualSmoothFourierInsertion
open private mem_certifiedWholeKeys from ImbalancedChen.P3BAll16WholeCellPartition
set_option autoImplicit false

private theorem certified_count (n m R : ℕ) (eta : ℚ) (omega : ℝ) (M : Set (ℝ × ℝ)) :
    (certifiedWholeKeys n m R eta omega M).card ≤ (R+1)*(n+1)^4*(m+1)^(4+R) := by
  rw [certifiedWholeKeys, Finset.card_sigma]
  calc
    _ ≤ ∑ r ∈ range (R+1), (n+1)^4*(m+1)^(4+R) := by
      apply sum_le_sum
      intro r hr
      have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
      apply (card_filter_le _ _).trans
      simp only [card_univ,Key,CoarseGrid,U1011OriginalFifteenNativeGridCells.Grid,
        PresievedRoughGateMeshReserve.Grid,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) hr'))
    _ = _ := by simp [mul_assoc]

/-- The whole-cell Medium contribution at an original chart and HB order
has arbitrary log accuracy even when the fine mesh grows as log^J. The
summands are the same signed original cell moduli occurring in the
physical partition, with no restriction on the original ALL16 policy. -/
theorem eventually_actual_singleton_medium_whole_mesh_polylog_log_saving
    (n R K J freqPower : ℕ) (hK : 2 ≤ K) (hMesh : 0 < J) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {trim kap : ℝ} (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta/200)
    (htrim : 0 < trim) (hreserve : trim < kap/(4*(1+kap)))
    (J₀ : ℕ) (hJ₀ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120))))) :
    ∀ P : ℝ, 0 < P → ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (j : ℕ) (o : Fin 3) (row : List Block) (p : Fin 1 → Fin (N+1)) (τ : ℝ) (position : ℕ),
      |τ| ≤ 2*Real.pi*(1+Real.log (N : ℝ)^freqPower) →
      jointSingletonChartWeight 3 N trim j p ≠ 0 →
      let X := (2 : ℝ)^j
      let z := singletonChartRoughness K j
      let y := (2*X)^(1/3 : ℝ)
      blockCoefficient z y o.val (p 0).val row ≠ 0 →
      firstMedium (originalLower X (zeta n eta)) (originalUpper X (zeta n eta)) row = some position →
      ∀ M : Set (ℝ × ℝ),
      let m := ⌈Real.log (N : ℝ)^J⌉₊
      let omega := nu*eps^2
      let rho := jointPresievedSigma n N eta ((N : ℝ)^omega) ((N : ℝ)^(nu*eps)) (nativeMask M N)
      ‖∑ key ∈ certifiedWholeKeys n m R eta omega M,
        finiteProductSignedError (Icc 1 (64*N)) (rankedWholeModuli N eta omega key) N
          (fun q => (rho q : ℂ)) (singletonRetainedMass z y τ o row)‖ ≤
      ‖orderScalar o * (P3BActualNormalizedOccurrences.occurrenceScalarProduct (roles o.val) row : ℂ)‖ *
        (D*N/Real.log (N : ℝ)^P) := by
  intro P hP
  let A := P+(J*(4+R) : ℕ)
  obtain ⟨B,hB,N₀,m₀,hLocal⟩ := exists_actual_joint_singleton_all16_medium_polylog_log_saving
    n R K freqPower hK eta heta hnu heps he hkap hsmall htrim hreserve
    J₀ hJ₀ t khol RM RH lambda RE hClassical A (by dsimp [A]; positivity)
  let C := (R+1 : ℝ)*(n+1)^4*3^(4+R)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C*B,by positivity,?_⟩
  have hLarge : ∀ᶠ N : ℕ in atTop, (m₀ : ℝ)+1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop N₀,hLarge] with N hN hL
  intro j o row p τ position hτ ht X z y hOcc hFirst M m omega rho
  let L := Real.log (N : ℝ)
  let scale := ‖orderScalar o * (P3BActualNormalizedOccurrences.occurrenceScalarProduct (roles o.val) row : ℂ)‖
  let keys := certifiedWholeKeys n m R eta omega M
  have hL₁ : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hLJ : L ≤ L^J := by
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ J by omega)
  have hm₀ : m₀ ≤ m := Nat.cast_le.mp ((show (m₀ : ℝ) ≤ L by dsimp [L]; linarith).trans
    (hLJ.trans (Nat.le_ceil _)))
  have hLpJ : 1 ≤ L^J := one_le_pow₀ hL₁
  have hm : (m : ℝ)+1 ≤ 3*L^J := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ L^J)
    change (m : ℝ) < L^J+1 at h
    linarith only [h,hLpJ]
  have hcount : (keys.card : ℝ) ≤ C*L^(J*(4+R)) := by
    have hh := certified_count n m R eta omega M
    calc
      _ ≤ (R+1 : ℝ)*(n+1)^4*((m : ℝ)+1)^(4+R) := by exact_mod_cast hh
      _ ≤ (R+1 : ℝ)*(n+1)^4*(3*L^J)^(4+R) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
      _ = _ := by dsimp [C]; rw [mul_pow, ←pow_mul]; ring
  have hTerm (key : RankedWholeKey n m) (hk : key ∈ keys) :
      ‖finiteProductSignedError (Icc 1 (64*N)) (rankedWholeModuli N eta omega key) N
        (fun q => (rho q : ℂ)) (singletonRetainedMass z y τ o row)‖ ≤
        scale*(B*N/L^A) := by
    obtain ⟨hR,hCell⟩ := (mem_certifiedWholeKeys.mp hk)
    exact hLocal N j o row p τ position hN hτ ht hOcc hFirst hm₀ hR key.2 hCell
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ key ∈ keys, scale*(B*N/L^A) := sum_le_sum hTerm
    _ = (keys.card : ℝ)*(scale*(B*N/L^A)) := by simp
    _ ≤ (C*L^(J*(4+R)))*(scale*(B*N/L^A)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = scale*(C*B*N/L^P) := by
      dsimp [A]
      rw [Real.rpow_add hLp,Real.rpow_natCast]
      field_simp
    _ = _ := rfl

theorem eventually_actual_singleton_medium_whole_mesh_log_saving
    (n R K J : ℕ) (hK : 2 ≤ K) (hMesh : 0 < J) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {trim kap : ℝ} (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta/200)
    (htrim : 0 < trim) (hreserve : trim < kap/(4*(1+kap)))
    (J₀ : ℕ) (hJ₀ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120))))) :
    ∀ P : ℝ, 0 < P → ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (j : ℕ) (o : Fin 3) (row : List Block) (p : Fin 1 → Fin (N+1)) (τ : ℝ) (position : ℕ),
      |τ| ≤ 2*Real.pi*(1+Real.log (N : ℝ)) →
      jointSingletonChartWeight 3 N trim j p ≠ 0 →
      let X := (2 : ℝ)^j
      let z := singletonChartRoughness K j
      let y := (2*X)^(1/3 : ℝ)
      blockCoefficient z y o.val (p 0).val row ≠ 0 →
      firstMedium (originalLower X (zeta n eta)) (originalUpper X (zeta n eta)) row = some position →
      ∀ M : Set (ℝ × ℝ),
      let m := ⌈Real.log (N : ℝ)^J⌉₊
      let omega := nu*eps^2
      let rho := jointPresievedSigma n N eta ((N : ℝ)^omega) ((N : ℝ)^(nu*eps)) (nativeMask M N)
      ‖∑ key ∈ certifiedWholeKeys n m R eta omega M,
        finiteProductSignedError (Icc 1 (64*N)) (rankedWholeModuli N eta omega key) N
          (fun q => (rho q : ℂ)) (singletonRetainedMass z y τ o row)‖ ≤
      ‖orderScalar o * (P3BActualNormalizedOccurrences.occurrenceScalarProduct (roles o.val) row : ℂ)‖ *
        (D*N/Real.log (N : ℝ)^P) := by
  simpa only [pow_one] using eventually_actual_singleton_medium_whole_mesh_polylog_log_saving n R K J 1 hK hMesh eta heta hnu heps he
    hkap hsmall htrim hreserve J₀ hJ₀ t khol RM RH lambda RE hClassical

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
