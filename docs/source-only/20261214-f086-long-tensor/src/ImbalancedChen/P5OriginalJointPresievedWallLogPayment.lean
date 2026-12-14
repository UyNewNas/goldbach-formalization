import ImbalancedChen.P5OriginalJointPresievedWallRankAggregate
import ImbalancedChen.P5OriginalJointPresievedQuantitativeStripUnion
import ImbalancedChen.BoundaryLogMesh

/-!
Actual F086 wall payment at the literal unit fine-mesh width.
The result is uniform in all fine meshes satisfying h<=log^-4 and in
the long-modulus cutoff Q. This does NOT supply F043 uniformity in a
growing WholeCell bank. SOURCE ONLY / UNCOMPILED.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set
open ImbalancedChen.Certificates.PairedV2
open OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalPresievedRoughRank
open U1011OriginalSixteenArithmeticProducts
open PresievedRoughGateMeshReserve OriginalJointPresievedMovingStrip

theorem exists_wallBoxMass_bound (k : ℕ) (rho : ℝ) (hrho : 0<rho) :
    ∃ M : ℝ, 0<M ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0≤N →
      actualWallBoxMass N k rho ≤ M := by
  have ha := wallPrimeFloor_pos hrho
  have hab : wallPrimeFloor rho < (59/250:ℝ) :=
    (min_le_right _ _).trans_lt (by norm_num)
  let x : ℝ := ∏ i : Fin k, Real.log ((59/250:ℝ)/wallPrimeFloor rho)
  have ht := tendsto_actualPrimeBoxMass
    (fun _ : Fin k => wallPrimeFloor rho) (fun _ => (59/250:ℝ))
    (fun _ => ha) (fun _ => hab)
  have hx : x < |x|+1 := lt_of_le_of_lt (le_abs_self _) (by linarith)
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hx))
  exact ⟨|x|+1,by positivity,N0,fun N hN => (hN0 N hN).le⟩

/-- All the actual ranks and the two original word factors are paid with
one common threshold and a fixed constant. The only N-dependent
geometric input is the explicit upper bound on the literal mesh step. -/
theorem exists_actual_rough_wall_log_three
    (n : ℕ) (eta : ℚ) (nu epsilon : ℝ)
    (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hbudget : epsilon < epsilonBudget n eta nu) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ m Q : ℕ,
      wallWidth m ≤ 1/(Real.log (N:ℝ))^4 →
      roughWallMass (rankBound nu epsilon) n N m Q eta
        (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion ≤
          K/(Real.log (N:ℝ))^3 := by
  let rho := nu*epsilon^2
  let R := rankBound nu epsilon
  let T := Finset.range (R+1)
  have hrho : 0<rho := by positivity
  have ha := wallPrimeFloor_pos hrho
  have hab : wallPrimeFloor rho < (59/250:ℝ) :=
    (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨KM,hKM,NM,hNM,hmark⟩ :=
    exists_affineStripMass_log_three (wallPrimeFloor rho) (59/250) 2
      ha hab (by norm_num) (markWallLinear n) (markWallHeight n eta)
      (markWallLinear_ne_zero n eta)
  choose KR hKR NR hNR hrough using fun r : ℕ =>
    exists_affineStripMass_log_three (wallPrimeFloor rho) (59/250)
      (2+∑ g : GateSlot r, ‖row g‖)
      ha hab (by positivity) (roughWallLinear r n) (roughWallHeight r n eta rho)
      (roughWallLinear_ne_zero r n eta rho)
  obtain ⟨MM,hMM,TM,hboxM⟩ := exists_wallBoxMass_bound 4 rho hrho
  choose MR hMR TR hboxR using fun r : ℕ => exists_wallBoxMass_bound r rho hrho
  let K : ℝ := 1+∑ r ∈ T, (KM*MR r+MM*KR r)
  have hK : 0<K := by
    unfold K
    have hsum : 0≤∑ r ∈ T, (KM*MR r+MM*KR r) :=
      Finset.sum_nonneg fun r _ => add_nonneg (mul_nonneg hKM.le (hMR r).le)
        (mul_nonneg hMM.le (hKR r).le)
    linarith
  let N0 := max NM (max TM (max (T.sup NR) (T.sup TR)))
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N0, eventually_one_le_nat_log,
    eventually_gt_atTop (1:ℕ)] with N hN hL hN1
  intro m Q hm
  have hL0 : 0<Real.log (N:ℝ) := by linarith
  have hNmark : NM≤N := (le_max_left _ _).trans hN
  have hNboxM : TM≤N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNrank (r : ℕ) (hr : r∈T) : NR r≤N :=
    (Finset.le_sup (f := NR) hr).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hN))
  have hNboxR (r : ℕ) (hr : r∈T) : TR r≤N :=
    (Finset.le_sup (f := TR) hr).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hmarked : markedStripMass n N m eta rho ≤ KM/(Real.log (N:ℝ))^3 := by
    unfold markedStripMass
    exact hmark N hNmark _ (mul_nonneg (by norm_num) (wallWidth_nonneg m))
      (by simpa [mul_one_div] using mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2))
  have hresidual (r : ℕ) (hr : r∈T) :
      residualStripMass r n N m eta rho ≤ KR r/(Real.log (N:ℝ))^3 := by
    unfold residualStripMass
    apply hrough r N (hNrank r hr) _
    · positivity
    · simpa [mul_one_div] using mul_le_mul_of_nonneg_left hm
        (show 0≤2+∑ g : GateSlot r, ‖row g‖ by positivity)
  have hmarkNonneg : 0≤markedStripMass n N m eta rho := by
    unfold markedStripMass actualPrimeAffineWallStripMass
    exact Finset.sum_nonneg fun p hp => actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1
  have hresNonneg (r : ℕ) : 0≤residualStripMass r n N m eta rho := by
    unfold residualStripMass actualPrimeAffineWallStripMass
    exact Finset.sum_nonneg fun p hp => actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1
  have hboxNonneg (r : ℕ) : 0≤actualWallBoxMass N r rho :=
    actualPrimeBoxMass_nonneg N _ _
  have hsum := actual_rough_wall_mass_le_rank_sum (m := m) (Q := Q)
    hN1 heta hnu he hbudget
  calc
    _ ≤ ∑ r ∈ T, (markedStripMass n N m eta rho*actualWallBoxMass N r rho+
      actualWallBoxMass N 4 rho*residualStripMass r n N m eta rho) := hsum
    _ ≤ ∑ r ∈ T, (KM*MR r+MM*KR r)/(Real.log (N:ℝ))^3 := by
      apply Finset.sum_le_sum
      intro r hr
      have h1 := mul_le_mul hmarked (hboxR r N (hNboxR r hr))
        (hboxNonneg r) (by positivity : 0≤KM/(Real.log (N:ℝ))^3)
      have h2 := mul_le_mul (hboxM N hNboxM) (hresidual r hr)
        (hresNonneg r) hMM.le
      calc
        _ ≤ (KM/(Real.log (N:ℝ))^3)*MR r+MM*(KR r/(Real.log (N:ℝ))^3) :=
          add_le_add h1 h2
        _ = _ := by ring
    _ = (∑ r ∈ T, (KM*MR r+MM*KR r))/(Real.log (N:ℝ))^3 := by rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [K]; linarith) (by positivity)

/-- The actual common-beta budget has only ONE extra logarithm.
This is derived with the real level B=N^(nu*epsilon), not a new cap. -/
theorem commonBetaBudget_le_log {N : ℕ} {nu epsilon : ℝ}
    (hN : 1<N) (hL : 1≤Real.log (N:ℝ)) (hnu : 0<nu) (he : 0<epsilon) :
    4*(1+Real.log (max 1 (Nat.floor ((N:ℝ)^(nu*epsilon)):ℝ))) ≤
      4*(1+nu*epsilon)*Real.log (N:ℝ) := by
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  let B := (N:ℝ)^(nu*epsilon)
  have hB : 1≤B := Real.one_le_rpow hn.le (by positivity)
  have hf : (Nat.floor B:ℝ)≤B := Nat.floor_le (by linarith)
  have hmax : max 1 (Nat.floor B:ℝ)≤B := max_le hB hf
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
  have hlogB : Real.log B = nu*epsilon*Real.log (N:ℝ) := by
    unfold B
    rw [Real.log_rpow (zero_lt_one.trans hn)]
  rw [hlogB] at hlog
  nlinarith only [hlog,hL]

/-- Final arithmetic wall receiver for thin meshes. No estimate for the
certified WholeCell part is used here. The result is N/log^3, and the
root still requires uniform F043 on the complementary actual bank. -/
theorem exists_actual_long_wall_AP_log_three
    (n : ℕ) (eta : ℚ) (nu epsilon : ℝ)
    (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hbudget : epsilon < epsilonBudget n eta nu) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ m Q : ℕ,
      wallWidth m ≤ 1/(Real.log (N:ℝ))^4 →
      |∑ q ∈ remainderSupport (rankBound nu epsilon) n N m eta
        (nu*epsilon^2) FullMask.P1E0E1.pairRegion,
        remainderRho (rankBound nu epsilon) n N m eta (nu*epsilon^2)
          ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion q * longTest N Q q| ≤
        C*(N:ℝ)/(Real.log (N:ℝ))^3 := by
  obtain ⟨K,hK,hwall⟩ := exists_actual_rough_wall_log_three n eta nu epsilon
    heta hnu he hbudget
  refine ⟨602*(4*(1+nu*epsilon))*K,by positivity,?_⟩
  filter_upwards [hwall,eventually_abs_actual_long_remainder_le_totient_mass,
    eventually_one_le_nat_log,eventually_gt_atTop (1:ℕ)] with N hwall hBrun hL hN
  intro m Q hm
  let B := (N:ℝ)^(nu*epsilon)
  let rho := nu*epsilon^2
  let R := rankBound nu epsilon
  let M := FullMask.P1E0E1.pairRegion
  have hw (t : Four) (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (U1011OriginalPairedRowPrimeTests.nativeMask M N)) :=
    (parameters_on_joint_row hN heta hnu he hbudget ht).1
  have hmass := remainderAbsTotientMass_le_small_budget (R := R) (m := m) (Q := Q)
    (B := B) hN heta hw
  have hbeta := commonBetaBudget_le_log hN hL hnu he
  have hrough := hwall m Q hm
  have hnonneg : 0≤roughWallMass R n N m Q eta rho B M := by
    unfold roughWallMass roughWallWeight
    positivity
  have hL0 : 0<Real.log (N:ℝ) := by linarith
  have htot := hmass.trans
    (mul_le_mul hbeta hrough hnonneg (by positivity))
  calc
    _ ≤ (602*(N:ℝ)/Real.log (N:ℝ))*remainderAbsTotientMass R n N m Q eta rho B M :=
      hBrun n m Q R eta heta nu epsilon hnu he hbudget M
    _ ≤ (602*(N:ℝ)/Real.log (N:ℝ))*
        ((4*(1+nu*epsilon)*Real.log (N:ℝ))*(K/(Real.log (N:ℝ))^3)) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by field_simp [hL0.ne'] <;> ring

/-- Convert the thin-mesh arithmetic wall estimate to the unchanged
manuscript normalization. The complementary certified-cell signed
distribution estimate is deliberately not a premise or a conclusion. -/
theorem eventually_actual_long_wall_AP_paid
    (n : ℕ) (eta : ℚ) (nu epsilon reserve : ℝ)
    (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (hbudget : epsilon < epsilonBudget n eta nu) (hreserve : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ m Q : ℕ,
      wallWidth m ≤ 1/(Real.log (N:ℝ))^4 →
      |∑ q ∈ remainderSupport (rankBound nu epsilon) n N m eta
        (nu*epsilon^2) FullMask.P1E0E1.pairRegion,
        remainderRho (rankBound nu epsilon) n N m eta (nu*epsilon^2)
          ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion q * longTest N Q q| ≤
        reserve*singularNormalization N := by
  obtain ⟨C,hC,hAP⟩ := exists_actual_long_wall_AP_log_three n eta nu epsilon
    heta hnu he hbudget
  have hc : 0<reserve*twinPrimeConstant := mul_pos hreserve twinPrimeConstant_pos
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (C/(reserve*twinPrimeConstant)))
  filter_upwards [hAP,hlog,eventually_one_le_nat_log] with N hAP hlog hL
  intro m Q hm
  have hL0 : 0<Real.log (N:ℝ) := by linarith
  have hCbound : C≤reserve*twinPrimeConstant*Real.log (N:ℝ) := by
    have h := (div_le_iff₀ hc).mp hlog
    linarith only [h]
  have hdiv : C/Real.log (N:ℝ) ≤ reserve*twinPrimeConstant :=
    (div_le_iff₀ hL0).mpr (by linarith only [hCbound])
  calc
    _ ≤ C*(N:ℝ)/(Real.log (N:ℝ))^3 := hAP m Q hm
    _ = (C/Real.log (N:ℝ))*((N:ℝ)/(Real.log (N:ℝ))^2) := by
      field_simp [hL0.ne'] <;> ring
    _ ≤ (reserve*twinPrimeConstant)*((N:ℝ)/(Real.log (N:ℝ))^2) :=
      mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = reserve*(twinPrimeConstant*(N:ℝ)/(Real.log (N:ℝ))^2) := by ring
    _ ≤ reserve*singularNormalization N :=
      mul_le_mul_of_nonneg_left (singularNormalization_lower N) hreserve.le

#print axioms eventually_actual_long_wall_AP_paid

#print axioms exists_actual_rough_wall_log_three
#print axioms commonBetaBudget_le_log
#print axioms exists_actual_long_wall_AP_log_three
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
