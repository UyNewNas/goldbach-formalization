import ImbalancedChen.P5OriginalWWholeAtomBetaConvolution
import ImbalancedChen.P5PresievedRoughGateMeshReserve
import ImbalancedChen.P5OriginalPresievedOuterAtomArithmetic

/-!
F086: the original half-open rough mesh on the actual frozen selected W
cell. Its outer-cell witness derives weak ordering of the rough labels
and the padded cubic inequalities. The original xi reserve separates
the prefix alphabet from the rough ceiling and common beta.
No smooth-face reserve, complete atom coverage, SW or PP is asserted.
-/
namespace ImbalancedChen.P5Z.OriginalWWholeAtomGeometry
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open OriginalCommonBetaActualParameters OriginalNearCapRealEndpointGeometry
open OriginalWWholeAtomGroups OriginalWWholeAtomNormalized
open Part3.ActualWThreeCapacityRun
open PresievedFineLabelPrimeBoxes PresievedRoughSlotAffineGates

private theorem prefix_separation (a b : LogFour)
    (hab : ∀ i, a i ≤ b i)
    (hs : ∀ i : Fin 3, b i.succ ≤ a i.castSucc) :
    ∀ i j : Fin 4, i < j → b j ≤ a i := by
  intro i j hij
  have h01 := hs (0 : Fin 3)
  have h12 := hs (1 : Fin 3)
  have h23 := hs (2 : Fin 3)
  change b 1 ≤ a 0 at h01
  change b 2 ≤ a 1 at h12
  change b 3 ≤ a 2 at h23
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith [hab (1 : Fin 4), hab (2 : Fin 4)]

private theorem actual_mesh_alphabet_disjoint {N cap : ℕ} (hN : 1 < N)
    (w Z lo hi : ℝ) (hm : lo ≤ hi) (m : ℕ) (a b : LogFour)
    (hs : ∀ i j : Fin 4, i < j → b j ≤ a i)
    (hcut : ∀ i, Z ≤ (N : ℝ) ^ a i) :
    ∀ i j : ℕ, i ≠ j →
      Disjoint (labelSet N cap w Z a b (logPrimeMeshPoint lo hi m)
        (fun k => logPrimeMeshPoint lo hi m (k+1)) i)
        (labelSet N cap w Z a b (logPrimeMeshPoint lo hi m)
          (fun k => logPrimeMeshPoint lo hi m (k+1)) j) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  intro i j hij
  unfold labelSet
  split
  next hi4 =>
    split
    next hj4 =>
      rw [Finset.disjoint_left]
      intro p hp hq
      have hp' := (mem_roughPrimeFinset.mp hp).2.2.2
      have hq' := (mem_roughPrimeFinset.mp hq).2.2.2
      rcases lt_or_gt_of_ne hij with hij | hij
      · have hh := hs ⟨i,hi4⟩ ⟨j,hj4⟩ hij
        exact (not_lt_of_ge (hp'.1.trans' (Real.rpow_le_rpow_of_exponent_le hn hh))) hq'.2
      · have hh := hs ⟨j,hj4⟩ ⟨i,hi4⟩ hij
        exact (not_lt_of_ge (hq'.1.trans' (Real.rpow_le_rpow_of_exponent_le hn hh))) hp'.2
    next hj4 =>
      rw [Finset.disjoint_left]
      intro p hp hq
      have hp' := (mem_roughPrimeFinset.mp hp).2.2.2.1
      have hq' := (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hq).1).2.2.2.2
      exact (not_lt_of_ge ((hcut ⟨i,hi4⟩).trans hp')) hq'
  next hi4 =>
    split
    next hj4 =>
      rw [Finset.disjoint_left]
      intro p hp hq
      have hp' := (mem_roughPrimeFinset.mp (Finset.mem_filter.mp hp).1).2.2.2.2
      have hq' := (mem_roughPrimeFinset.mp hq).2.2.2.1
      exact (not_lt_of_ge ((hcut ⟨j,hj4⟩).trans hq')) hp'
    next hj4 =>
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact finePrimeSet_disjoint hN w Z _ _ _ _
          (logPrimeMeshPoint_mono hm m (by omega : i-4+1 ≤ j-4))
      · exact (finePrimeSet_disjoint hN w Z _ _ _ _
          (logPrimeMeshPoint_mono hm m (by omega : j-4+1 ≤ i-4))).symm

/-- Actual selected W cell: all non-coefficient geometric inputs of the
verified fixed-group beta identity, for an outer rough mesh cell whose
original endpoint and width reserves are satisfied. -/
theorem actual_W_halfopen_atom_preconditions {n N : ℕ} (hN : 1 < N)
    (eta : ℚ) (heta : 0 < eta) (nu0 epsilon : ℝ)
    (hnu : 0 < nu0) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu0)
    (j : Grid n) (hj : j ∈ selectedCells n) (hp : boxPolicy (gridBox n j) = wPolicy)
    (aP bP : LogFour) (hab : ∀ i, aP i ≤ bP i)
    (hsep : ∀ i : Fin 3, bP i.succ ≤ aP i.castSucc)
    (width : ℝ)
    (hwidth : width ≤ (xi wPolicy (gridBox n j) eta : ℝ) / 2)
    (hloP : ∀ i, ((gridBox n j).lo 3 : ℝ) - width ≤ aP i)
    (hlo : ∀ i, ((gridBox n j).lo i : ℝ) ≤ bP i)
    (hhi : ∀ i, bP i ≤ ((gridBox n j).hi i : ℝ) + endpointPadding wPolicy (gridBox n j) eta)
    {r : ℕ} (m : ℕ) (J : PresievedRoughGateMeshReserve.Grid r m)
    (houter : J ∈ PresievedRoughGateMeshReserve.outerCells r (nu0 * epsilon^2)
      (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
      (physicalResidual wPolicy (gridBox n j) eta : ℝ) m)
    (hmesh : ((r : ℝ) + 2) * logPrimeMeshStep (nu0 * epsilon^2)
      (cutoffExponent wPolicy (gridBox n j) eta : ℝ) m ≤ (delta wPolicy (gridBox n j) eta : ℝ))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1/3 : ℝ)) :
    let B := gridBox n j
    let z := (cutoffExponent wPolicy B eta : ℝ)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy B eta N
    let w := (N : ℝ) ^ (nu0 * epsilon^2)
    let aR := logPrimeMeshPoint (nu0 * epsilon^2) z m
    let bR := fun k : ℕ => aR (k+1)
    let v := fun i : Fin r => bR (J i).val
    (∀ i k : ℕ, i ≠ k →
      Disjoint (labelSet N (Nat.ceil Z) w Z aP bP aR bR i)
        (labelSet N (Nat.ceil Z) w Z aP bP aR bR k)) ∧
    (∀ i, w ≤ (N : ℝ) ^ aP i) ∧
    Trace (initial N bP v A) (input r) (groups N B eta bP v A) := by
  dsimp only
  let B := gridBox n j
  let z := (cutoffExponent wPolicy B eta : ℝ)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ wPolicy B eta N
  let w := (N : ℝ) ^ (nu0 * epsilon^2)
  let aR := logPrimeMeshPoint (nu0 * epsilon^2) z m
  let bR := fun k : ℕ => aR (k+1)
  let v := fun i : Fin r => bR (J i).val
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hcert := (boxPolicy_certificate B ((mem_selectedCells j).mp hj)).2
  change wholeBoxEligibleTest (boxPolicy (gridBox n j)) B = true at hcert
  rw [hp] at hcert
  have hpars := rational_parameters wPolicy B eta (gridBox_valid n j)
    (gridBox_lower_positive n j 3) hcert heta
  have hxi : (0 : ℝ) < (xi wPolicy B eta : ℝ) := by exact_mod_cast hpars.2.2.2.1
  have hzle : z ≤ (B.lo 3 : ℝ) - (xi wPolicy B eta : ℝ) := by
    dsimp [z, cutoffExponent]
    exact_mod_cast min_le_left (B.lo 3 - xi wPolicy B eta)
      (physicalResidual wPolicy B eta / (2 + rho wPolicy B eta))
  have hza (i : Fin 4) : z ≤ aP i := by
    have hh := hloP i
    change width ≤ (xi wPolicy B eta : ℝ) / 2 at hwidth
    linarith
  have hzcut (i : Fin 4) : Z ≤ (N : ℝ) ^ aP i :=
    Real.rpow_le_rpow_of_exponent_le hn.le (hza i)
  have hcommon := OriginalPresievedOuterAtomArithmetic.common_parameters_on_selected_cell
    hN hnu heps heBudget j hj
  rw [hp] at hcommon
  have hwZ : w ≤ Z := hcommon.1
  have hzlow : nu0 * epsilon^2 ≤ z := by
    change (N : ℝ) ^ (nu0 * epsilon^2) ≤ (N : ℝ) ^ z at hwZ
    by_contra! h
    exact (not_lt_of_ge hwZ) (Real.rpow_lt_rpow_of_exponent_lt hn h)
  have hstep : 0 ≤ logPrimeMeshStep (nu0 * epsilon^2) z m :=
    div_nonneg (sub_nonneg.mpr hzlow) (by positivity)
  have hm := logPrimeMeshPoint_mono hzlow m
  have hvz (i : Fin r) : v i ≤ z := by
    change logPrimeMeshPoint (nu0 * epsilon^2) z m ((J i).val+1) ≤ z
    simpa only [logPrimeMeshPoint_last] using hm (Nat.succ_le_of_lt (J i).isLt)
  have hv0 (i : Fin r) : 0 ≤ v i := by
    have hh : nu0 * epsilon^2 ≤ v i := by
      simpa only [logPrimeMeshPoint_zero] using hm (Nat.zero_le ((J i).val+1))
    exact (by positivity : 0 ≤ nu0 * epsilon^2).trans hh
  have hsepAll := prefix_separation aP bP hab hsep
  refine ⟨actual_mesh_alphabet_disjoint hN w Z _ _ hzlow m aP bP hsepAll hzcut,
    fun i => hwZ.trans (hzcut i), ?_⟩
  obtain ⟨x, hx, hxreg⟩ := (Finset.mem_filter.mp houter).2
  have hreg := (PresievedRoughGateMeshReserve.roughRegion_dictionary _ x).mp hxreg
  have hxcell := mem_logPrimeMeshCell.mp hx
  have hvanti : Antitone v := by
    intro i k hik
    apply hm
    suffices (J k).val ≤ (J i).val by omega
    by_contra! hbad
    have hik' : i < k := lt_of_le_of_ne hik (by intro he; subst k; omega)
    have hmid := hm (show (J i).val + 1 ≤ (J k).val by omega)
    have hlt := (hxcell i).2.trans_le (hmid.trans (hxcell k).1)
    exact (not_lt_of_ge (hreg.2 hik').le) hlt
  let step := logPrimeMeshStep (nu0 * epsilon^2) z m
  let roughWidth := ((r : ℝ)+2)*step
  have hvx (i : Fin r) : v i ≤ x i + step := by
    change logPrimeMeshHi (nu0 * epsilon^2) z m J i ≤ x i + step
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_left (hxcell i).1 _
  have hcubes (i : Fin r) (he : Even i.val) :
      cube v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth := by
    let S := Finset.univ.filter (fun k : Fin r => k.val < i.val)
    have hS : S ⊆ Finset.univ.erase i := by
      intro k hk
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      subst k
      exact (lt_irrefl i.val) (Finset.mem_filter.mp hk).2
    have hcard : S.card + 1 ≤ r := by
      have hh := Finset.card_le_card hS
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hh
      have hir := i.isLt
      omega
    have hsum : (∑ k ∈ S, v k) ≤ (∑ k ∈ S, x k) + (S.card : ℝ) * step := by
      calc
        _ ≤ ∑ k ∈ S, (x k + step) := Finset.sum_le_sum (fun k _ => hvx k)
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hc : (S.card : ℝ) + 1 ≤ r := by exact_mod_cast hcard
    have hpaid := mul_le_mul_of_nonneg_right hc hstep
    have hxgate := hreg.1.2 i he
    change (∑ k ∈ S, x k) + 3 * x i < (physicalResidual wPolicy B eta : ℝ) at hxgate
    change (∑ k ∈ S, v k) + 3 * v i < (physicalResidual wPolicy B eta : ℝ) + roughWidth
    dsimp [roughWidth]
    nlinarith [hvx i]
  have hupperOrder (i k : Fin 4) (hik : i < k) : bP k ≤ bP i :=
    (hsepAll i k hik).trans (hab i)
  have hu2 : 0 ≤ bP 2 := by
    have hh : (0 : ℝ) < ((gridBox n j).lo 2 : ℝ) := by
      exact_mod_cast gridBox_lower_positive n j 2
    exact hh.le.trans (hlo 2)
  have hlate (i : Fin r) : v i ≤ bP 2 :=
    (hvz i).trans ((hza 2).trans (hab 2))
  exact (actual_W_whole_atom_monomials hN B eta (gridBox_valid n j)
    (gridBox_lower_positive n j 3) hcert heta bP hlo hhi hu2
    (hupperOrder 0 1 (by decide)) (hupperOrder 2 3 (by decide))
    v hv0 hvanti hlate roughWidth hmesh hcubes A hA hAupper).1

end
end ImbalancedChen.P5Z.OriginalWWholeAtomGeometry
