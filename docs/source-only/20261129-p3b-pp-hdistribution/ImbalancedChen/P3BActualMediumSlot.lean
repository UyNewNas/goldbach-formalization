import ImbalancedChen.P3BActualMediumScale
import ImbalancedChen.P3BActualMediumAuxiliarySW
import ImbalancedChen.P3BActualMediumRoleProfile

/-! Local medium window and actual rough Mellin coefficient conditions.
The complete scale, not a residual quotient, is used throughout. -/
namespace ImbalancedChen.P3BActualMediumSlot
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators Topology
open P3BActualMediumScale P3BActualMediumAuxiliarySW P3BActualMediumRoleProfile
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualSmoothRoughCutoff P3BActualSmoothNoMediumGeometry
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicProductWindow P5Z.ActualHBMediumBranchPartition

/-- All fixed endpoint constants are absorbed before the target and
chosen row. The original medium window becomes the local window at UV. -/
theorem eventually_actual_medium_owner_local_window
    (K : ℕ) (hK : 2≤K) {b kappa width kap zeta : ℝ}
    (hwidth : 0<width) (hkap : 0<kap) (hzeta : 0<zeta)
    (hgap : 1/(1+kap)<1-kappa-width) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N+1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
      ∀ (i : Fin (pair.1++pair.2).length) (C : Block) (ps : List ℕ),
        List.Forall₂ Owns ((pair.1++pair.2).eraseIdx i.val) ps →
        Owns C ps.prod →
        Medium (originalLower (completeChartScale j) zeta)
          (originalUpper (completeChartScale j) zeta) ((pair.1++pair.2)[i.val]'i.isLt) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖≤1+Real.log (N:ℝ) →
        let U := (lower ((pair.1++pair.2)[i.val]'i.isLt):ℝ)
        let V := (lower C:ℝ)
        let x := U*V
        (1:ℝ)<U ∧ 1≤V ∧ Real.exp (Real.exp 3)≤x ∧
          x^(2*zeta)≤U ∧ U≤x^(1/3+zeta/2) ∧
          x≤(2:ℝ)^(6*K+2)*chartXplus j ∧
          (∀ g:Fin 2, |modeFrequency xi g|≤Real.log x ^ (2:ℕ)) := by
  let d := 1-kappa-width
  have hd : 0<d := (by positivity : 0<1/(1+kap)).trans hgap
  let B := 1/3+zeta/4
  let D := (32768:ℝ)^B
  let F := 2*Real.pi*(2+kap)
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hzeta).eventually_ge_atTop ((8192:ℝ)^(3*zeta)))
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0<zeta/4 by positivity)).eventually_ge_atTop D)
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 F))
  let T := max (Real.exp (Real.exp 3)) (max 2 (max T₀ (max T₁ T₂)))
  have hGrow : ∀ᶠ N : ℕ in atTop, 4096*T≤(N:ℝ)^d :=
    ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hGrow,eventually_actual_medium_moving_residue K (b:=b) hwidth hkap hgap,
    eventually_ge_atTop (2:ℕ)] with N hGrowN hMove hN
  intro j order pair t hOcc i C ps hOwn hC hMedium xi hXi U V x
  have hScale := occupied_medium_owner_scale_bounds K N hN hwidth j order pair t hOcc i C ps hOwn hC
  dsimp only at hScale
  have hlo : (N:ℝ)^d/4096≤x := hScale.2.2.1
  have hXlo : completeChartScale j/32768≤x := hScale.2.2.2.2.1
  have hXhi : x≤8192*completeChartScale j := hScale.2.2.2.2.2
  have hxT : T≤x := by linarith only [hGrowN,hlo]
  have hTx : Real.exp (Real.exp 3)≤x := (le_max_left _ _).trans hxT
  have hx2 : 2≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hxT
  have hx : 0<x := by linarith only [hx2]
  have hx1 : 1≤x := by linarith only [hx2]
  have hT₀x : T₀≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hxT
  have hT₁x : T₁≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxT
  have hT₂x : T₂≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hxT
  let X := completeChartScale j
  have hX0 : 0≤X := by unfold X completeChartScale; positivity
  have hX1 : 1≤X := by
    unfold X completeChartScale
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hUlow : X^(3*zeta)≤U := hMedium.1
  have hUhigh : U≤X^B := hMedium.2
  have hXlow : x/8192≤X := (div_le_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hXhi)
  have hXhigh : X≤32768*x := by linarith only [hXlo]
  have hUlow' : x^(2*zeta)≤U := by
    calc
      _ ≤ (x/8192)^(3*zeta) := by
        rw [Real.div_rpow hx.le (by norm_num)]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
        calc
          _ ≤ x^(2*zeta)*x^zeta := mul_le_mul_of_nonneg_left (hT₀ x hT₀x) (by positivity)
          _ = _ := by rw [←Real.rpow_add hx]; congr 1; ring
      _ ≤ X^(3*zeta) := Real.rpow_le_rpow (by positivity) hXlow (by positivity)
      _ ≤ U := hUlow
  have hUhigh' : U≤x^(1/3+zeta/2) := by
    calc
      U ≤ X^B := hUhigh
      _ ≤ (32768*x)^B := Real.rpow_le_rpow hX0 hXhigh hB.le
      _ = D*x^B := Real.mul_rpow (by norm_num) hx.le
      _ ≤ x^(zeta/4)*x^B := mul_le_mul_of_nonneg_right (hT₁ x hT₁x) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; congr 1; dsimp [B]; ring
  have hU1 : 1<U := (Real.one_lt_rpow (by linarith only [hx2]) (by positivity : 0<2*zeta)).trans_le hUlow'
  have hV1 : 1≤V := hScale.2.1
  have hChartCap : x≤(2:ℝ)^(6*K+2)*chartXplus j := by
    have hpow : (2048:ℝ)≤(2:ℝ)^(6*K+2) := by
      calc
        _ = (2:ℝ)^(11:ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hXplus : chartXplus j=4*X := by
      unfold chartXplus X completeChartScale
      ring
    calc
      x≤8192*X := hXhi
      _ = 2048*(4*X) := by ring
      _ ≤ (2:ℝ)^(6*K+2)*(4*X) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by rw [hXplus]
  have hLog : max 1 F≤Real.log x := hT₂ x hT₂x
  have hl1 : 1≤Real.log x := (le_max_left _ _).trans hLog
  have hLogN : Real.log (N:ℝ)≤(1+kap)*Real.log x := by
    have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have h := Real.log_le_log hNpos (hMove j order pair t hOcc i C ps hOwn hC).2.2
    rw [Real.log_rpow hx] at h
    exact h
  refine ⟨hU1,hV1,hTx,hUlow',hUhigh',hChartCap,?_⟩
  intro g
  calc
    _ ≤ 2*Real.pi*‖xi‖ := modeFrequency_abs_le xi g
    _ ≤ 2*Real.pi*(1+Real.log (N:ℝ)) := mul_le_mul_of_nonneg_left hXi (by positivity)
    _ ≤ 2*Real.pi*((2+kap)*Real.log x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hLogN,hl1]
    _ = F*Real.log x := by dsimp [F]; ring
    _ ≤ Real.log x ^ (2:ℕ) := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hLog) (zero_le_one.trans hl1)

/-- These are precisely the one-boundedness and rough-support conditions
of MediumAdmissible for the actual attached role. The owner sets V
before this lemma is used. -/
theorem attachRole_actual_alpha_gates
    (d : MediumAtom) (K k : ℕ) (j : Fin 2 → ℕ) (y eta : ℝ) (r : Role)
    (hU : (1:ℝ)<((2^k:ℕ):ℝ))
    (hScale : Real.exp (Real.exp 3)≤(attachRole d K k j y eta r).scale)
    (hCap : (attachRole d K k j y eta r).scale≤(2:ℝ)^(6*K+2)*chartXplus j) :
    (∀ n∈(attachRole d K k j y eta r).alphaCarrier,
      ‖(attachRole d K k j y eta r).alpha n‖≤1) ∧
    (∀ n∈(attachRole d K k j y eta r).alphaCarrier,
      (attachRole d K k j y eta r).alpha n≠0 → ∀ p:ℕ, p.Prime → p∣n →
      (attachRole d K k j y eta r).scale ^
        (1/(Real.log (Real.log (attachRole d K k j y eta r).scale))^3)<(p:ℝ)) := by
  let F := attachRole d K k j y eta r
  have hRough : F.scale^(1/(Real.log (Real.log F.scale))^3)≤chartRoughness K j :=
    roughCutoff_mono_of_exp_exp_three hScale hCap
  constructor
  · intro n hn
    rw [attachRole_alphaCarrier] at hn
    have hnp : 0<n := (Nat.zero_le _).trans_lt (mem_roleCarrier.mp hn).1.1
    have hnpos : (0:ℝ)<n := by exact_mod_cast hnp
    have hPhase : ‖(n:ℂ)^(Complex.I*(eta:ℂ))‖=1 := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hnpos (Complex.I*(eta:ℂ))
    change ‖roleCoefficient (chartRoughness K j) ((2^k:ℕ):ℝ) r n *
      (n:ℂ)^(Complex.I*(eta:ℂ))‖≤1
    rw [norm_mul,hPhase,mul_one]
    exact roleCoefficient_norm_le hU hn
  · intro n hn hne p hp hpn
    have hbase : roughOneSlot (chartRoughness K j) n≠0 := by
      intro hz
      apply hne
      change roleCoefficient (chartRoughness K j) ((2^k:ℕ):ℝ) r n *
        (n:ℂ)^(Complex.I*(eta:ℂ))=0
      simp [roleCoefficient,roughMoebiusSlot,hz]
    exact hRough.trans_lt (roughOneSlot_support _ _ hbase p hp hpn)

end
end ImbalancedChen.P3BActualMediumSlot

