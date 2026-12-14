import ImbalancedChen.F043V4UniformLiveMedium
import ImbalancedChen.F043V4FixedBetaMediumGates

/-!
F043.11.rev1 / F043.6.roles. SOURCE CANDIDATE.
Bind one fixed N threshold to the literal original ALL16 medium atom.
The same x,U, A=innerQuery x U zeta, B=N^(nu0*epsilon), full chart
cutoff, ordered HB roles and mode appear on both sides.
No actual atlas flattening or PP estimate is claimed.
-/
namespace ImbalancedChen.P5Z.F043V4LiveMediumAtom
noncomputable section
open Classical Filter
open scoped BigOperators
open ImbalancedChen
open Part3 (MediumAdmissible)
open ActualAllRankOccurrenceFourierBridge
open AdmissibleAllRankIntegerGeometricFamily
open ActualHBPostModulusLogCutoff (completeProduct)
open HBRightClosedDyadicRoles (Block)
open ActualHBDyadicProductWindow (lower)
open P4BOriginalHighRankComplementBlocks (fibre)
open ActualHBMediumBranchPartition (firstMedium)
open ActualRoughHeathBrownWords (Role)
open OriginalChartRoughCutoff (chartCutoff roughF)
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open F043V4WholeCellEndpointReserve
open U1011OriginalFifteenMediumNumericGates
open OriginalCommonBetaActualParameters
open F043V4AllGroupLiveWindow F043V4UniformLiveMedium
open F043V4FixedBetaMediumGates F043V4ActualHBMediumFibre
open F043V4AllGroupMediumSW

/-- Local geometric witness, not a modewise test.  The actual
certified key and mesh bounds are the same for all three gamma owners.
The beta budget is fixed before kappa and trim. -/
theorem exists_live_medium_atom_threshold
    (n K L : ℕ) (eta : ℚ) (heta : 0<eta) (nu0 epsilon C0 kappa trim : ℝ)
    (hnu : 0<nu0) (he0 : 0<epsilon) (he : epsilon<epsilonBudget n eta nu0)
    (hC : 0<C0) (hz : 0<zeta n eta) (hz' : zeta n eta≤1/128)
    (hk : 0<kappa) (hk' : kappa≤1) (hks : kappa≤sigma n eta/200)
    (ht : 0<trim) (htrim : trim<kappa/(4*(1+kappa))) :
    ∃ N0 : ℕ, 2≤N0 ∧ ∀ N≥N0, ∀ {kStar t m r : ℕ} (F : Family kStar)
      (j : Fin (kStar+1)), j.val≤K →
      ∀ (own : Fin t → Fin j.val) (R : Fin j.val → ℝ), (∀ l,0<R l) →
      ∀ (bs : Fin t → Block) (i : Fin t) (C : Block) (y : Fin t → ℕ),
      y∈fibre bs i C → integerChartWeight F N j own R trim y≠0 →
      (completeProduct y:ℝ)≤C0*N →
      firstMedium ((∏ l,R l)^(3*zeta n eta)) ((∏ l,R l)^(1/3+zeta n eta/4))
        (List.ofFn bs)=some i.val →
      ∀ (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ),
      |xi i|≤(Real.log (N:ℝ))^L →
      ∀ (rho : ℝ) (M : Set (ℝ × ℝ)) (key : Key n m r),
      key∈certifiedKeys n m r eta rho M →
      WholeCell eta rho M key.1 key.2.1 key.2.2 →
      fineStep m≤endpointPadding (ownerPolicy key) (ownerBox key) eta →
      roughWidth r m≤(delta (ownerPolicy key) (ownerBox key) eta:ℝ) →
      ∀ D E G : Block,
      let x := localX bs i C
      let A := innerQuery x (lower (bs i):ℝ) (zeta n eta)
      let B := (N:ℝ)^(nu0*epsilon)
      let d := atom (N := N) eta rho B A key bs i C
        (chartCutoff K (List.ofFn R)) ys rs xi D E G
      (∃ q,d.gamma1 q≠0) → (∃ q,d.gamma2 q≠0) → (∃ q,d.gamma3 q≠0) →
      MediumAdmissible t (sigma n eta) kappa C0⁻¹ d ∧
        Nonempty (HeadWindow (2*zeta n eta) ((L:ℝ)+1) d) := by
  obtain ⟨NG,hNG,HG⟩ := exists_uniform_live_medium_geometry K L C0 (zeta n eta)
    kappa trim hC hz hz' hk hk' ht htrim
  obtain ⟨NB,hNB,HB⟩ := exists_fixed_beta_wholeCell_medium_threshold
    n eta heta nu0 epsilon hnu he0 he (c := (1/4:ℝ)) (C := C0)
    (by norm_num) hC hk hks ht htrim
  obtain ⟨NS,hNS,HS⟩ := uniform_trimmed_scale_threshold (Real.exp (Real.exp 2))
    C0 kappa trim hC hk ht htrim
  refine ⟨max NG (max NB NS),hNG.trans (le_max_left _ _),?_⟩
  intro N hN kStar t m r F j hj own R hR bs i C y hy hw hamb hfirst
    ys rs xi hxi rho M key hkey hwhole hpad hwidth D E G
  dsimp only
  intro hD hE hG
  have hNG' : NG≤N := (le_max_left _ _).trans hN
  have hNB' : NB≤N := ((le_max_left _ _).trans (le_max_right NG _)).trans hN
  have hNS' : NS≤N := ((le_max_right _ _).trans (le_max_right NG _)).trans hN
  have hNN : 1<N := by omega
  let x := localX bs i C
  let U := (lower (bs i):ℝ)
  let A := innerQuery x U (zeta n eta)
  let B := (N:ℝ)^(nu0*epsilon)
  let Rs := List.ofFn R
  obtain ⟨hlo,hhi,_,_⟩ := live_allGroup_scale F (show 0<N by omega)
    j hj own R trim C0 hR hy hw hamb
  obtain ⟨hx,hreslo,hres,hU1,hUlo,hUhi,hUtop,hfreq,hv,hv',hrough,_⟩ :=
    HG N hNG' F j hj own R hR bs i C y hy hw hamb hfirst (xi i) hxi
  obtain ⟨_,_,_,Hgate⟩ := HB N hNB' x hlo hhi
  have hgate := Hgate U hUlo hUhi m r rho M key hwhole hpad hwidth
  obtain ⟨hsc,_,_,_⟩ := HS N hNS' x hlo hhi
  have hstrict : Real.exp (Real.exp 1)<x :=
    (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num : (1:ℝ)<2))).trans_le hsc
  have hfreq' : |xi i|≤(Real.log x)^((L:ℝ)+1) := by
    rw [show (L:ℝ)+1 = ((L+1:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hfreq
  refine ⟨?_,⟨?_⟩⟩
  · exact actual_fibre_mediumAdmissible hNN hkey
      (Real.rpow_nonneg (Nat.cast_nonneg N) _) A bs i C
      (chartCutoff K Rs) ys rs xi D E G (sigma n eta) kappa C0⁻¹
      hstrict hreslo hres hrough hgate hD hE hG
  · exact actualHeadWindow (N := N) eta rho B A (2*zeta n eta) ((L:ℝ)+1)
      key bs i C K Rs ys rs xi D E G hU1 hv hv' hUlo hUtop hfreq'

#print axioms exists_live_medium_atom_threshold
end
end ImbalancedChen.P5Z.F043V4LiveMediumAtom
