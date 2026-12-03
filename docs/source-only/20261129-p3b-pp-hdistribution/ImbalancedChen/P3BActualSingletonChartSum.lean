import ImbalancedChen.P3BActualSingletonMeshFourier

/-! Sum the original finite singleton chart bank and the three original
HB row banks on the certified marked moduli from F043. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset Part3 MeasureTheory
open scoped BigOperators Topology
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open All16MarkedCommonFineSource OriginalCommonBetaActualParameters
open U1011OriginalFifteenMediumNumericGates Part3.M001.F041Drappeau20261203
open P3BActualSmoothChartPartition P3BActualSmoothFourierInsertion
open Part3.ProperPowerChartSum
open ImbalancedChen.Certificates.PairedV2.FullMask
open private exponentialRamp logWindow from ImbalancedChen.P3BActualSingletonFourier
set_option autoImplicit false
set_option maxRecDepth 8000

private theorem active_fourierBlockMass_has_witness
    {K N : ℕ} {κ : ℝ} {j : ℕ} {o : Fin 3} {row : List Block} {m : ℕ}
    (hN : 2 ≤ N) (hGrow : 2*Real.exp 2 ≤ (N : ℝ)^(1-κ)) (hm : 0 < m)
    (hNonzero : singletonFourierBlockMass K N κ j o row m ≠ 0) :
    ∃ p : Fin 1 → Fin (N+1), jointSingletonChartWeight 3 N κ j p ≠ 0 ∧
      blockCoefficient (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) o.val (p 0).val row ≠ 0 := by
  have hmN : m ≤ N := by
    by_contra! h
    exact hNonzero (singletonFourierBlockMass_zero_above K N κ j o row (by omega) h.le)
  let X := (2:ℝ)^j
  let x := Real.log (m : ℝ)-Real.log X
  let A := (N : ℝ)^(1-κ)
  have hX : 0 < X := by positivity
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hA : 0 < A := (mul_pos (by norm_num : (0:ℝ) < 2) (Real.exp_pos _)).trans_le hGrow
  have hExp : Real.exp x = (m:ℝ)/X := by rw [show x = _ from rfl,Real.exp_sub,Real.exp_log hm',Real.exp_log hX]
  have hProfile : singletonFourierProfile N κ j x ≠ 0 := by
    intro h
    apply hNonzero
    rw [singletonFourierBlockMass,if_neg hm.ne']
    change singletonFourierProfile N κ j x * _ = 0
    rw [h,zero_mul]
  have hWin : logWindow x ≠ 0 := by
    intro h
    apply hProfile
    simp only [singletonFourierProfile,show Real.log (2^j:ℝ) = Real.log X from rfl,h,zero_mul,mul_zero,Complex.ofReal_zero]
  have hUpper : Real.exp x < 2 := by
    have h := (originalDyadicWindow_support dyadicCutoff 0 (Real.exp x)
      (fun s hs => P4B.smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs))
      (fun s hs => P4B.smoothGateUpperStep_eq_zero (by norm_num) (by linarith)) hWin).2
    simpa only [zpow_zero,div_one] using h
  have hTrim : exponentialRamp (-1) (X/A) x ≠ 0 := by
    intro h
    apply hProfile
    change (↑(exponentialRamp _ _ x * exponentialRamp (-1) (X/A) x * (_ * _)) : ℂ) = 0
    simp only [h,mul_zero,zero_mul,Complex.ofReal_zero]
  have hmA : A < (m:ℝ) := by
    have hp : 0 < -1+(X/A)*Real.exp x := lt_of_not_ge
      (fun h => hTrim (Real.smoothTransition.zero_of_nonpos h))
    have heq : (X/A)*Real.exp x = (m:ℝ)/A := by rw [hExp]; field_simp
    rw [heq] at hp
    exact (lt_div_iff₀ hA).mp (show 1 < (m:ℝ)/A by linarith only [hp]) |>.trans_eq' (by ring)
  have hj : 2 ≤ Real.log X := by
    have hM : (m : ℝ) < 2*X := (div_lt_iff₀ hX).mp (hExp ▸ hUpper)
    have hl : Real.exp 2 ≤ X := by linarith only [hGrow,hmA,hM]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hl
  let p : Fin 1 → Fin (N+1) := fun _ => ⟨m,Nat.lt_succ_of_le hmN⟩
  have hp : (p 0).val = m := rfl
  have hEval := singletonFourierBlockMass_at_tuple K N κ j o row (by omega) hj p (hp.symm ▸ hm)
  refine ⟨p,?_,?_⟩
  · intro h
    rw [h,zero_div,Complex.ofReal_zero,zero_mul,hp] at hEval
    exact hNonzero hEval
  · intro h
    rw [h,mul_zero,mul_zero,hp] at hEval
    exact hNonzero hEval

theorem eventually_actual_singleton_marked_chart_bank_log_saving
    (n R K J P : ℕ) (hK : 2 ≤ K) (hMesh : 0 < J) (eta : ℚ) (heta : 0 < eta)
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let m := ⌈Real.log (N : ℝ)^J⌉₊
      let M := P1E0E1.pairRegion
      let omega := nu*eps^2
      let rho := jointPresievedSigma n N eta ((N:ℝ)^omega) ((N:ℝ)^(nu*eps)) (nativeMask M N)
      let Q := (jointSupport n N eta ((N:ℝ)^omega) (nativeMask M N)).filter
        (fun q => q ∈ (certifiedWholeKeys n m R eta omega M).biUnion (rankedWholeModuli N eta omega))
      ‖∑ j ∈ range (originalChartHeight (N : ℝ)), ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
        finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q : ℂ))
          (singletonFourierBlockMass K N trim j o row)‖ ≤ C*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨D,hD,hRows⟩ := eventually_actual_singleton_marked_whole_mesh_fourier_log_saving
    n R K J (P+7) hK hMesh eta heta hnu heps he hkap hsmall htrim hreserve
    J₀ hJ₀ t khol RM RH lambda RE hClassical
  let T := 1/Real.log 2+2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTrim1 : trim < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(1+kap))).mp hreserve
    nlinarith
  have hGrow : ∀ᶠ N : ℕ in atTop, 2*Real.exp 2 ≤ (N : ℝ)^(1-trim) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hTrim1)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨3*T^7*D,by positivity,?_⟩
  filter_upwards [hRows,hGrow,eventually_one_le_nat_log,eventually_ge_atTop (2:ℕ)]
    with N hRowsN hGN hLog hN
  intro m M omega rho Q
  let L := Real.log (N : ℝ)
  let H := originalChartHeight (N : ℝ)
  let d := D*(N:ℝ)/L^(P+7)
  let B := Icc 1 (64*N)
  let r (q : ℕ) := (rho q : ℂ)
  let E (j : ℕ) (o : Fin 3) (row : List Block) :=
    finiteProductSignedError B Q N r (singletonFourierBlockMass K N trim j o row)
  have hd : 0 ≤ d := by positivity
  have hL : 0 < L := zero_lt_one.trans_le hLog
  have hLog2 : (Nat.log2 N : ℝ) ≤ Real.log (N : ℝ)/Real.log 2 :=
    by simpa only [Real.logb] using Real.log2_le_logb N
  have hCountBase : ((Nat.log2 N+2 : ℕ):ℝ) ≤ T*L := by
    push_cast
    have h := add_le_add hLog2 (show (2:ℝ) ≤ 2*L by linarith only [hLog])
    calc
      _ ≤ Real.log (N : ℝ)/Real.log 2+2*L := h
      _ = _ := by dsimp only [T,L]; ring
  have hH : (H:ℝ) ≤ T*L := by
    simpa only [H,originalChartHeight,Nat.ceil_natCast,Nat.log2_eq_log_two] using hCountBase
  have hCards (o : Fin 3) : ((blockWords N (2*(o.val+1))).card : ℝ) ≤ T^6*L^6 := by
    have ho : o.val ∈ range 3 := mem_range.mpr o.isLt
    have hNat : Nat.log2 (N-1) ≤ Nat.log2 N := by
      simp only [Nat.log2_eq_log_two]
      exact Nat.log_mono_right (Nat.sub_le _ _)
    calc
      _ ≤ ((Nat.log2 (N-1)+2 : ℕ):ℝ)^6 := by exact_mod_cast actual_family_card_le_six N ho
      _ ≤ (T*L)^6 := pow_le_pow_left₀ (by positivity)
        ((by exact_mod_cast Nat.add_le_add_right hNat 2 :
          ((Nat.log2 (N-1)+2 : ℕ):ℝ) ≤ ((Nat.log2 N+2 : ℕ):ℝ)).trans hCountBase) _
      _ = _ := mul_pow _ _ _
  have hEvery (j : ℕ) (o : Fin 3) (row : List Block)
      (hrow : row ∈ blockWords N (2*(o.val+1))) : ‖E j o row‖ ≤ d := by
    by_cases hOcc : ∃ p : Fin 1 → Fin (N+1), jointSingletonChartWeight 3 N trim j p ≠ 0 ∧
        blockCoefficient (singletonChartRoughness K j) ((2*(2:ℝ)^j)^(1/3:ℝ)) o.val (p 0).val row ≠ 0
    · obtain ⟨p,hp,hb⟩ := hOcc
      exact hRowsN j o row p hrow hp hb
    · have hmass (m : ℕ) (hm : m ∈ B) : singletonFourierBlockMass K N trim j o row m = 0 := by
        by_contra hn
        exact hOcc (active_fourierBlockMass_has_witness hN hGN (mem_Icc.mp hm).1 hn)
      have hzero : E j o row = 0 := by
        unfold E finiteProductSignedError
        apply sum_eq_zero
        intro q _
        have hh : (∑ m ∈ B, singletonFourierBlockMass K N trim j o row m*finiteProductKernel q N m) = 0 :=
          sum_eq_zero fun m hm => by rw [hmass m hm,zero_mul]
        rw [hh,mul_zero]
      rwa [hzero,norm_zero]
  have hOrder (j : ℕ) (o : Fin 3) : ‖∑ row ∈ blockWords N (2*(o.val+1)), E j o row‖ ≤ T^6*L^6*d := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ blockWords N (2*(o.val+1)), d := sum_le_sum (fun row hrow => hEvery j o row hrow)
      _ = ((blockWords N (2*(o.val+1))).card : ℝ)*d := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCards o) hd
  have hChart (j : ℕ) : ‖∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)), E j o row‖ ≤ 3*(T^6*L^6*d) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 3, T^6*L^6*d := sum_le_sum (fun o _ => hOrder j o)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl
  change ‖∑ j ∈ range H, ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)), E j o row‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range H, 3*(T^6*L^6*d) := sum_le_sum (fun j _ => hChart j)
    _ = (H:ℝ)*(3*(T^6*L^6*d)) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (T*L)*(3*(T^6*L^6*d)) := mul_le_mul_of_nonneg_right hH (by positivity)
    _ = _ := by
      change _ = (3*T^7*D)*(N:ℝ)/L^P
      unfold d
      rw [pow_add L P 7]
      field_simp [hL.ne']

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
