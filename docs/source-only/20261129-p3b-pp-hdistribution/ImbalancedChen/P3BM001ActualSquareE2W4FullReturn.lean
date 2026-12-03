import ImbalancedChen.P3BM001ActualSquareE2W4RetainedAssembly
import Batteries.Tactic.OpenPrivate

/-! The four terms of the actual W4 decomposition at the independent
rectangular Cauchy factor. The only analytic premise is the existing
Eq25 return on the retained nonzero Poisson blocks. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier CommonSmoothCutoff SpectralReturn25
open scoped BigOperators
open private f041ActualBeta_rectangular_charts f041Rectangular_modulus_cap from
  ImbalancedChen.P3BM001ActualSquareE2W4RetainedAssembly
open private f041SmoothCarrier_card_le from ImbalancedChen.P3BM001ActualSquareE2W4Diagonal
open private signedDyadicBetaCarrier_card_le from ImbalancedChen.P3BM001ActualSquareE2W4PoissonZero
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps

private theorem f041Rectangular_tail_kernel_bounded {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : MediumAtom) (p : F041W4Block) (q : F041BetaKey),
      1 ≤ a.scale → (2:ℝ)^p.2.1 ≤ a.scale^(8:ℝ) →
      ‖f041BetaKernelPoissonTail a p q (a.scale^η)‖ ≤ K := by
  let n := ⌈16/η⌉₊
  have hn : 16 ≤ η*(n:ℝ) := by
    have hn' : 16/η ≤ (n:ℝ) := Nat.le_ceil _
    linarith only [(div_le_iff₀ hη).mp hn']
  obtain ⟨K,hK,htail⟩ := f041BetaKernelPoissonTail_norm_le n
  have hbase : 0 < (2/5:ℝ) := by norm_num
  let T := K*(25/2)/((2/5:ℝ)^n)
  refine ⟨T,by dsimp [T]; positivity,?_⟩
  intro a p q hx hc
  let x := a.scale
  let C : ℝ := 2^p.2.1
  let X := x^η
  let A := 1+(2/5:ℝ)*X
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A,X]; positivity
  have hbank : (∑ c ∈ smoothMajorantCarrier C, (c:ℝ)) ≤ (25/2:ℝ)*x^(16:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ smoothMajorantCarrier C, (5*C/2) := by
        apply sum_le_sum
        intro c hc'
        exact (show (c:ℝ) ≤ (⌊5*C/2⌋₊:ℝ) by exact_mod_cast (mem_Icc.mp hc').2).trans
          (Nat.floor_le (by positivity))
      _ = ((smoothMajorantCarrier C).card:ℝ)*(5*C/2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (5*C)*(5*C/2) :=
        mul_le_mul_of_nonneg_right (f041SmoothCarrier_card_le p.2.1) (by positivity)
      _ = (25/2:ℝ)*C^2 := by ring
      _ ≤ (25/2:ℝ)*(x^(8:ℝ))^2 := by exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hc 2) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hden : (2/5:ℝ)^n*x^(16:ℝ) ≤ A^n := by
    calc
      _ ≤ (2/5:ℝ)^n*x^(η*(n:ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hn) (by positivity)
      _ = ((2/5:ℝ)*X)^n := by rw [mul_pow]; dsimp only [X]; rw [← Real.rpow_mul_natCast hx0.le]
      _ ≤ _ := pow_le_pow_left₀ (by dsimp [X]; positivity) (by dsimp [A]; linarith) _
  calc
    _ ≤ K*(∑ c ∈ smoothMajorantCarrier C, (c:ℝ))/A^n := htail a p q X (by dsimp [X]; positivity)
    _ ≤ K*((25/2:ℝ)*x^(16:ℝ))/A^n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbank hK.le) (by positivity)
    _ ≤ T := by
      apply (div_le_iff₀ (pow_pos hA _)).mpr
      calc
        _ = T*((2/5:ℝ)^n*x^(16:ℝ)) := by dsimp only [T]; field_simp [(pow_pos hbase n).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by dsimp [T]; positivity)

set_option maxHeartbeats 1500000 in
theorem f041ActualW4_rectangular_return {η ε σ κ : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hσ : 0 < σ) (hκ : 0 ≤ κ) :
    ∃ K x₀ : ℝ, 0 < K ∧ 1 < x₀ ∧
      ∀ {B : ℕ} {c₀ : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B σ κ c₀ a)
        {j k d w sep b₁ b₂ : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
        (p : F041W4Block)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hSlice : f041W2RoughSlice a d k sep (actualSquareE2Cutoff a j k)
          i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0)
        (_hp : p ∈ f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i)
        (_hRes : a.residue ≠ 0) (_hx : x₀ ≤ a.scale)
        (Kblock : ℝ) (_hKblock : 0 ≤ Kblock),
      let H := actualSquareE2Cutoff a j k
      let S := (2:ℕ)^u₁.1
      let β := f041ActualBeta a k S i y p₁ t H p
      let X := a.scale^η
      let J := f041CommonPoissonCutoff ((2:ℝ)^p.1) ((2:ℝ)^p.2.1) X
      let prefactor := a.U^2/(a.Q1^2*(2:ℝ)^u₁.2*(2:ℝ)^u₂.2*((2:ℝ)^u₁.1)^2*(2:ℝ)^u₂.1)
      let normalization := prefactor/(a.U^2/a.Q1)^2
      (∀ (u v r : ℕ) (negativeU negativeM : Bool),
        (commonBlock J r).Nonempty →
        let Tuv := f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU
        let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a Tuv ν, ‖β q‖^2)
        let Ball := Real.sqrt (∑ q ∈ Tuv, ‖β q‖^2)
        ‖∑ q ∈ Tuv, β q * f041BetaKernelSignedPoissonBlock a p q X r negativeM‖^2 ≤
          (Kblock*a.scale^(ε/2)) *
            eq25Cost (a.residue.natAbs:ℝ) (2^u) (2^p.2.1) (2^p.1) (2^v)
              (7/32) (f041CoprimePacketIndices a Tuv) Bν Ball) →
      normalization * f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p ≤
        K*a.scale^ε*f041D0 a (2^u₁.2) S +
          K*(1+Real.sqrt Kblock)*a.scale^(ε+(κ-15*σ)/2) := by
  let e := ε/2
  let δ := ε/4
  have he : 0 < e := by dsimp [e]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Kret,xret,hKret,hxret,hret⟩ := f041ActualBeta_rectangular_retained_return hη hε hσ hκ
  obtain ⟨Kratio,xratio,hKratio,_,hratio⟩ := f041ActualBeta_rectangular_return_cauchyRatio he hσ hκ
  obtain ⟨Kb,hKb,hcharts⟩ := f041ActualBeta_rectangular_charts hδ
  obtain ⟨Kz,hKz,hzero⟩ :=
    f041ActualBeta_zeroPoisson_sq_le_subpower (κ := κ+102) (by linarith) he
  obtain ⟨Kt,hKt,htail⟩ := f041Rectangular_tail_kernel_bounded hη
  obtain ⟨Kd,hKd,xd,_,hdiag⟩ := f041ActualW4Diagonal_rectangular_normalized hε (M := 1) (by norm_num)
  let Ke := Real.sqrt (2*(Kz+4*Kt^2)*(384*Kratio))
  have hKe : 0 ≤ Ke := Real.sqrt_nonneg _
  let Kextra := 2*Kb^2*Ke
  have hKextra : 0 ≤ Kextra := by dsimp [Kextra]; positivity
  let K := Kd+Kret+Kextra
  refine ⟨K,max xret (max xratio xd),by dsimp [K]; positivity,hxret.trans_le (le_max_left _ _),?_⟩
  intro B c₀ a ha j k d w sep b₁ b₂ i y t p₁ p₂ u₁ u₂ p hd hw hLam hSlice hp hRes hx Kblock hKblock
    H S β X J prefactor normalization hBlock
  let x := a.scale
  let T := ((f041BetaImage a k S i y H p).filter (fun q => q.1 ≠ 0)).filter
    (fun q => a.residue.natAbs.Coprime q.2)
  let D : ℝ := 2^p.1
  let A : ℝ := a.residue.natAbs
  let g := normalization
  let extra (q : F041BetaKey) := f041BetaPoissonZeroKernel a p q+f041BetaKernelPoissonTail a p q X
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hx2 : 2 ≤ x := (f041Physical_atom_caps ha hσ).1
  have hd' : 0 < d := dyadicCarrier_pos hd
  have hg : 0 ≤ g := by dsimp [g,normalization,prefactor]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; exact one_le_pow₀ (by norm_num)
  have he1 : 1 ≤ x^e := Real.one_le_rpow hx1 he.le
  have hC := f041Rectangular_modulus_cap ha hσ p hd' hSlice hp
  obtain ⟨charts,hchartSize,hLengths,hsum⟩ := hcharts ha hσ p hd hw hLam hSlice hp
  have hchart (s : Bool × ℕ × ℕ) (hs : s ∈ charts) :
      g*‖∑ q ∈ f041SignedDyadicBetaCarrier a k S i y H p (2^s.2.1) (2^s.2.2) s.1,
        β q*extra q‖ ≤ Ke*x^(e+(κ-15*σ)/2) := by
    let Y : ℝ := 2^s.2.1
    let Z : ℝ := 2^s.2.2
    let U := f041SignedDyadicBetaCarrier a k S i y H p Y Z s.1
    let mass := ∑ q ∈ U, ‖β q‖^2
    let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a U ν, ‖β q‖^2)
    let Ball := Real.sqrt mass
    let P := eq25Cost A Y (2^p.2.1) D Z (7/32) (f041CoprimePacketIndices a U) Bν Ball
    let Wz := ∑ q ∈ U, β q*f041BetaPoissonZeroKernel a p q
    let Wt := ∑ q ∈ U, β q*f041BetaKernelPoissonTail a p q X
    have hY : 0 < Y := by dsimp [Y]; positivity
    have hZ1 : 1 ≤ Z := by dsimp [Z]; exact one_le_pow₀ (by norm_num)
    have hZ : 0 < Z := zero_lt_one.trans_le hZ1
    have hmass : 0 ≤ mass := sum_nonneg fun _ _ => sq_nonneg _
    have hSize : 2*A*Y ≤ x^(κ+102) := by
      have hAc : A ≤ x^(1+κ) := ha.2.2.2.2.2.2.2.1
      calc
        _ ≤ x*x^(1+κ)*x^(100:ℝ) := by have hy := (hLengths s hs).1; gcongr
        _ = (x^(1:ℝ)*x^(1+κ))*x^(100:ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
          congr 1
          ring
    have hz : ‖Wz‖^2 ≤ Kz*x^e*D^2*Y*Z*mass :=
      hzero a k S i y p₁ t H p Y Z s.1 hRes hx0 hY.le hZ1 hSize
    have ht : ‖Wt‖^2 ≤ 4*Kt^2*x^e*D^2*Y*Z*mass := by
      have hsumb : ‖Wt‖ ≤ (∑ q ∈ U, ‖β q‖)*Kt := by
        refine (norm_sum_le _ _).trans ?_
        rw [sum_mul]
        exact sum_le_sum fun q _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (htail a p q hx1 hC) (norm_nonneg _)
      have hCS : (∑ q ∈ U, ‖β q‖)^2 ≤ (U.card:ℝ)*mass := by
        simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
          (sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun q => ‖β q‖))
      have hU : (U.card:ℝ) ≤ 4*Y*Z := signedDyadicBetaCarrier_card_le a k S i y H p Y Z s.1 hY.le hZ1
      have hDsq : 1 ≤ D^2 := one_le_pow₀ hD1
      calc
        _ ≤ ((∑ q ∈ U, ‖β q‖)*Kt)^2 := pow_le_pow_left₀ (norm_nonneg _) hsumb 2
        _ ≤ ((U.card:ℝ)*mass)*Kt^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hCS (sq_nonneg _)
        _ ≤ (4*Y*Z*mass)*Kt^2 := by gcongr
        _ = 4*Kt^2*1*1*Y*Z*mass := by ring
        _ ≤ _ := by gcongr
    have hzeroCost : D^2*Y*Z*mass ≤ P := by
      dsimp only [P,eq25Cost,Ball]
      rw [Real.sq_sqrt hmass]
      have hsum : 0 ≤ ∑ ν ∈ f041CoprimePacketIndices a U,
          ordinary25 A Y (2^p.2.1) D Z (7/32) ν*(Bν ν)^2 := by
        apply sum_nonneg
        intro ν _
        unfold ordinary25
        dsimp [A,D]
        positivity
      have hExc : 0 ≤ P3ZExceptionalSpectralPolynomial.exceptionalPolynomial Y (2^p.2.1) D Z (7/32) :=
        P3ZExceptionalSpectralPolynomial.exceptionalPolynomial_nonneg hY (by positivity) (by dsimp [D]; positivity) hZ
      rw [add_mul]
      linarith only [hsum,mul_nonneg hExc hmass]
    have hP : prefactor^2*P/(a.U^2/a.Q1)^4 ≤ (384*Kratio)*x^(e+κ-15*σ) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (hratio ha p Y Z s.1 hd hw hLam hSlice hp hRes hY hZ
        ((le_max_left xratio xd).trans ((le_max_right xret _).trans hx))).2
    have hModes : ‖Wz+Wt‖^2 ≤ (2*(Kz+4*Kt^2)*x^e)*P := by
      calc
        _ ≤ (‖Wz‖+‖Wt‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ ≤ 2*(‖Wz‖^2+‖Wt‖^2) := by nlinarith only [sq_nonneg (‖Wz‖-‖Wt‖)]
        _ ≤ 2*(Kz*x^e*D^2*Y*Z*mass+4*Kt^2*x^e*D^2*Y*Z*mass) := by gcongr
        _ = (2*(Kz+4*Kt^2)*x^e)*(D^2*Y*Z*mass) := by ring
        _ ≤ _ := by gcongr
    change g*‖∑ q ∈ U, β q*extra q‖ ≤ _
    simp only [extra,mul_add,sum_add_distrib]
    change g*‖Wz+Wt‖ ≤ _
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hSquare : (Ke*x^(e+(κ-15*σ)/2))^2 =
        (2*(Kz+4*Kt^2)*x^e)*((384*Kratio)*x^(e+κ-15*σ)) := by
      dsimp only [Ke]
      rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hx0.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (e+(κ-15*σ)/2)*(2:ℝ)=e+(e+κ-15*σ) by ring,Real.rpow_add hx0]
      ring
    rw [hSquare]
    calc
      _ = (prefactor^2/(a.U^2/a.Q1)^4)*‖Wz+Wt‖^2 := by dsimp only [g,normalization]; ring
      _ ≤ (prefactor^2/(a.U^2/a.Q1)^4)*((2*(Kz+4*Kt^2)*x^e)*P) :=
        mul_le_mul_of_nonneg_left hModes (by positivity)
      _ = (2*(Kz+4*Kt^2)*x^e)*(prefactor^2*P/(a.U^2/a.Q1)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  have hExtras : g*‖∑ q ∈ T, β q*extra q‖ ≤ Kextra*x^(ε+(κ-15*σ)/2) := by
    rw [hsum extra]
    calc
      _ ≤ ∑ s ∈ charts, g*‖∑ q ∈ f041SignedDyadicBetaCarrier a k S i y H p (2^s.2.1) (2^s.2.2) s.1,
          β q*extra q‖ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hg
      _ ≤ ∑ _ ∈ charts, Ke*x^(e+(κ-15*σ)/2) := sum_le_sum hchart
      _ = (charts.card:ℝ)*(Ke*x^(e+(κ-15*σ)/2)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 2*(Kb*x^δ)^2*(Ke*x^(e+(κ-15*σ)/2)) := by gcongr
      _ = _ := by
        calc
          _ = (2*Kb^2*Ke)*((x^δ)^2*x^(e+(κ-15*σ)/2)) := by ring
          _ = _ := by
            rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
            norm_num only [Nat.cast_ofNat]
            rw [show δ*2+(e+(κ-15*σ)/2)=ε+(κ-15*σ)/2 by dsimp [δ,e]; ring]
  let diag := f041ActualW4Diagonal a k S i y p₁ t H dyadicCutoff p
  let ret := ∑ q ∈ T, β q*f041BetaKernelCommonNonzeroPoisson a p q X
  let extras := ∑ q ∈ T, β q*extra q
  have hdia : g*‖diag‖ ≤ Kd*x^ε*f041D0 a (2^u₁.2) S := by
    have h := hdiag ha hσ dyadicCutoff p hd hw hLam hSlice hp
      (fun s => (abs_of_nonneg (dyadicCutoff_nonneg s)).symm ▸ dyadicCutoff_le_one s)
      ((le_max_right xratio xd).trans ((le_max_right xret _).trans hx))
    have hU : 0 < a.U := zero_lt_one.trans_le ha.1
    have hQ : 0 < a.Q1 := zero_lt_one.trans_le ha.2.2.1
    have hscale : 0 < (a.U^2/a.Q1)^2 := by positivity
    change prefactor*‖diag‖ ≤ Kd*x^ε*(a.U^2/a.Q1)^2*f041D0 a (2^u₁.2) S at h
    calc
      _ = (prefactor*‖diag‖)/(a.U^2/a.Q1)^2 := by dsimp only [g,normalization]; ring
      _ ≤ _ := (div_le_iff₀ hscale).2 (h.trans_eq (by ring))
  have hret' : g*‖ret‖ ≤ Kret*Real.sqrt Kblock*x^(ε+(κ-15*σ)/2) :=
    hret ha p hd hw hLam hSlice hp hRes ((le_max_left xret _).trans hx) Kblock hKblock hBlock
  have hexact : (f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p : ℂ) = diag+(ret+extras) := by
    have h := f041W4SmoothBlock_eq_diagonal_add_zero_add_retained_add_tail a k S i y p₁ t H p X
    change (f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p : ℂ) =
      diag+((∑ q ∈ T, β q*f041BetaPoissonZeroKernel a p q)+ret+
        ∑ q ∈ T, β q*f041BetaKernelPoissonTail a p q X) at h
    rw [h]
    simp only [extras,extra,mul_add,sum_add_distrib]
    ring
  have hineq :
      g*‖(f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p : ℂ)‖ ≤
        g*‖diag‖+g*‖ret‖+g*‖extras‖ := by
    rw [hexact]
    have h := (norm_add_le diag (ret+extras)).trans (add_le_add (le_refl _) (norm_add_le ret extras))
    have hh := mul_le_mul_of_nonneg_left h hg
    simpa only [mul_add,add_assoc] using hh
  have hD0 : 0 ≤ f041D0 a (2^u₁.2) S := by unfold f041D0; positivity
  calc
    _ ≤ g*‖(f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hg
    _ ≤ Kd*x^ε*f041D0 a (2^u₁.2) S +
          (Kret*Real.sqrt Kblock+Kextra)*x^(ε+(κ-15*σ)/2) := by
      refine (hineq.trans (add_le_add (add_le_add hdia hret') hExtras)).trans_eq ?_
      ring
    _ ≤ _ := by
      have hKd' : Kd ≤ K := by dsimp [K]; linarith
      have hKret' : Kret ≤ K := by dsimp [K]; linarith
      have hKextra' : Kextra ≤ K := by dsimp [K]; linarith
      have hcoeff : Kret*Real.sqrt Kblock+Kextra ≤ K*(1+Real.sqrt Kblock) := by
        calc
          _ ≤ K*Real.sqrt Kblock+K :=
            add_le_add (mul_le_mul_of_nonneg_right hKret' (Real.sqrt_nonneg _)) hKextra'
          _ = _ := by ring
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKd' (by positivity)) hD0)
        (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end
end ImbalancedChen.Part3.M001
