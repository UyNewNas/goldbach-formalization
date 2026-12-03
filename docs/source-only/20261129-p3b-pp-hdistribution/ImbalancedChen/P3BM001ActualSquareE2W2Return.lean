import ImbalancedChen.P3BM001ActualSquareE2W4FullReturn
import Batteries.Tactic.OpenPrivate

/-! Return the full W4 estimate through the literal rectangular Cauchy
inequalities. The normalization and the finite block count are those of
the actual rough W2 slice. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier CommonSmoothCutoff SpectralReturn25
open scoped BigOperators
open private e3CellQlo e3UpdateQ from ImbalancedChen.P3BM001ActualSquareE2Rectangles
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private log_count_le_rpow f041Rectangular_modulus_cap from
  ImbalancedChen.P3BM001ActualSquareE2W4RetainedAssembly

set_option maxHeartbeats 1500000 in
theorem f041W2RoughSlice_norm_le_rectangular_return {η ε σ κ : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hσ : 0 < σ) (hκ : 0 ≤ κ) :
    ∃ K x₀ : ℝ, 0 < K ∧ 1 < x₀ ∧
      ∀ {B : ℕ} {c₀ : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B σ κ c₀ a)
        {j k d w sep b₁ b₂ : ℕ} {i : Fin 3} {y : E2GridIndex → ℕ}
        {t : ZMod (f041FourierPeriod a)} {p₁ p₂ u₁ u₂ : ℕ × ℕ}
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hRes : a.residue ≠ 0) (_hx : x₀ ≤ a.scale)
        (Kblock : ℝ) (_hKblock : 0 ≤ Kblock),
      let H := actualSquareE2Cutoff a j k
      let S := (2:ℕ)^u₁.1
      let blocks := f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i
      let X := a.scale^η
      (∀ p ∈ blocks, ∀ (u v r : ℕ) (negativeU negativeM : Bool),
        (commonBlock (f041CommonPoissonCutoff ((2:ℝ)^p.1) ((2:ℝ)^p.2.1) X) r).Nonempty →
        let β := f041ActualBeta a k S i y p₁ t H p
        let Tuv := f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU
        let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a Tuv ν, ‖β q‖^2)
        let Ball := Real.sqrt (∑ q ∈ Tuv, ‖β q‖^2)
        ‖∑ q ∈ Tuv, β q * f041BetaKernelSignedPoissonBlock a p q X r negativeM‖^2 ≤
          (Kblock*a.scale^(ε/4)) *
            eq25Cost (a.residue.natAbs:ℝ) (2^u) (2^p.2.1) (2^p.1) (2^v)
              (7/32) (f041CoprimePacketIndices a Tuv) Bν Ball) →
      ‖f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂‖ ≤
        K*(a.U^2/a.Q1)*a.scale^ε *
          (a.scale^(-4*σ)+Real.sqrt (1+Real.sqrt Kblock)*a.scale^((κ-15*σ)/4)) := by
  let e := ε/2
  let δ := e/3
  have he : 0 < e := by dsimp [e]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Kw,x₀,hKw,hx₀,hW4⟩ := f041ActualW4_rectangular_return hη he hσ hκ
  obtain ⟨Kc,hKc,hCauchy⟩ := f041W2RoughSlice_le_smoothW4 he
  let Kb := (1+8/(δ*Real.log 2))^3
  have hKb : 0 < Kb := by dsimp [Kb]; positivity
  let Ksq := 32*Kc*Kb*Kw/e
  have hKsq : 0 < Ksq := by dsimp [Ksq]; positivity
  refine ⟨Real.sqrt Ksq,x₀,Real.sqrt_pos.2 hKsq,hx₀,?_⟩
  intro B c₀ a ha j k d w sep b₁ b₂ i y t p₁ p₂ u₁ u₂
    hd hw hLam hRes hxlarge Kblock hKblock H S blocks X hBlock
  let x := a.scale
  let U := a.U
  let Q := a.Q1
  let R := (2:ℕ)^u₁.2
  let R' := (2:ℕ)^u₂.2
  let S' := (2:ℕ)^u₂.1
  let v := f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂
  let A := U^2/Q
  let Bfactor := Real.sqrt (1+Real.sqrt Kblock)
  let budget := x^(-4*σ)+Bfactor*x^((κ-15*σ)/4)
  have hU : 0 < U := zero_lt_one.trans_le ha.1
  have hQ : 0 < Q := zero_lt_one.trans_le ha.2.2.1
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hA : 0 < A := by dsimp only [A]; positivity
  change ‖v‖ ≤ Real.sqrt Ksq*A*x^ε*budget
  by_cases hv : v = 0
  · rw [hv,norm_zero]
    dsimp only [budget,Bfactor]
    positivity
  have hslic : f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂ ≠ 0 := hv
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : 0 < R' := by dsimp [R']; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hS' : 0 < S' := by dsimp [S']; positivity
  have hd' : 0 < d := dyadicCarrier_pos hd
  obtain ⟨z,hz,_,_,_,_⟩ := f041W2RoughSlice_nonzero_factors hslic
  obtain ⟨hzs,hzr⟩ := mem_product.mp hz
  obtain ⟨hRcap,hScap⟩ := f041OccupiedRoughBlock_cap a R S
    ⟨z.2,by simpa only [R,dyadicCarrier,pow_succ,Nat.mul_comm] using hzr⟩
    ⟨z.1,by simpa only [S,dyadicCarrier,pow_succ,Nat.mul_comm] using hzs⟩
  obtain ⟨hx2,hUx,_,_,hQ3x⟩ := f041Physical_atom_caps ha hσ
  let P := U^2/(Q^2*(2:ℝ)^u₁.2*(2:ℝ)^u₂.2*((2:ℝ)^u₁.1)^2*(2:ℝ)^u₂.1)
  let g := P/A^2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  let q₀ := actualSquareE3CellLo a k i (.inl 0)
  have hqbase : Q/2 ≤ (q₀:ℝ) := by
    dsimp only [q₀,actualSquareE3CellLo,e3UpdateQ,if_pos rfl,Q]
    fin_cases i
    · exact Nat.le_ceil _
    · change a.Q1/2 ≤ ((⌊a.Q1⌋₊+1:ℕ):ℝ)
      push_cast
      exact (show a.Q1/2 ≤ a.Q1 by linarith).trans (Nat.lt_floor_add_one _).le
    · change a.Q1/2 ≤ ((⌊2*a.Q1⌋₊+1:ℕ):ℝ)
      push_cast
      exact (show a.Q1/2 ≤ 2*a.Q1 by linarith).trans (Nat.lt_floor_add_one _).le
  have hqpos : 0 < (q₀:ℝ) := (by positivity : 0 < Q/2).trans_le hqbase
  have hqposN : 0 < q₀ := by exact_mod_cast hqpos
  have hqratio : Q/(q₀:ℝ) ≤ 2 := (div_le_iff₀ hqpos).mpr (by linarith)
  have hqratio2 : (Q/(q₀:ℝ))^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (div_nonneg hQ.le hqpos.le) hqratio 2
    norm_num at h
    exact h
  have hlog := Real.log_le_rpow_div hx0.le he
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  let W4 (p : F041W4Block) := f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p
  have hW4zero (p : F041W4Block) : 0 ≤ W4 p := by
    apply sum_nonneg
    intro w _
    exact mul_nonneg (mul_nonneg (dyadicCutoff_nonneg _) (dyadicCutoff_nonneg _)) (sq_nonneg _)
  have hsum0 : 0 ≤ ∑ p ∈ blocks, W4 p := sum_nonneg fun p _ => hW4zero p
  have hraw :=
    hCauchy a ha hσ d k sep q₀ b₁ b₂ H i y t p₁ p₂ u₁ u₂ dyadicCutoff dyadicCutoff_nonneg
      (fun z hz₁ hz₂ => (dyadicCutoff_eq_one ⟨hz₁,hz₂⟩).ge) hd' hqposN le_rfl
  have hscale : ‖v‖^2 ≤ (4*Kc*x^e*Real.log x)*P*(∑ p ∈ blocks,W4 p) := by
    change ‖v‖^2 ≤ (Kc*x^e*U^2*Real.log x/((q₀:ℝ)^2*(2:ℝ)^u₁.2*(2:ℝ)^u₂.2*((2:ℝ)^u₁.1)^2*(2:ℝ)^u₂.1))*(∑ p ∈ blocks,W4 p) at hraw
    refine hraw.trans ?_
    calc
      _ = ((Kc*x^e*Real.log x)*(Q/(q₀:ℝ))^2*P)*(∑ p ∈ blocks,W4 p) := by
        dsimp only [P]
        field_simp [hQ.ne',hqpos.ne']
      _ ≤ ((Kc*x^e*Real.log x)*4*P)*(∑ p ∈ blocks,W4 p) := by gcongr
      _ = _ := by ring
  have hD0 : f041D0 a R S ≤ 8*x^(-8*σ) := by
    have hxPow : x^(1-8*σ)/x = x^(-8*σ) := by
      rw [show 1-8*σ=-8*σ+1 by ring,Real.rpow_add hx0,Real.rpow_one]
      field_simp [hx0.ne']
    unfold f041D0
    calc
      _ ≤ U^2*(2*a.Q3)^2*(2*a.Q2)/x := by gcongr
      _ = 8*(a.U^2*a.Q2*a.Q3^2)/x := by dsimp [U]; ring
      _ ≤ 8*x^(1-8*σ)/x := by gcongr; exact ha.2.2.2.2.2.2.2.2.2.1.le
      _ = _ := by rw [mul_div_assoc,hxPow]
  have hcard : (blocks.card:ℝ) ≤ Kb*x^e := by
    let L : ℕ := ⌊x^(8:ℝ)⌋₊
    let E := range (Nat.log 2 L+1)
    have h8 : 8 ≤ x^(3:ℕ) := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 3
      norm_num at hh
      exact hh
    have hrx : (R:ℝ) ≤ 2*x :=
      hRcap.trans (mul_le_mul_of_nonneg_left hQ3x (by norm_num))
    have hxb : x^(8:ℝ) = x^(8:ℕ) := Real.rpow_natCast x 8
    have hpow (m : ℕ) (hm : m ≤ 8) : x^m ≤ x^(8:ℝ) := by
      rw [hxb]
      exact pow_le_pow_right₀ hx1 hm
    have index_mem (r : ℕ) (hr : (2:ℝ)^r ≤ x^(8:ℝ)) : r ∈ E := by
      have hn : (2:ℕ)^r ≤ L := Nat.le_floor (by exact_mod_cast hr)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hn))
    have hsub : blocks ⊆ E ×ˢ (E ×ˢ E) := by
      intro p hp
      obtain ⟨hdp,_,hfp⟩ :=
        f041RectangularOccupiedW4_caps ha d R R' S' i hd' hR hR' hS' p hp
      have hD : (2:ℝ)^p.1 ≤ x^(8:ℝ) := by
        calc
          _ ≤ 4*U*R := hdp
          _ ≤ 4*x*(2*x) := by gcongr
          _ = 8*x^2 := by ring
          _ ≤ x^3*x^2 := by gcongr
          _ = x^(5:ℕ) := by ring
          _ ≤ _ := hpow 5 (by decide)
      have hF : (2:ℝ)^p.2.2 ≤ x^(8:ℝ) := by
        calc
          _ ≤ 4*a.U/a.Q1 := hfp
          _ ≤ 4*a.U := div_le_self (by positivity) ha.2.2.1
          _ ≤ 4*x := by gcongr
          _ ≤ x^3*x := by gcongr; linarith
          _ = x^(4:ℕ) := by ring
          _ ≤ _ := hpow 4 (by decide)
      exact mem_product.mpr ⟨index_mem _ hD,mem_product.mpr
        ⟨index_mem _ (f041Rectangular_modulus_cap ha hσ p hd' hslic hp),index_mem _ hF⟩⟩
    have hE : (E.card:ℝ) ≤ (1+8/(δ*Real.log 2))*x^δ := by
      rw [card_range]
      exact log_count_le_rpow hx1 (by norm_num) hδ (Nat.floor_le (by positivity))
    calc
      _ ≤ ((E ×ˢ (E ×ˢ E)).card:ℝ) := by exact_mod_cast card_le_card hsub
      _ = (E.card:ℝ)^3 := by simp only [card_product,Nat.cast_mul,pow_succ,pow_zero]; ring
      _ ≤ ((1+8/(δ*Real.log 2))*x^δ)^3 := by gcongr
      _ = _ := by
        rw [mul_pow,← Real.rpow_mul_natCast hx0.le]
        norm_num only [Nat.cast_ofNat]
        rw [show δ*3=e by dsimp [δ]; ring]
  let boxBudget := x^(-8*σ)+(1+Real.sqrt Kblock)*x^((κ-15*σ)/2)
  have hbox0 : 0 ≤ boxBudget := by dsimp [boxBudget]; positivity
  have hsingle (p : F041W4Block) (hp : p ∈ blocks) :
      g*W4 p ≤ 8*Kw*x^e*boxBudget := by
    have h := hW4 ha p hd hw hLam hslic hp hRes hxlarge Kblock hKblock
      (by simpa only [show e/2=ε/4 by dsimp [e]; ring] using hBlock p hp)
    change g*W4 p ≤ Kw*x^e*f041D0 a R S+Kw*(1+Real.sqrt Kblock)*x^(e+(κ-15*σ)/2) at h
    refine h.trans ?_
    rw [Real.rpow_add hx0]
    calc
      _ ≤ Kw*x^e*(8*x^(-8*σ))+Kw*(1+Real.sqrt Kblock)*(x^e*x^((κ-15*σ)/2)) := by gcongr
      _ ≤ _ := by
        dsimp only [boxBudget]
        have hn : 0 ≤ Kw*(1+Real.sqrt Kblock)*(x^e*x^((κ-15*σ)/2)) := by positivity
        nlinarith only [hn]
  have hsum : ∑ p ∈ blocks,g*W4 p ≤ (Kb*x^e)*(8*Kw*x^e*boxBudget) := by
    calc
      _ ≤ ∑ _ ∈ blocks,8*Kw*x^e*boxBudget := sum_le_sum hsingle
      _ = (blocks.card:ℝ)*(8*Kw*x^e*boxBudget) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hsumNorm0 : 0 ≤ ∑ p ∈ blocks, g*W4 p := sum_nonneg fun p _ => mul_nonneg hg (hW4zero p)
  have hsq : ‖v‖^2 ≤ Ksq*A^2*x^(2*ε)*boxBudget := by
    refine hscale.trans ?_
    calc
      _ = ((4*Kc*x^e*Real.log x)*A^2)*(∑ p ∈ blocks, g*W4 p) := by
        rw [← mul_sum]
        dsimp only [g]
        field_simp [hA.ne']
      _ ≤ ((4*Kc*x^e*(x^e/e))*A^2)*((Kb*x^e)*(8*Kw*x^e*boxBudget)) := by gcongr
      _ = Ksq*A^2*(x^e*x^e*x^e*x^e)*boxBudget := by dsimp only [Ksq]; ring
      _ = _ := by
        rw [← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0,
          show e+e+e+e=2*ε by dsimp [e]; ring]
  have hbudget : boxBudget ≤ budget^2 := by
    have hfirst : (x^(-4*σ))^2 = x^(-8*σ) := by
      rw [← Real.rpow_mul_natCast hx0.le]; norm_num only [Nat.cast_ofNat]
      rw [show (-4*σ)*2=-8*σ by ring]
    have hsecond : (Bfactor*x^((κ-15*σ)/4))^2 =
        (1+Real.sqrt Kblock)*x^((κ-15*σ)/2) := by
      rw [mul_pow,show Bfactor^2=1+Real.sqrt Kblock from Real.sq_sqrt (by positivity)]
      rw [← Real.rpow_mul_natCast hx0.le]
      norm_num only [Nat.cast_ofNat]
      rw [show ((κ-15*σ)/4)*2=(κ-15*σ)/2 by ring]
    dsimp only [boxBudget,budget]
    rw [← hfirst,← hsecond]
    nlinarith only [show 0 ≤ x^(-4*σ)*(Bfactor*x^((κ-15*σ)/4)) by positivity]
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [budget,Bfactor]; positivity)).mp
  refine (hsq.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hKsq.le,← Real.rpow_mul_natCast hx0.le]
  norm_num only [Nat.cast_ofNat]
  rw [show ε*2=2*ε by ring]

end
end ImbalancedChen.Part3.M001
