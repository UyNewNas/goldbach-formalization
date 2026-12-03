import ImbalancedChen.P3BM001ActualSquareE2W2Return
import Batteries.Tactic.OpenPrivate

/-! Assemble the four original E3 prefix endpoints from the actual W2
slices, then apply the existing native variation on the same cell. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter CommonIntervalFourier SpectralReturn25
open scoped BigOperators NNReal
open private f041SmoothPairs f041Y f041Z from ImbalancedChen.P3BM001ActualSquareE2Factors
open private f041OwnedSmoothCost_eventually from ImbalancedChen.P3BM001ActualSquareE2OwnedScale
open private f041FourierEnvelope_pos from ImbalancedChen.P3BM001ActualSquareE2Fourier
open private f041Physical_atom_caps from ImbalancedChen.P3BM001ActualSquareE2PhysicalCaps
open private log_count_le_rpow from ImbalancedChen.P3BM001ActualSquareE2W4RetainedAssembly

set_option maxHeartbeats 1600000 in
theorem f041ActualE3_cell_return {η ε σ κ : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hσ : 0 < σ) (hκ : 0 ≤ κ) :
    ∃ K x₀ : ℝ, 0 < K ∧ 1 < x₀ ∧
      ∀ {B : ℕ} {c₀ : ℝ} {a : MediumAtom}
        (_ha : MediumAdmissible B σ κ c₀ a)
        (j k d w sep : ℕ) (i : Fin 3)
        (_hd : d ∈ dyadicCarrier j) (_hw : w ∈ dyadicCarrier k)
        (_hLam : actualDispersionLambda a d w ≠ 0)
        (_hRes : a.residue ≠ 0) (_hx : x₀ ≤ a.scale)
        (Kblock : ℝ) (_hKblock : 0 ≤ Kblock),
      let H := actualSquareE2Cutoff a j k
      let T := a.U/(Real.log a.scale)^sep
      let lo := actualSquareE3CellLo a k i
      let hi := actualSquareE3CellHi a k H i
      let X := a.scale^η
      let P := f041SmoothPairs a
      let O := f041RoughOwnerBank a
      (∀ y ∈ RectangularAbel.rectangle lo hi, ∀ (b₁ b₂ : ℕ),
        (b₁ = y (.inl 1) ∨ b₁ = lo (.inl 1)-1) →
        (b₂ = y (.inl 2) ∨ b₂ = lo (.inl 2)-1) →
        ∀ (t : ZMod (f041FourierPeriod a)), ∀ u₂ ∈ O, ∀ u₁ ∈ O, ∀ p₂ ∈ P, ∀ p₁ ∈ P,
        ∀ p ∈ f041W4RectangularOccupiedBlocks a d (2^u₁.2) (2^u₂.2) (2^u₂.1) i,
        ∀ (u v r : ℕ) (negativeU negativeM : Bool),
        (commonBlock (f041CommonPoissonCutoff ((2:ℝ)^p.1) ((2:ℝ)^p.2.1) X) r).Nonempty →
        let S := (2:ℕ)^u₁.1
        let β := f041ActualBeta a k S i y p₁ t H p
        let Tuv := f041SignedDyadicBetaCarrier a k S i y H p (2^u) (2^v) negativeU
        let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a Tuv ν, ‖β q‖^2)
        let Ball := Real.sqrt (∑ q ∈ Tuv, ‖β q‖^2)
        ‖∑ q ∈ Tuv, β q * f041BetaKernelSignedPoissonBlock a p q X r negativeM‖^2 ≤
          (Kblock*a.scale^(ε/28)) *
            eq25Cost (a.residue.natAbs:ℝ) (2^u) (2^p.2.1) (2^p.1) (2^v)
              (7/32) (f041CoprimePacketIndices a Tuv) Bν Ball) →
      actualSquareE3BarePrefixMax a d k T H i ≤
        K*(a.U^2/a.Q1)*a.scale^ε *
          (a.scale^(-4*σ)+Real.sqrt (1+Real.sqrt Kblock)*a.scale^((κ-15*σ)/4)) ∧
      ‖actualSquareE3CellSource a d k T H i‖ ≤
        K*(a.U^2/a.Q1)*a.scale^ε *
          (a.scale^(-4*σ+5*κ)+Real.sqrt (1+Real.sqrt Kblock)*a.scale^((21*κ-15*σ)/4)) := by
  let e := ε/7
  let δ := e/2
  have he : 0 < e := by dsimp [e]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Ko := (1+2/(δ*Real.log 2))^2
  have hKo : 0 < Ko := by dsimp [Ko]; positivity
  obtain ⟨Kw,xw,hKw,hxw,hW2⟩ := f041W2RoughSlice_norm_le_rectangular_return hη he hσ hκ
  obtain ⟨xs,hxs⟩ := (f041OwnedSmoothCost_eventually he).exists_forall_of_atTop
  obtain ⟨Cv,hCv,hvar⟩ := exists_actualSquareE3CellSource_norm_le_barePrefixMax hκ he
  let Cb := 24*Kw*Ko^2/e
  have hCb : 0 < Cb := by dsimp [Cb]; positivity
  let K := Cb+Cv*Cb
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,max xw xs,hK,hxw.trans_le (le_max_left _ _),?_⟩
  intro B c₀ a ha j k d w sep i hd hw hLam hRes hxlarge Kblock hKblock
    H T lo hi X P O hBlock
  let x := a.scale
  let A := a.U^2/a.Q1
  let b := Real.sqrt (1+Real.sqrt Kblock)
  let budget := x^(-4*σ)+b*x^((κ-15*σ)/4)
  let M := Kw*A*x^e*budget
  let Bpref := Cb*A*x^(6*e)*budget
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hA : 0 < A :=
    div_pos (sq_pos_of_pos (zero_lt_one.trans_le ha.1)) (zero_lt_one.trans_le ha.2.2.1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbudget : 0 ≤ budget := by dsimp [budget]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBpref : 0 ≤ Bpref := by dsimp [Bpref]; positivity
  have hlogx : 1 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos (Real.exp 1)) ha.2.2.2.2.2.1.le
    rw [Real.log_exp] at hh
    exact (Real.one_le_exp_iff.mpr (by norm_num)).trans hh
  have hSmooth : (P.card:ℝ) ≤ x^e := by
    have hY : 0 ≤ f041Y a := by unfold f041Y; positivity
    have hsmall := hxs x ((le_max_right xw xs).trans hxlarge)
    have hcap (Q : ℝ) : ((actualSmoothSupport (f041Z a) (f041Y a) Q).card:ℝ) ≤ f041Y a := by
      have hsub : actualSmoothSupport (f041Z a) (f041Y a) Q ⊆ Icc 1 ⌊f041Y a⌋₊ := by
        intro n hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
          Nat.le_floor (mem_filter.mp hn).2.2⟩
      calc
        _ ≤ ((Icc 1 ⌊f041Y a⌋₊).card:ℝ) := by exact_mod_cast card_le_card hsub
        _ = (⌊f041Y a⌋₊:ℝ) := by rw [Nat.card_Icc]; simp
        _ ≤ _ := Nat.floor_le hY
    calc
      _ ≤ (f041Y a)^2 := by
        dsimp only [P,f041SmoothPairs]
        rw [card_product,Nat.cast_mul,pow_two]
        gcongr
        · exact hcap a.Q2
        · exact hcap a.Q3
      _ ≤ 5120*(f041Y a)^2*(Real.log x)^5 := by
        have hpow : 1 ≤ (Real.log x)^5 := one_le_pow₀ hlogx
        calc
          _ = 1*(f041Y a)^2*1 := by ring
          _ ≤ _ := by gcongr; norm_num
      _ ≤ _ := hsmall
  have hOwners : (O.card:ℝ) ≤ Ko*x^e := by
    obtain ⟨hx2,_,_,hQ2,hQ3⟩ := f041Physical_atom_caps ha hσ
    have hcap (Q : ℝ) (hQ0 : 0 ≤ Q) (hQ : Q ≤ x) :
        ((dyadicIndexCarrier ⌊2*Q⌋₊).card:ℝ) ≤ (1+2/(δ*Real.log 2))*x^δ := by
      have hn : (⌊2*Q⌋₊:ℝ) ≤ x^(2:ℝ) := by
        calc
          _ ≤ 2*Q := Nat.floor_le (by positivity)
          _ ≤ 2*x := by gcongr
          _ ≤ x*x := by gcongr
          _ = _ := by rw [Real.rpow_two,pow_two]
      unfold dyadicIndexCarrier
      rw [card_range,Nat.log2_eq_log_two]
      exact log_count_le_rpow hx1 (by norm_num) hδ hn
    dsimp only [O,f041RoughOwnerBank]
    rw [card_product,Nat.cast_mul]
    calc
      _ ≤ ((1+2/(δ*Real.log 2))*x^δ)*((1+2/(δ*Real.log 2))*x^δ) := by
        gcongr
        · exact hcap a.Q2 (zero_le_one.trans ha.2.2.2.1) hQ2
        · exact hcap a.Q3 (zero_le_one.trans ha.2.2.2.2.1) hQ3
      _ = _ := by
        dsimp only [Ko]
        rw [show e=δ+δ by dsimp [δ]; ring,Real.rpow_add hx0]
        ring
  have hFourier : (∑ t : ZMod (f041FourierPeriod a), f041FourierEnvelope _ t) ≤ (6/e)*x^e := by
    calc
      _ ≤ 2+Real.log (f041FourierPeriod a) := f041FourierEnvelope_sum_le _
      _ ≤ 6*Real.log x := f041FourierPeriod_log_bound hσ ha
      _ ≤ 6*(x^e/e) := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx0.le he) (by norm_num)
      _ = _ := by ring
  let W (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ) :=
    ∑ t : ZMod (f041FourierPeriod a), (f041FourierEnvelope _ t : ℂ) *
      ∑ u₂ ∈ O, ∑ u₁ ∈ O, ∑ p₂ ∈ P, ∑ p₁ ∈ P,
        f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂
  have hW (y : E2GridIndex → ℕ) (hy : y ∈ RectangularAbel.rectangle lo hi)
      (b₁ b₂ : ℕ) (hb₁ : b₁ = y (.inl 1) ∨ b₁ = lo (.inl 1)-1)
      (hb₂ : b₂ = y (.inl 2) ∨ b₂ = lo (.inl 2)-1) :
      ‖W y b₁ b₂‖ ≤ (6/e)*x^e*((Ko*x^e)^2*(x^e)^2*M) := by
    let f (t : ZMod (f041FourierPeriod a)) (p₁ p₂ u₁ u₂ : ℕ × ℕ) :=
      f041W2RoughSlice a d k sep H i y b₁ b₂ t p₁ p₂ u₁ u₂
    have hsingle (t : ZMod (f041FourierPeriod a)) (u₂ : ℕ × ℕ) (hu₂ : u₂ ∈ O)
        (u₁ : ℕ × ℕ) (hu₁ : u₁ ∈ O) (p₂ : ℕ × ℕ) (hp₂ : p₂ ∈ P)
        (p₁ : ℕ × ℕ) (hp₁ : p₁ ∈ P) : ‖f t p₁ p₂ u₁ u₂‖ ≤ M := by
      exact hW2 ha hd hw hLam hRes ((le_max_left xw xs).trans hxlarge) Kblock hKblock
        (by simpa only [show e/4=ε/28 by dsimp [e]; ring] using
          hBlock y hy b₁ b₂ hb₁ hb₂ t u₂ hu₂ u₁ hu₁ p₂ hp₂ p₁ hp₁)
    have hsum (t : ZMod (f041FourierPeriod a)) :
        ‖∑ u₂ ∈ O, ∑ u₁ ∈ O, ∑ p₂ ∈ P, ∑ p₁ ∈ P, f t p₁ p₂ u₁ u₂‖ ≤
          (Ko*x^e)^2*(x^e)^2*M := by
      calc
        _ ≤ ∑ u₂ ∈ O, ∑ u₁ ∈ O, ∑ p₂ ∈ P, ∑ p₁ ∈ P, ‖f t p₁ p₂ u₁ u₂‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
              (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)))
        _ ≤ ∑ _ ∈ O, ∑ _ ∈ O, ∑ _ ∈ P, ∑ _ ∈ P, M :=
          sum_le_sum fun u₂ hu₂ => sum_le_sum fun u₁ hu₁ => sum_le_sum fun p₂ hp₂ =>
            sum_le_sum fun p₁ hp₁ => hsingle t u₂ hu₂ u₁ hu₁ p₂ hp₂ p₁ hp₁
        _ = (O.card:ℝ)^2*(P.card:ℝ)^2*M := by simp only [sum_const,nsmul_eq_mul]; ring
        _ ≤ _ := by gcongr
    dsimp only [W]
    calc
      _ ≤ ∑ t : ZMod (f041FourierPeriod a), f041FourierEnvelope _ t*((Ko*x^e)^2*(x^e)^2*M) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (f041FourierEnvelope_pos _ t)]
        exact mul_le_mul_of_nonneg_left (hsum t) (f041FourierEnvelope_pos _ t).le
      _ ≤ _ := by rw [← sum_mul]; gcongr
  have hprefix (y : E2GridIndex → ℕ) (hy : y ∈ RectangularAbel.rectangle lo hi) :
      ‖∑ z ∈ RectangularAbel.rectangle lo y,
        E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
          (actualSquareE3BoxCoefficient a d) z‖ ≤ Bpref := by
    have h := actualSquareE3_prefix_eq_four_owned_W2 ha hd sep i y hy
    change (∑ z ∈ RectangularAbel.rectangle lo y,
        E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
          (actualSquareE3BoxCoefficient a d) z) =
      (W y (y (.inl 1)) (y (.inl 2)) - W y (lo (.inl 1)-1) (y (.inl 2))) -
      (W y (y (.inl 1)) (lo (.inl 2)-1) - W y (lo (.inl 1)-1) (lo (.inl 2)-1)) at h
    rw [h]
    let C := (6/e)*x^e*((Ko*x^e)^2*(x^e)^2*M)
    calc
      _ ≤ (‖W y (y (.inl 1)) (y (.inl 2))‖+‖W y (lo (.inl 1)-1) (y (.inl 2))‖)+
          (‖W y (y (.inl 1)) (lo (.inl 2)-1)‖+‖W y (lo (.inl 1)-1) (lo (.inl 2)-1)‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
      _ ≤ 4*C := by
        have hh₁ : ‖W y (y (.inl 1)) (y (.inl 2))‖ ≤ C := hW y hy _ _ (Or.inl rfl) (Or.inl rfl)
        have hh₂ : ‖W y (lo (.inl 1)-1) (y (.inl 2))‖ ≤ C := hW y hy _ _ (Or.inr rfl) (Or.inl rfl)
        have hh₃ : ‖W y (y (.inl 1)) (lo (.inl 2)-1)‖ ≤ C := hW y hy _ _ (Or.inl rfl) (Or.inr rfl)
        have hh₄ : ‖W y (lo (.inl 1)-1) (lo (.inl 2)-1)‖ ≤ C := hW y hy _ _ (Or.inr rfl) (Or.inr rfl)
        linarith only [hh₁,hh₂,hh₃,hh₄]
      _ = _ := by
        dsimp only [C,Bpref,Cb,M]
        rw [show x^(6*e) = x^e*x^e*x^e*x^e*x^e*x^e by
          rw [← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0,
            ← Real.rpow_add hx0,← Real.rpow_add hx0]
          congr 1
          ring]
        ring
  have hMax : actualSquareE3BarePrefixMax a d k T H i ≤ Bpref := by
    let cap : NNReal := ⟨Bpref,hBpref⟩
    unfold actualSquareE3BarePrefixMax
    change ((Finset.sup (RectangularAbel.rectangle lo hi) (fun y =>
      ‖∑ z ∈ RectangularAbel.rectangle lo y,
        E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
          (actualSquareE3BoxCoefficient a d) z‖₊) : NNReal) : ℝ) ≤ cap
    exact_mod_cast (Finset.sup_le (fun y hy => (show _ ≤ cap from by exact_mod_cast hprefix y hy)))
  constructor
  · refine hMax.trans ?_
    dsimp only [Bpref,budget,b]
    have hCK : Cb ≤ K := by dsimp only [K]; exact le_add_of_nonneg_right (by positivity)
    have hpower : x^(6*e) ≤ x^ε :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [e]; linarith)
    gcongr
  · refine (hvar B σ c₀ a ha j k d hd T i).trans ?_
    have hpower (r : ℝ) : x^(5*κ+e)*x^(6*e)*x^r = x^ε*x^(r+5*κ) := by
      rw [← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0]
      congr 1
      dsimp [e]
      ring
    have hbudgetVar : x^(5*κ+e)*x^(6*e)*budget =
        x^ε*(x^(-4*σ+5*κ)+b*x^((21*κ-15*σ)/4)) := by
      dsimp only [budget]
      rw [mul_add,mul_add,show x^(5*κ+e)*x^(6*e)*(b*x^((κ-15*σ)/4)) =
        b*(x^(5*κ+e)*x^(6*e)*x^((κ-15*σ)/4)) by ring,hpower,hpower,
        show (κ-15*σ)/4+5*κ=(21*κ-15*σ)/4 by ring]
      ring
    calc
      _ ≤ (Cv*x^(5*κ+e))*Bpref := mul_le_mul_of_nonneg_left hMax (by positivity)
      _ = (Cv*Cb)*A*(x^(5*κ+e)*x^(6*e)*budget) := by dsimp only [Bpref]; ring
      _ = (Cv*Cb)*A*x^ε*(x^(-4*σ+5*κ)+b*x^((21*κ-15*σ)/4)) := by rw [hbudgetVar]; ring
      _ ≤ _ := by
        have hCK : Cv*Cb ≤ K := by dsimp only [K]; exact le_add_of_nonneg_left hCb.le
        gcongr

end
end ImbalancedChen.Part3.M001
