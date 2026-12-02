import ImbalancedChen.P3BM001ActualSquareE2W4Multiplicity
import ImbalancedChen.P3BM001F041DiagonalCount

/-! F041, frozen ana:W4-expansion. Consume the verified signed equal
product count on the literal active beta fibres.  The crossed s labels,
both f signs and the original smooth reciprocal kernel are retained. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private f041BetaActiveFibre from ImbalancedChen.P3BM001ActualSquareE2W4Multiplicity
open private f041W4LabelWeight_norm_le from ImbalancedChen.P3BM001ActualSquareE2W4Beta
open private f041W4SignedBlock from ImbalancedChen.P3BM001ActualSquareE2W4Smooth
open private reciprocalAt reciprocalAt_eq from ImbalancedChen.Part3E3FixedDTransport

private def f041ActiveDiagonalMap (H : ℝ) (v : F041BetaLabel) :
    ((ℕ × ℤ) × (ℕ × ℤ)) × ℤ :=
  (((v.2.1.1,f041W4H H v.1),(v.1.1,f041W4H H v.2.1)),v.2.2)

private theorem f041ActiveDiagonalMap_injective (H : ℝ) :
    Function.Injective (f041ActiveDiagonalMap H) := by
  intro v w he
  have hs₁ := congrArg (fun z => z.1.1.1) he
  have hs₂ := congrArg (fun z => z.1.2.1) he
  have hh₁ := congrArg (fun z => z.1.1.2) he
  have hh₂ := congrArg (fun z => z.1.2.2) he
  have hf := congrArg Prod.snd he
  change v.2.1.1 = w.2.1.1 at hs₁
  change v.1.1 = w.1.1 at hs₂
  change f041W4H H v.1 = f041W4H H w.1 at hh₁
  change f041W4H H v.2.1 = f041W4H H w.2.1 at hh₂
  change v.2.2 = w.2.2 at hf
  have hj₁ : v.1.2 = w.1.2 := by unfold f041W4H at hh₁; omega
  have hj₂ : v.2.1.2 = w.2.1.2 := by unfold f041W4H at hh₂; omega
  exact Prod.ext (Prod.ext hs₂ hj₁) (Prod.ext (Prod.ext hs₁ hj₂) hf)

private theorem f041ActiveGate_mem_diagonalFrequency
    (a : MediumAtom) (H : ℝ) (l : ℕ × ℕ)
    (hg : f041W4ActiveGate a H l) :
    f041W4H H l ∈ f041DiagonalFrequency ⌊H⌋₊ := by
  have ha : ((f041W4H H l).natAbs:ℝ) = |(f041W4H H l:ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (f041W4H H l))
  have hcap : (f041W4H H l).natAbs ≤ ⌊H⌋₊ :=
    Nat.le_floor (ha.trans_le hg.2.2)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hg.2.1⟩

private def f041ActiveDiagonalLabels (a : MediumAtom) (k S : ℕ) (i : Fin 3)
    (y : E2GridIndex → ℕ) (H : ℝ) (p : F041W4Block) : Finset F041BetaLabel :=
  (f041BetaActiveLabels a k S i y H p).filter (fun v => (f041BetaKey H v).1 = 0)

private theorem f041ActiveDiagonalLabels_card_le
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) :
    (f041ActiveDiagonalLabels a k S i y H p).card ≤
      (f041DiagonalPairs S ⌊H⌋₊).card * (f041W4SignedBlock p.2.2).card := by
  have hcard : (f041ActiveDiagonalLabels a k S i y H p).card ≤
      (f041DiagonalPairs S ⌊H⌋₊ ×ˢ f041W4SignedBlock p.2.2).card := by
    apply card_le_card_of_injOn (f041ActiveDiagonalMap H)
    · intro v hv
      obtain ⟨hv,hzero⟩ := mem_filter.mp hv
      obtain ⟨hv,hgate⟩ := mem_filter.mp hv
      have h := mem_product.mp hv
      have h' := mem_product.mp h.2
      have hs₂ := (mem_inter.mp (mem_product.mp h.1).1).2
      have hs₁ := (mem_inter.mp (mem_product.mp h'.1).1).2
      have hdiag := (f041BetaKey_zero_iff_diagonal a k S i y H p v hv).mp hzero
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨hs₁,f041ActiveGate_mem_diagonalFrequency a H v.1 hgate.1⟩,
        mem_product.mpr ⟨hs₂,f041ActiveGate_mem_diagonalFrequency a H v.2.1 hgate.2⟩⟩,?_⟩,h'.2⟩
      change (v.2.1.1:ℤ)*f041W4H H v.1 = (v.1.1:ℤ)*f041W4H H v.2.1
      linarith only [hdiag, mul_comm (v.2.1.1:ℤ) (f041W4H H v.1),
        mul_comm (v.1.1:ℤ) (f041W4H H v.2.1)]
    · exact (f041ActiveDiagonalMap_injective H).injOn
  simpa only [card_product] using hcard

private theorem f041W4SignedBlock_card_le (j : ℕ) :
    (f041W4SignedBlock j).card ≤ 2*2^j := by
  have hc : (f041W4SignedBlock j).card ≤
      (dyadicCarrier j ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun f : ℤ => (f.natAbs,decide (f < 0)))
    · intro f hf
      exact mem_product.mpr ⟨(mem_filter.mp hf).2,mem_univ _⟩
    · intro f hf g hg he
      have habs := congrArg Prod.fst he
      have hsign := congrArg Prod.snd he
      change f.natAbs = g.natAbs at habs
      change decide (f < 0) = decide (g < 0) at hsign
      by_cases h : f < 0 <;> by_cases h' : g < 0 <;>
        simp [h,h'] at hsign <;> omega
  calc
    _ ≤ _ := hc
    _ = _ := by
      simp only [card_product,card_univ,Fintype.card_bool,dyadicCarrier,Nat.card_Ico,pow_succ]
      omega

/-- The actual beta diagonal has precisely the signed product-count invoice.
The sum is over the original beta image, including any zero coefficients. -/
theorem f041ActualBeta_diagonalL1_le
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a)
    (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
    (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block) (hS : 0 < S) :
    (∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 = 0),
      ‖f041ActualBeta a k S i y p₁ t H p z‖) ≤
      ((f041DiagonalPairs S ⌊H⌋₊).card:ℝ)*(2*(2:ℝ)^p.2.2) := by
  let E := f041ActiveDiagonalLabels a k S i y H p
  let Z := (f041BetaImage a k S i y H p).filter (fun z => z.1 = 0)
  let J (z : F041BetaKey) := f041ActualBeta a k S i y p₁ t H p z
  have hm : ∀ v ∈ E, f041BetaKey H v ∈ Z := by
    intro v hv
    obtain ⟨hv,hz⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hv).1,hz⟩
  have hnorm (z : F041BetaKey) (hz : z ∈ Z) :
      ‖J z‖ ≤ ∑ _v ∈ E.filter (fun v => f041BetaKey H v = z), (1:ℝ) := by
    have heq : f041BetaActiveFibre a k S i y H p z =
        E.filter (fun v => f041BetaKey H v = z) := by
      ext v
      simp only [f041BetaActiveFibre,E,f041ActiveDiagonalLabels,mem_filter]
      constructor
      · rintro ⟨hv,he⟩
        exact ⟨⟨hv,he ▸ (mem_filter.mp hz).2⟩,he⟩
      · rintro ⟨⟨hv,_⟩,he⟩
        exact ⟨hv,he⟩
    dsimp only [J]
    rw [f041ActualBeta_eq_active,heq]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro v hv
    have hh := mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).1
    unfold f041BetaWeight
    rw [norm_mul,norm_star]
    simpa only [one_mul] using mul_le_mul
      (f041W4LabelWeight_norm_le ha k S i y p₁ t H _ hh.1 hS)
      (f041W4LabelWeight_norm_le ha k S i y p₁ t H _ (mem_product.mp hh.2).1 hS)
      (norm_nonneg _) zero_le_one
  have hcard : E.card ≤ (f041DiagonalPairs S ⌊H⌋₊).card * (2*2^p.2.2) :=
    (f041ActiveDiagonalLabels_card_le a k S i y H p).trans
      (Nat.mul_le_mul_left _ (f041W4SignedBlock_card_le p.2.2))
  calc
    _ ≤ ∑ z ∈ Z, ∑ _v ∈ E.filter (fun v => f041BetaKey H v = z), (1:ℝ) :=
      sum_le_sum hnorm
    _ = ∑ _v ∈ E, (1:ℝ) := sum_fiberwise_of_maps_to hm _
    _ = (E.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

private theorem f041SmoothCarrier_card_le (j : ℕ) :
    ((smoothMajorantCarrier ((2:ℝ)^j)).card:ℝ) ≤ 5*(2:ℝ)^j := by
  unfold smoothMajorantCarrier
  rw [Nat.card_Icc]
  have h : (⌊5*(2:ℝ)^j/2⌋₊:ℝ) ≤ 5*(2:ℝ)^j/2 := Nat.floor_le (by positivity)
  have h1 : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (⌊5*(2:ℝ)^j/2⌋₊:ℝ)+1 := by exact_mod_cast (Nat.sub_le (⌊5*(2:ℝ)^j/2⌋₊+1) ⌈(2:ℝ)^j/2⌉₊)
    _ ≤ _ := by linarith

/-- The fixed smooth weight and exact reciprocal character give a uniform
bound on the literal kernel. No condition on the arithmetic beta is added. -/
theorem f041BetaKernel_norm_le
    (a : MediumAtom) (psi : ℝ → ℝ) (p : F041W4Block) (z : F041BetaKey)
    (M : ℝ) (hM : 0 ≤ M) (hpsi : ∀ u : ℝ, |psi u| ≤ M) :
    ‖f041BetaKernel a psi p z‖ ≤
      25*M^2*(2:ℝ)^p.1*(2:ℝ)^p.2.1 := by
  let A := smoothMajorantCarrier ((2:ℝ)^p.1)
  let C := smoothMajorantCarrier ((2:ℝ)^p.2.1)
  unfold f041BetaKernel
  calc
    _ ≤ ∑ b ∈ A, ∑ _c ∈ C, M^2 := by
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro b hb
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro c hc
      split_ifs with hcop
      · have hc0 : c ≠ 0 :=
          (smoothMajorantCarrier_pos (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hc).ne'
        let _ : NeZero c := ⟨hc0⟩
        have hrec : ‖reciprocalAt c (b*z.2) (a.residue*z.1)‖ ≤ 1 := by
          rw [reciprocalAt_eq]
          unfold reciprocalPhase
          split_ifs
          · rw [stdAddChar_norm]
          · simp
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,f041W4SmoothWeight]
        calc
          _ ≤ (M*M)*1 := mul_le_mul
            (mul_le_mul (hpsi _) (hpsi _) (abs_nonneg _) hM) hrec (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · simpa using sq_nonneg M
    _ = M^2*(A.card:ℝ)*(C.card:ℝ) := by simp [mul_comm,mul_left_comm,mul_assoc]
    _ ≤ (M^2*(5*(2:ℝ)^p.1))*(5*(2:ℝ)^p.2.1) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (f041SmoothCarrier_card_le p.1) (sq_nonneg M))
        (f041SmoothCarrier_card_le p.2.1) (by positivity) (by positivity)
    _ = _ := by ring

/-- The literal zero-difference term of ana:W4-expansion. -/
def f041ActualW4Diagonal (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (psi : ℝ → ℝ) (p : F041W4Block) : ℂ :=
  ∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 = 0),
    f041ActualBeta a k S i y p₁ t H p z * f041BetaKernel a psi p z

/-- Source diagonal budget, uniform on polynomial scales. The constant
precedes the moving atom and physical labels, and pays only the fixed
smooth profile and the divisor subpower. The floor includes H<1. -/
theorem f041ActualW4Diagonal_subpower {epsilon L M : ℝ}
    (he : 0 < epsilon) (hL : 0 < L) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B : ℕ} {sigma kappa c0 : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B sigma kappa c0 a)
      (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (p₁ : ℕ × ℕ)
      (t : ZMod (f041FourierPeriod a)) (H : ℝ)
      (psi : ℝ → ℝ) (p : F041W4Block)
      (_hS : 0 < S) (_hH : 0 ≤ H) (_hx : 1 ≤ a.scale)
      (_hcap : (2*S*⌊H⌋₊:ℕ) ≤ a.scale^L)
      (_hpsi : ∀ u : ℝ, |psi u| ≤ M),
      ‖f041ActualW4Diagonal a k S i y p₁ t H psi p‖ ≤
        K*a.scale^epsilon*H*(S:ℝ)*(2:ℝ)^p.1*(2:ℝ)^p.2.2*(2:ℝ)^p.2.1 := by
  obtain ⟨K,hK,hcount⟩ := f041DiagonalPairs_subpower he hL
  refine ⟨50*M^2*K,by positivity,?_⟩
  intro B sigma kappa c0 a ha k S i y p₁ t H psi p hS hH hx hcap hpsi
  let Z := (f041BetaImage a k S i y H p).filter (fun z => z.1 = 0)
  let J (z : F041BetaKey) := ‖f041ActualBeta a k S i y p₁ t H p z‖
  let C := 25*M^2*(2:ℝ)^p.1*(2:ℝ)^p.2.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc := hcount a.scale S ⌊H⌋₊ hx hS hcap
  have hf : (⌊H⌋₊:ℝ) ≤ H := Nat.floor_le hH
  unfold f041ActualW4Diagonal
  calc
    _ ≤ ∑ z ∈ Z, J z*C := by
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f041BetaKernel_norm_le a psi p z M hM.le hpsi) (norm_nonneg _)
    _ = (∑ z ∈ Z, J z)*C := (sum_mul _ _ _).symm
    _ ≤ ((f041DiagonalPairs S ⌊H⌋₊).card:ℝ)*(2*(2:ℝ)^p.2.2)*C :=
      mul_le_mul_of_nonneg_right (f041ActualBeta_diagonalL1_le ha k S i y p₁ t H p hS) hC
    _ ≤ (K*a.scale^epsilon*(S:ℝ)*H)*(2*(2:ℝ)^p.2.2)*C := by
      have hch : ((f041DiagonalPairs S ⌊H⌋₊).card:ℝ) ≤ K*a.scale^epsilon*(S:ℝ)*H :=
        hc.trans (mul_le_mul_of_nonneg_left hf (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (by positivity)) hC
    _ = _ := by dsimp [C]; ring

#print axioms f041ActualBeta_diagonalL1_le
#print axioms f041BetaKernel_norm_le
#print axioms f041ActualW4Diagonal_subpower
end
end ImbalancedChen.Part3.M001

