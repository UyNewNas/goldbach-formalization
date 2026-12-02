import ImbalancedChen.Part3CompactCoordinateFourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Product coefficient decay and reconstruction on the original period-64
cell with the four mixed derivatives used by the prescribed Abel lift. -/

noncomputable section
open Set MeasureTheory Complex
open scoped Interval BigOperators

namespace P3TwoLogMixed22SourceOnly
open P3CompactCoordinateSourceOnly

local instance period_pos : Fact (0 < (32 : ℝ) - (-32)) := ⟨by norm_num⟩

def basis (n : ℤ) (x : ℝ) : ℂ :=
  fourier n (x : AddCircle ((32 : ℝ) - (-32)))

def C2 (G : ℝ → ℝ → ℂ) (m n : ℤ) : ℂ :=
  coeff64 (fun x => coeff64 (G x) n) m

def dx2 (G : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  iteratedDeriv 2 (fun z => G z y) x

def dy2 (G : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := iteratedDeriv 2 (G x) y

/-- Regularity facts about ACTUAL partial derivatives, not independent jets. -/
structure MixedC2 (G : ℝ → ℝ → ℂ) : Prop where
  joint : Continuous (Function.uncurry G)
  in_x : ∀ y, ContDiff ℝ 2 (fun x => G x y)
  in_y : ∀ x, ContDiff ℝ 2 (G x)
  joint20 : Continuous (Function.uncurry (dx2 G))
  in_y20 : ∀ x, ContDiff ℝ 2 (dx2 G x)

/-- True support geometry; the actual rho(eta)rho(v) symbol has this property. -/
def InBox (G : ℝ → ℝ → ℂ) : Prop :=
  Function.support (Function.uncurry G) ⊆
    Icc (-16 : ℝ) 16 ×ˢ Icc (-16 : ℝ) 16

structure MixedBounds (G : ℝ → ℝ → ℂ) (M : ℝ) : Prop where
  b00 : ∀ x ∈ Icc (-32 : ℝ) 32, ∀ y ∈ Icc (-32 : ℝ) 32, ‖G x y‖ ≤ M
  b20 : ∀ x ∈ Icc (-32 : ℝ) 32, ∀ y ∈ Icc (-32 : ℝ) 32, ‖dx2 G x y‖ ≤ M
  b02 : ∀ x ∈ Icc (-32 : ℝ) 32, ∀ y ∈ Icc (-32 : ℝ) 32, ‖dy2 G x y‖ ≤ M
  b22 : ∀ x ∈ Icc (-32 : ℝ) 32, ∀ y ∈ Icc (-32 : ℝ) 32, ‖dy2 (dx2 G) x y‖ ≤ M

lemma zero_off_x {G : ℝ → ℝ → ℂ} (hs : InBox G) {x y : ℝ}
    (hx : x ∉ Icc (-16 : ℝ) 16) : G x y = 0 := by
  by_contra hn
  exact hx (hs (show (x, y) ∈ Function.support (Function.uncurry G) from hn)).1

lemma zero_off_y {G : ℝ → ℝ → ℂ} (hs : InBox G) {x y : ℝ}
    (hy : y ∉ Icc (-16 : ℝ) 16) : G x y = 0 := by
  by_contra hn
  exact hy (hs (show (x, y) ∈ Function.support (Function.uncurry G) from hn)).2

lemma x_tsupport16 {G : ℝ → ℝ → ℂ} (hs : InBox G) (y : ℝ) :
    tsupport (fun x => G x y) ⊆ Icc (-16 : ℝ) 16 := by
  change closure (Function.support (fun x => G x y)) ⊆ _
  exact closure_minimal (fun x hx => (hs (show (x, y) ∈ Function.support (Function.uncurry G) from hx)).1) isClosed_Icc

lemma y_tsupport16 {G : ℝ → ℝ → ℂ} (hs : InBox G) (x : ℝ) :
    tsupport (G x) ⊆ Icc (-16 : ℝ) 16 := by
  change closure (Function.support (G x)) ⊆ _
  exact closure_minimal (fun y hy => (hs (show (x, y) ∈ Function.support (Function.uncurry G) from hy)).2) isClosed_Icc

lemma box16_inside64 : Icc (-16 : ℝ) 16 ⊆ Ioo (-32 : ℝ) 32 := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma dx2_inBox {G : ℝ → ℝ → ℂ} (hs : InBox G) : InBox (dx2 G) := by
  intro p hp
  constructor
  · exact x_tsupport16 hs p.2
      (jet_tsupport_subset (fun x => G x p.2) 2 (subset_tsupport _ hp))
  · by_contra hy
    apply hp
    have he : (fun x => G x p.2) = (fun _ => (0 : ℂ)) :=
      funext (fun x => zero_off_y hs hy)
    change iteratedDeriv 2 (fun x => G x p.2) p.1 = 0
    rw [he]
    simp

lemma coeff64_const_mul (f : ℝ → ℂ) (z : ℂ) (n : ℤ) :
    coeff64 (fun x => z * f x) n = z * coeff64 f n := by
  unfold coeff64
  exact fourierCoeffOn.const_mul _ _ _ _

lemma coeff64_zero (n : ℤ) : coeff64 (fun _ => (0 : ℂ)) n = 0 := by
  simp [coeff64, fourierCoeffOn_eq_integral]

lemma coeff64_integral (f : ℝ → ℂ) (n : ℤ) :
    coeff64 f n = (1 / 64 : ℂ) *
      ∫ x in (-32 : ℝ)..32, basis (-n) x * f x := by
  rw [coeff64, fourierCoeffOn_eq_integral]
  change (1 / ((32 : ℝ) - (-32))) •
      (∫ x in (-32 : ℝ)..32, basis (-n) x • f x) = _
  rw [show (1 / ((32 : ℝ) - (-32))) = 1 / 64 by norm_num]
  simp only [Complex.real_smul, smul_eq_mul]
  norm_num

lemma C2_integral (G : ℝ → ℝ → ℂ) (m n : ℤ) :
    C2 G m n = (1 / 64 : ℂ)^2 *
      ∫ x in (-32 : ℝ)..32, ∫ y in (-32 : ℝ)..32,
        basis (-m) x * (basis (-n) y * G x y) := by
  unfold C2
  rw [coeff64_integral]
  simp_rw [coeff64_integral]
  have hi (x : ℝ) :
      basis (-m) x * ((1 / 64 : ℂ) *
        ∫ y in (-32 : ℝ)..32, basis (-n) y * G x y) =
      (1 / 64 : ℂ) * ∫ y in (-32 : ℝ)..32,
        basis (-m) x * (basis (-n) y * G x y) := by
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hi]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma basis_continuous (n : ℤ) : Continuous (basis n) :=
  (fourier n).continuous.comp (AddCircle.continuous_mk' _)

/-- Actual finite-box Fubini, proved from continuity/integrability. -/
lemma C2_swap (G : ℝ → ℝ → ℂ) (hG : Continuous (Function.uncurry G)) (m n : ℤ) :
    C2 G m n = C2 (fun y x => G x y) n m := by
  let F : ℝ → ℝ → ℂ := fun x y => basis (-m) x * (basis (-n) y * G x y)
  have hF : Continuous (Function.uncurry F) :=
    ((basis_continuous (-m)).comp continuous_fst).mul
      (((basis_continuous (-n)).comp continuous_snd).mul hG)
  have hIcc : IntegrableOn (Function.uncurry F)
      (Icc (-32 : ℝ) 32 ×ˢ Icc (-32 : ℝ) 32) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hF.continuousOn
  have hIoc : IntegrableOn (Function.uncurry F)
      (uIoc (-32 : ℝ) 32 ×ˢ uIoc (-32 : ℝ) 32) := by
    simp only [uIoc_of_le (show (-32 : ℝ) ≤ 32 by norm_num)]
    exact hIcc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [C2_integral, C2_integral]
  have hswap := intervalIntegral_intervalIntegral_swap hIoc
  change (1 / 64 : ℂ)^2 * (∫ x in (-32 : ℝ)..32, ∫ y in (-32 : ℝ)..32, F x y) = _
  rw [hswap]
  congr 1
  congr 1
  funext y
  congr 1
  funext x
  dsimp [F]
  ring

lemma C2_const_mul (G : ℝ → ℝ → ℂ) (z : ℂ) (m n : ℤ) :
    C2 (fun x y => z * G x y) m n = z * C2 G m n := by
  simp only [C2, coeff64_const_mul]

/-- Two IBPs in v only. Support/jet endpoints are generated, not assumed. -/
lemma C2_ibp_y (G : ℝ → ℝ → ℂ)
    (hy : ∀ x, ContDiff ℝ 2 (G x)) (hs : InBox G)
    (m n : ℤ) (hn : n ≠ 0) :
    C2 G m n = (ibpScale64 n)^2 * C2 (dy2 G) m n := by
  have he : (fun x => coeff64 (G x) n) =
      (fun x => (ibpScale64 n)^2 * coeff64 (dy2 G x) n) := by
    funext x
    exact coeff64_iterated_ibp (G x) 2 (hy x)
      ((y_tsupport16 hs x).trans box16_inside64) n hn
  unfold C2
  rw [he]
  exact coeff64_const_mul _ _ _

/-- Two IBPs in eta, using Fubini rather than differentiating unknown coefficients. -/
lemma C2_ibp_x (G : ℝ → ℝ → ℂ) (hG : Continuous (Function.uncurry G))
    (hx : ∀ y, ContDiff ℝ 2 (fun x => G x y))
    (h20 : Continuous (Function.uncurry (dx2 G))) (hs : InBox G)
    (m n : ℤ) (hm : m ≠ 0) :
    C2 G m n = (ibpScale64 m)^2 * C2 (dx2 G) m n := by
  have hswapbox : InBox (fun y x => G x y) := by
    intro p hp
    exact ⟨(hs (show (p.2, p.1) ∈ Function.support (Function.uncurry G) from hp)).2,
      (hs (show (p.2, p.1) ∈ Function.support (Function.uncurry G) from hp)).1⟩
  calc
    _ = C2 (fun y x => G x y) n m := C2_swap G hG m n
    _ = (ibpScale64 m)^2 * C2 (fun y x => dx2 G x y) n m :=
      C2_ibp_y (fun y x => G x y) hx hswapbox n m hm
    _ = _ := congrArg (fun z : ℂ => (ibpScale64 m)^2 * z)
      (C2_swap (dx2 G) h20 m n).symm

lemma norm_C2_le (G : ℝ → ℝ → ℂ) (m n : ℤ) (M : ℝ)
    (hb : ∀ x ∈ Icc (-32 : ℝ) 32, ∀ y ∈ Icc (-32 : ℝ) 32, ‖G x y‖ ≤ M) :
    ‖C2 G m n‖ ≤ M := by
  apply norm_coeff64_le _ m M
  intro x hx
  exact norm_coeff64_le (G x) n M (hb x hx)

def loss (n : ℤ) : ℝ :=
  if n = 0 then 1 else (64 / (2 * Real.pi * |(n : ℝ)|))^2

def fixedCost : ℝ := 4 * (1 + (64 / (2 * Real.pi))^2)

def decay (n : ℤ) : ℝ := 1 / (1 + |(n : ℝ)|)^2

lemma loss_nonneg (n : ℤ) : 0 ≤ loss n := by
  unfold loss
  split_ifs <;> positivity

lemma fixedCost_nonneg : 0 ≤ fixedCost := by unfold fixedCost; positivity

/-- The FOUR actual mixed norms are the only quantitative hypotheses. -/
theorem norm_C2_mixed_loss (G : ℝ → ℝ → ℂ) (hc : MixedC2 G) (hs : InBox G)
    (M : ℝ) (hM : 0 ≤ M) (hb : MixedBounds G M) (m n : ℤ) :
    ‖C2 G m n‖ ≤ loss m * loss n * M := by
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n
      simpa only [loss, if_true, one_mul] using
        le_of_max_le_left (max_le (norm_C2_le G 0 0 M hb.b00) hM)
    · rw [C2_ibp_y G hc.in_y hs 0 n hn, norm_mul, norm_pow, norm_ibpScale64]
      simpa only [loss, if_true, if_neg hn, one_mul] using
        mul_le_mul_of_nonneg_left (norm_C2_le (dy2 G) 0 n M hb.b02)
          (sq_nonneg (64 / (2 * Real.pi * |(n : ℝ)|)))
  · by_cases hn : n = 0
    · subst n
      rw [C2_ibp_x G hc.joint hc.in_x hc.joint20 hs m 0 hm,
        norm_mul, norm_pow, norm_ibpScale64]
      simpa only [loss, if_neg hm, if_true, mul_one] using
        mul_le_mul_of_nonneg_left (norm_C2_le (dx2 G) m 0 M hb.b20)
          (sq_nonneg (64 / (2 * Real.pi * |(m : ℝ)|)))
    · rw [C2_ibp_x G hc.joint hc.in_x hc.joint20 hs m n hm,
        C2_ibp_y (dx2 G) hc.in_y20 (dx2_inBox hs) m n hn,
        norm_mul, norm_pow, norm_mul, norm_pow, norm_ibpScale64, norm_ibpScale64]
      simpa only [loss, if_neg hm, if_neg hn, mul_assoc] using
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_C2_le (dy2 (dx2 G)) m n M hb.b22)
            (sq_nonneg (64 / (2 * Real.pi * |(n : ℝ)|))))
          (sq_nonneg (64 / (2 * Real.pi * |(m : ℝ)|)))

lemma loss_weight (n : ℤ) : (1 + |(n : ℝ)|)^2 * loss n ≤ fixedCost := by
  by_cases hn : n = 0
  · subst n
    simp only [loss, if_true, Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
    unfold fixedCost
    nlinarith [sq_nonneg (64 / (2 * Real.pi))]
  · have hnat : (1 : ℕ) ≤ n.natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← habs]; exact_mod_cast hnat
    have hpos : 0 < |(n : ℝ)| := by linarith
    have hw : (1 + |(n : ℝ)|)^2 ≤ (2 * |(n : ℝ)|)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [loss, if_neg hn]
    calc
      _ ≤ (2 * |(n : ℝ)|)^2 * (64 / (2 * Real.pi * |(n : ℝ)|))^2 :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 4 * (64 / (2 * Real.pi))^2 := by
        field_simp [hpos.ne', Real.pi_ne_zero]; ring
      _ ≤ fixedCost := by unfold fixedCost; linarith

theorem C2_product_weight_bound (G : ℝ → ℝ → ℂ) (hc : MixedC2 G) (hs : InBox G)
    (M : ℝ) (hM : 0 ≤ M) (hb : MixedBounds G M) (m n : ℤ) :
    (1 + |(m : ℝ)|)^2 * (1 + |(n : ℝ)|)^2 * ‖C2 G m n‖ ≤ fixedCost^2 * M := by
  calc
    _ ≤ (1 + |(m : ℝ)|)^2 * (1 + |(n : ℝ)|)^2 * (loss m * loss n * M) :=
      mul_le_mul_of_nonneg_left (norm_C2_mixed_loss G hc hs M hM hb m n) (by positivity)
    _ = ((1 + |(m : ℝ)|)^2 * loss m) * ((1 + |(n : ℝ)|)^2 * loss n) * M := by ring
    _ ≤ fixedCost * fixedCost * M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (loss_weight m) (loss_weight n)
          (mul_nonneg (by positivity) (loss_nonneg n)) fixedCost_nonneg) hM
    _ = _ := by ring

theorem C2_product_decay (G : ℝ → ℝ → ℂ) (hc : MixedC2 G) (hs : InBox G)
    (M : ℝ) (hM : 0 ≤ M) (hb : MixedBounds G M) (m n : ℤ) :
    ‖C2 G m n‖ ≤ (fixedCost^2 * M) * decay m * decay n := by
  have hw := C2_product_weight_bound G hc hs M hM hb m n
  have hm0 : 0 < (1 + |(m : ℝ)|)^2 := by positivity
  have hn0 : 0 < (1 + |(n : ℝ)|)^2 := by positivity
  calc
    _ ≤ (fixedCost^2 * M) / ((1 + |(m : ℝ)|)^2 * (1 + |(n : ℝ)|)^2) :=
      (le_div_iff₀ (mul_pos hm0 hn0)).mpr (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hw)
    _ = _ := by unfold decay; field_simp [hm0.ne', hn0.ne']

lemma summable_decay : Summable decay := by
  have hnat : Summable (fun n : ℕ => 1 / (1 + (n : ℝ))^2) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (2 : ℝ)).2 (by norm_num)
    apply h.congr
    intro n
    rw [abs_of_nonneg (by positivity), Real.rpow_two]
    simp only [add_comm]
  apply Summable.of_nat_of_neg
  · convert! hnat using 1
    funext n
    simp only [decay, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  · convert! hnat using 1
    funext n
    simp only [decay, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

def seriesCost : ℝ := (∑' n : ℤ, decay n)^2

/-- Absolute l1 is an OUTPUT of actual mixed derivative bounds. -/
theorem C2_l1 (G : ℝ → ℝ → ℂ) (hc : MixedC2 G) (hs : InBox G)
    (M : ℝ) (hM : 0 ≤ M) (hb : MixedBounds G M) :
    Summable (fun p : ℤ × ℤ => ‖C2 G p.1 p.2‖) ∧
      (∑' p : ℤ × ℤ, ‖C2 G p.1 p.2‖) ≤ fixedCost^2 * M * seriesCost := by
  have hdec := summable_decay
  have hprod : Summable (fun p : ℤ × ℤ => decay p.1 * decay p.2) :=
    hdec.mul_of_nonneg hdec (fun n => by unfold decay; positivity)
      (fun n => by unfold decay; positivity)
  have hmajor := hprod.mul_left (fixedCost^2 * M)
  have hbound (p : ℤ × ℤ) : ‖C2 G p.1 p.2‖ ≤
      (fixedCost^2 * M) * (decay p.1 * decay p.2) := by
    simpa only [mul_assoc] using C2_product_decay G hc hs M hM hb p.1 p.2
  have habs := hmajor.of_nonneg_of_le (fun p => norm_nonneg _) hbound
  refine ⟨habs, (hasSum_le hbound habs.hasSum hmajor.hasSum).trans_eq ?_⟩
  rw [hprod.tsum_mul_left, ← hdec.tsum_mul_tsum hdec hprod]
  unfold seriesCost
  ring

/-- The actual coefficient of the x-slice, as a function of its y parameter. -/
def coeffX (G : ℝ → ℝ → ℂ) (m : ℤ) (y : ℝ) : ℂ :=
  coeff64 (fun x => G x y) m

lemma coeffX_continuousOn (G : ℝ → ℝ → ℂ)
    (hG : Continuous (Function.uncurry G)) (m : ℤ) :
    ContinuousOn (coeffX G m) (Icc (-32 : ℝ) 32) := by
  let K : C(ℝ × Icc (-32 : ℝ) 32, ℂ) :=
    ⟨fun p => G p.1 p.2,
      hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : Icc (-32 : ℝ) 32 =>
    coeff64 (fun x => G x y) m)
  exact continuous_coeff64_other_slice K m

lemma coeffX_coeff (G : ℝ → ℝ → ℂ) (hG : Continuous (Function.uncurry G))
    (m n : ℤ) : coeff64 (coeffX G m) n = C2 G m n :=
  (C2_swap G hG m n).symm

lemma coeffX_endpoint (G : ℝ → ℝ → ℂ) (hs : InBox G) (m : ℤ) :
    coeffX G m (-32) = coeffX G m 32 := by
  have hleft : (fun x => G x (-32)) = (fun _ => (0 : ℂ)) :=
    funext (fun x => zero_off_y hs (by norm_num))
  have hright : (fun x => G x 32) = (fun _ => (0 : ℂ)) :=
    funext (fun x => zero_off_y hs (by norm_num))
  simp only [coeffX, hleft, hright]

/-- Actual continuous compact endpoint lift; native inversion is reused. -/
lemma hasSum_coeff64 (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (-32 : ℝ) 32)) (he : f (-32) = f 32)
    (hs : Summable (coeff64 f)) (x : ℝ) (hx : x ∈ Ioc (-32 : ℝ) 32) :
    HasSum (fun n : ℤ => coeff64 f n * basis n x) (f x) := by
  let F : C(AddCircle ((32 : ℝ) - (-32)), ℂ) :=
    ⟨AddCircle.liftIoc ((32 : ℝ) - (-32)) (-32) f, by
      apply AddCircle.liftIoc_continuous
      · convert he using 1; norm_num
      · convert hf using 1; norm_num⟩
  have hcoef : fourierCoeff F = coeff64 f := rfl
  have hx' : x ∈ Ioc (-32 : ℝ) ((-32) + (32 - (-32))) := by
    convert hx using 1; norm_num
  have heval : F (x : AddCircle ((32 : ℝ) - (-32))) = f x :=
    AddCircle.liftIoc_coe_apply hx'
  have hnative := has_pointwise_sum_fourier_series_of_summable
    (f := F) (by simpa only [hcoef] using hs)
    (x : AddCircle ((32 : ℝ) - (-32)))
  simpa only [hcoef, heval, basis, smul_eq_mul] using hnative

lemma norm_basis (n : ℤ) (x : ℝ) : ‖basis n x‖ = 1 := Circle.norm_coe _

/-- Direct reconstruction of the SAME real G, not an abstract free coefficient family.
Both coordinate values are inside the actual period cell; in particular this
covers the complete physical eta,v range. Only the already proved mixed22 l1
output is used. No derivative of order3 or4 in one coordinate is introduced. -/
theorem C2_hasSum (G : ℝ → ℝ → ℂ) (hc : MixedC2 G) (hs : InBox G)
    (M : ℝ) (hM : 0 ≤ M) (hb : MixedBounds G M)
    (x y : ℝ) (hx : x ∈ Ioc (-32 : ℝ) 32) (hy : y ∈ Ioc (-32 : ℝ) 32) :
    HasSum (fun p : ℤ × ℤ => C2 G p.1 p.2 * basis p.1 x * basis p.2 y) (G x y) := by
  have hnorm := (C2_l1 G hc hs M hM hb).1
  have hC : Summable (fun p : ℤ × ℤ => C2 G p.1 p.2) :=
    hnorm.of_norm_bounded (fun p => le_rfl)
  have hm (m : ℤ) : Summable (coeff64 (coeffX G m)) := by
    have h := hC.prod_factor m
    simpa only [← coeffX_coeff G hc.joint] using h
  have hinner (m : ℤ) :
      HasSum (fun n : ℤ => C2 G m n * basis n y) (coeffX G m y) := by
    simpa only [coeffX_coeff G hc.joint] using
      hasSum_coeff64 (coeffX G m) (coeffX_continuousOn G hc.joint m)
        (coeffX_endpoint G hs m) (hm m) y hy
  have hinnerSeries : Summable (fun p : ℤ × ℤ => C2 G p.1 p.2 * basis p.2 y) :=
    hnorm.of_norm_bounded (fun p => by
      simp only [norm_mul, norm_basis, mul_one]
      exact le_rfl)
  have hsliced : Summable (fun m : ℤ => coeffX G m y) :=
    hinnerSeries.prod.congr (fun m => (hinner m).tsum_eq)
  have hsliceEndpoint : G (-32) y = G 32 y := by
    rw [zero_off_x hs (by norm_num), zero_off_x hs (by norm_num)]
  have houter : HasSum (fun m : ℤ => coeffX G m y * basis m x) (G x y) := by
    exact hasSum_coeff64 (fun z => G z y) (hc.in_x y).continuous.continuousOn
      hsliceEndpoint hsliced x hx
  have hseries : Summable
      (fun p : ℤ × ℤ => C2 G p.1 p.2 * basis p.1 x * basis p.2 y) :=
    hnorm.of_norm_bounded (fun p => by
      simp only [norm_mul, norm_basis, mul_one]
      exact le_rfl)
  have hinner' (m : ℤ) :
      HasSum (fun n : ℤ => C2 G m n * basis m x * basis n y)
        (coeffX G m y * basis m x) := by
    convert! (hinner m).mul_right (basis m x) using 1
    funext n
    ring
  have hsum : (∑' p : ℤ × ℤ, C2 G p.1 p.2 * basis p.1 x * basis p.2 y) = G x y := by
    rw [hseries.tsum_prod]
    simp_rw [(hinner' _).tsum_eq]
    exact houter.tsum_eq
  simpa only [hsum] using hseries.hasSum

/-- The complete local output, with no coefficient-decay or l1 premise. -/
theorem compact_joint_symbol_supplier
    (G : ℝ → ℝ → ℂ) (hc : MixedC2 G) (hs : InBox G)
    (M : ℝ) (hM : 0 ≤ M) (hb : MixedBounds G M) :
    (∀ m n : ℤ, ‖C2 G m n‖ ≤ (fixedCost^2 * M) * decay m * decay n) ∧
      Summable (fun p : ℤ × ℤ => ‖C2 G p.1 p.2‖) ∧
      ((∑' p : ℤ × ℤ, ‖C2 G p.1 p.2‖) ≤ fixedCost^2 * M * seriesCost) ∧
      (∀ x y : ℝ, x ∈ Ioc (-32 : ℝ) 32 → y ∈ Ioc (-32 : ℝ) 32 →
        HasSum (fun p : ℤ × ℤ => C2 G p.1 p.2 * basis p.1 x * basis p.2 y) (G x y)) := by
  obtain ⟨hl1, hbudget⟩ := C2_l1 G hc hs M hM hb
  exact ⟨C2_product_decay G hc hs M hM hb, hl1, hbudget,
    fun x y hx hy => C2_hasSum G hc hs M hM hb x y hx hy⟩
end P3TwoLogMixed22SourceOnly
end
