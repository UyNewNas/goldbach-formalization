import ImbalancedChen.P5U6ManuscriptCornerSmooth
import ImbalancedChen.P4BSmoothStepDerivativeBudget
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Mixed Euler derivatives of the actual smoothed, dyadically charted D5- source. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Set P4B
open scoped BigOperators ContDiff Topology

/-- On the transition interval of `η(A + B exp t)`, all positive derivatives
of the inner function equal `B exp t`, whose magnitude is at most `|A| + 1`.
Off that interval, the composed gate is locally constant. -/
private theorem exists_cornerClippedExp_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A B x : ℝ,
      |iteratedDeriv n (fun t => Real.smoothTransition (A + B * Real.exp t)) x| ≤
        C * (1 + |A|) ^ n := by
  choose C hC hscalar using exists_smoothTransition_global_derivative_bound
  let S := ∑ i ∈ Finset.range (n + 1), C i
  have hS : 1 ≤ S := (hC 0).trans (Finset.single_le_sum
    (fun i _ => (hC i).trans' zero_le_one) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hCS (i : ℕ) (hi : i ≤ n) : C i ≤ S := Finset.single_le_sum
    (fun j _ => (hC j).trans' zero_le_one) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hCtotal : 1 ≤ (n.factorial : ℝ) * S :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) hS
  refine ⟨(n.factorial : ℝ) * S, hCtotal, ?_⟩
  intro A B x
  let f : ℝ → ℝ := fun t => A + B * Real.exp t
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul Real.contDiff_exp)
  have hbase : 1 ≤ 1 + |A| := le_add_of_nonneg_right (abs_nonneg _)
  change |iteratedDeriv n (Real.smoothTransition ∘ f) x| ≤ _
  by_cases hlow : f x < 0
  · have heq : Real.smoothTransition ∘ f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hf.continuous.continuousAt.eventually_lt continuousAt_const hlow] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [heq.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero, abs_zero]
    positivity
  by_cases hhigh : 1 < f x
  · have heq : Real.smoothTransition ∘ f =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [continuousAt_const.eventually_lt hf.continuous.continuousAt hhigh] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [heq.iteratedDeriv_eq n]
    have hone : |iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) x| ≤ 1 := by
      cases n <;> simp [iteratedDeriv_const]
    exact hone.trans (one_le_mul_of_one_le_of_one_le hCtotal (one_le_pow₀ hbase))
  have hinner (i : ℕ) (hi : 1 ≤ i) (_hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ (1 + |A|) ^ i := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have heq : iteratedDeriv i f x = B * Real.exp x := by
      dsimp only [f]
      rw [iteratedDeriv_const_add (by omega : 0 < i), iteratedDeriv_const_mul_field,
        iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    rw [heq]
    have hcancel : B * Real.exp x = f x - A := by dsimp [f]; ring
    have hsize : |B * Real.exp x| ≤ 1 + |A| := by
      rw [hcancel]
      refine (abs_sub_le (f x) 0 A).trans ?_
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (le_of_not_gt hlow)]
      exact add_le_add_left (le_of_not_gt hhigh) _
    exact hsize.trans (le_self_pow₀ hbase (by omega))
  have hout (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i Real.smoothTransition (f x)‖ ≤ S := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact (hscalar i _).trans (hCS i hi)
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
    norm_iteratedFDeriv_comp_le Real.smoothTransition.contDiff hf
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) x hout hinner

private theorem norm_corner_linear_pullback {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : F → ℝ) (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hf x (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ : Fin n => L)

private theorem exists_cornerClippedExp_linear_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A B : ℝ, ∀ L : E →L[ℝ] ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (fun z => Real.smoothTransition (A + B * Real.exp (L z))) x‖ ≤
        C * ((1 + |A|) * ‖L‖) ^ n := by
  obtain ⟨C, hC, hb⟩ := exists_cornerClippedExp_bound n
  refine ⟨C, hC, fun A B L x => ?_⟩
  let f := fun t : ℝ => Real.smoothTransition (A + B * Real.exp t)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
    (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := norm_corner_linear_pullback n f hf L x
    _ ≤ (C * (1 + |A|) ^ n) * ‖L‖ ^ n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hb A B (L x)
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem exists_cornerLogRamp_bound (r n : ℕ) (width : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Fin (5 + r) → ℝ), ‖x‖ ≤ 1 →
      ∀ L : (Fin (5 + r) → ℝ) →L[ℝ] (Fin (5 + r) → ℝ), ‖L‖ ≤ 1 →
        ‖iteratedFDeriv ℝ n (fun z => manuscriptWSeedCornerLogRamp width (x + L z)) 0‖ ≤ C := by
  let f := manuscriptWSeedCornerLogRamp (r := r) width
  have hf : ContDiff ℝ ∞ f := contDiff_manuscriptWSeedCornerLogRamp width
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin (5 + r) → ℝ) 1).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).continuousOn
  refine ⟨max B 1, le_max_right _ _, fun x hx L hL => ?_⟩
  let g := fun v => f (v + x)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hpull : (fun z => manuscriptWSeedCornerLogRamp width (x + L z)) = g ∘ L := by
    funext z
    simp [g, f, add_comm]
  rw [hpull]
  refine (norm_corner_linear_pullback n g hg L 0).trans ?_
  rw [map_zero, show iteratedFDeriv ℝ n g 0 = iteratedFDeriv ℝ n f x by
    simpa only [zero_add] using iteratedFDeriv_comp_add_right (f := f) n x 0]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans
    ((hB x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))

private theorem norm_corner_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E)
    {C D : ℝ} (hC : 0 ≤ C) (hfB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    (hgB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) x‖ ≤ (2 : ℝ) ^ n * (C * D) := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).trans ?_
  have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← hsum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hfB i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (hgB _ (Nat.sub_le _ _))
      (norm_nonneg _) hC) (Nat.cast_nonneg _)

private theorem cornerProj_norm_le {k : ℕ} (i : Fin k) :
    ‖(ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x i

private theorem exists_cornerWindows_bound (k n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : Fin k → ℕ) (p : Fin k → ℝ),
      ‖iteratedFDeriv ℝ n (fun z : Fin k → ℝ => ∏ i,
        Part3.originalDyadicWindow manuscriptWSeedCornerDyadicCutoff (j i : ℤ)
          (p i * Real.exp (z i))) 0‖ ≤ C := by
  classical
  choose B hB hgate using
    (exists_cornerClippedExp_linear_bound (E := Fin k → ℝ))
  let D := ∑ h ∈ Finset.range (n + 1), 2 * B h * (3 : ℝ) ^ h
  have hD (h : ℕ) (hh : h ≤ n) : 2 * B h * (3 : ℝ) ^ h ≤ D :=
    Finset.single_le_sum (f := fun i => 2 * B i * (3 : ℝ) ^ i)
      (fun i _ => by have := hB i; positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
  let T : Finset (Fin k) := Finset.univ
  let S := ∑ m ∈ T.sym n, ((m : Multiset (Fin k)).countPerms : ℝ) * D ^ k
  refine ⟨max 1 S, le_max_left _ _, fun j p => ?_⟩
  let f (i : Fin k) (z : Fin k → ℝ) := Part3.originalDyadicWindow
    manuscriptWSeedCornerDyadicCutoff (j i : ℤ) (p i * Real.exp (z i))
  have hcut : ContDiff ℝ ∞ manuscriptWSeedCornerDyadicCutoff :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hf (i : Fin k) : ContDiff ℝ ∞ (f i) :=
    (Part3.originalDyadicWindow_contDiff _ hcut _).comp
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_apply ℝ ℝ i)))
  have hbound (i : Fin k) (h : ℕ) (hh : h ≤ n) : ‖iteratedFDeriv ℝ h (f i) 0‖ ≤ D := by
    let L : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let a := -(p i / (2 : ℝ) ^ (j i : ℤ))
    let g (b : ℝ) (z : Fin k → ℝ) := Real.smoothTransition (2 + b * Real.exp (L z))
    have heq : f i = fun z => g a z - g (2 * a) z := by
      funext z
      unfold f Part3.originalDyadicWindow manuscriptWSeedCornerDyadicCutoff g a
      simp only [L, ContinuousLinearMap.proj_apply]
      congr 2 <;> ring
    have hg (b : ℝ) : ContDiff ℝ ∞ (g b) := Real.smoothTransition.contDiff.comp
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp L.contDiff)))
    have hL : ‖L‖ ≤ 1 := cornerProj_norm_le i
    have hb (b : ℝ) : ‖iteratedFDeriv ℝ h (g b) 0‖ ≤ B h * (3 : ℝ) ^ h := by
      refine (hgate h 2 b L 0).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hB h))
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hL]
    rw [heq]
    change ‖iteratedFDeriv ℝ h (g a - g (2 * a)) 0‖ ≤ D
    have hd (b : ℝ) : ContDiffAt ℝ h (g b) 0 :=
      (hg b).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl h)
    rw [iteratedFDeriv_sub_apply (hd a) (hd (2 * a))]
    refine (norm_sub_le _ _).trans ((add_le_add (hb a) (hb (2 * a))).trans ?_)
    calc
      _ = 2 * B h * (3 : ℝ) ^ h := by ring
      _ ≤ D := hD h hh
  change ‖iteratedFDeriv ℝ n (fun z => ∏ i ∈ T, f i z) 0‖ ≤ _
  refine (norm_iteratedFDeriv_prod_le (fun i _ => hf i)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).trans ((?_ : _ ≤ S).trans (le_max_right _ _))
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (∏ i ∈ T, _) ≤ _
  calc
    _ ≤ ∏ _i ∈ T, D := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
      hbound i _ ((Multiset.count_le_card _ _).trans (le_of_eq m.2))
    _ = D ^ k := by simp [T]

private def cornerEulerFlow {k : ℕ} (p z : Fin k → ℝ) : Fin k → ℝ :=
  fun i => p i * Real.exp (z i)

private def cornerEulerSum (k : ℕ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i, ContinuousLinearMap.proj i

private theorem cornerEulerSum_norm_le (k : ℕ) : ‖cornerEulerSum k‖ ≤ k := by
  calc
    _ ≤ ∑ i : Fin k, ‖(ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => cornerProj_norm_le i
    _ = _ := by simp

private theorem cornerEulerFlow_prod {k : ℕ} (p z : Fin k → ℝ) :
    (∏ i, cornerEulerFlow p z i) = (∏ i, p i) * Real.exp (cornerEulerSum k z) := by
  simp only [cornerEulerFlow, Finset.prod_mul_distrib, Real.exp_sum, cornerEulerSum,
    _root_.sum_apply, ContinuousLinearMap.proj_apply]

private theorem exists_corner_radial_bounds (k n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (Y : ℝ) (p : Fin k → ℝ),
      1 ≤ Real.log (N : ℝ) →
      let collar := (N : ℝ) / Real.log (N : ℝ) ^ 2
      (‖iteratedFDeriv ℝ n (fun z =>
        Real.smoothTransition ((∏ i, cornerEulerFlow p z i) / Y - 1)) 0‖ ≤ C) ∧
      (‖iteratedFDeriv ℝ n (fun z =>
        smoothGateUpperStep collar ((N : ℝ) - ∏ i, cornerEulerFlow p z i)) 0‖ ≤
        C * (Real.log (N : ℝ) ^ 2) ^ n) := by
  obtain ⟨B, hB, hb⟩ := exists_cornerClippedExp_linear_bound (E := Fin k → ℝ) n
  let C := max 1 (B * (3 * (k : ℝ)) ^ n)
  refine ⟨C, le_max_left _ _, fun N Y p hlog => ?_⟩
  let L := cornerEulerSum k
  have hL := cornerEulerSum_norm_le k
  have hlog2 : 1 ≤ Real.log (N : ℝ) ^ 2 := one_le_pow₀ hlog
  have hN₁ : 1 < (N : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg N)).mp (zero_lt_one.trans_le hlog)
  have hN₀ : (N : ℝ) ≠ 0 := (zero_lt_one.trans hN₁).ne'
  have hlog₀ : Real.log (N : ℝ) ≠ 0 := (zero_lt_one.trans_le hlog).ne'
  let M := ∏ i, p i
  let collar := (N : ℝ) / Real.log (N : ℝ) ^ 2
  have hlow : (fun z => Real.smoothTransition ((∏ i, cornerEulerFlow p z i) / Y - 1)) =
      fun z => Real.smoothTransition (-1 + (M / Y) * Real.exp (L z)) := by
    funext z
    rw [cornerEulerFlow_prod]
    congr 1
    change M * Real.exp (L z) / Y - 1 = _
    ring
  have hhigh : (fun z => smoothGateUpperStep collar ((N : ℝ) - ∏ i, cornerEulerFlow p z i)) =
      fun z => Real.smoothTransition
        ((1 + Real.log (N : ℝ) ^ 2) + (-(M / collar)) * Real.exp (L z)) := by
    funext z
    rw [cornerEulerFlow_prod, smoothGateUpperStep]
    congr 1
    change 1 + ((N : ℝ) - M * Real.exp (L z)) / collar =
      1 + Real.log (N : ℝ) ^ 2 + -(M / collar) * Real.exp (L z)
    dsimp only [collar]
    field_simp [hN₀, hlog₀]
    ring
  change _ ≤ C ∧ ‖iteratedFDeriv ℝ n (fun z => smoothGateUpperStep collar
    ((N : ℝ) - ∏ i, cornerEulerFlow p z i)) 0‖ ≤ _
  rw [hlow, hhigh]
  constructor
  · have hp : (1 + 1 : ℝ) * ‖L‖ ≤ 3 * (k : ℝ) := by
      nlinarith only [hL, Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ B * ((1 + 1) * ‖L‖) ^ n := by simpa only [abs_neg, abs_one] using hb (-1) (M / Y) L 0
      _ ≤ B * (3 * (k : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp n) (by linarith)
      _ ≤ _ := le_max_right _ _
  · refine (hb _ _ L 0).trans ?_
    have hA : 0 ≤ 1 + Real.log (N : ℝ) ^ 2 := by positivity
    rw [abs_of_nonneg hA]
    have hm : (1 + (1 + Real.log (N : ℝ) ^ 2)) * ‖L‖ ≤
        (3 * (k : ℝ)) * Real.log (N : ℝ) ^ 2 :=
      (mul_le_mul (by linarith only [hlog2] : 1 + (1 + Real.log (N : ℝ) ^ 2) ≤
        3 * Real.log (N : ℝ) ^ 2) hL (norm_nonneg _) (by positivity)).trans_eq (by ring)
    calc
      _ ≤ B * ((3 * (k : ℝ)) * Real.log (N : ℝ) ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm n) (by linarith)
      _ = (B * (3 * (k : ℝ)) ^ n) * (Real.log (N : ℝ) ^ 2) ^ n := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- On the original dyadic D5- chart, the full mixed derivative of order
`n` costs at most `(log N)^(2*n)`. The only growing factor is the genuine
product upper collar `N/(log N)^2`; the lower trim, the branch walls, and all
original-group windows have bounded derivatives in Euler coordinates. -/
private theorem exists_cornerChart_box_euler_bound
    (r n : ℕ) (width : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Y : ℝ) (j : Fin (5 + r) → ℕ)
      (p : Fin (5 + r) → ℝ),
      1 ≤ Real.log (N : ℝ) → (∀ i, 1 ≤ p i ∧ p i ≤ (N : ℝ)) →
      ‖iteratedFDeriv ℝ n (fun z : Fin (5 + r) → ℝ =>
        let u := fun i => p i * Real.exp (z i)
        manuscriptWSeedCornerSmoothProfile N Y width ((N : ℝ) / Real.log (N : ℝ) ^ 2) u *
          ∏ i, Part3.originalDyadicWindow manuscriptWSeedCornerDyadicCutoff (j i : ℤ) (u i)) 0‖ ≤
        C * Real.log (N : ℝ) ^ (2 * n) := by
  let k := 5 + r
  let E := Fin k → ℝ
  choose A hA hradial using exists_corner_radial_bounds k
  choose B hB hwall using fun i => exists_cornerLogRamp_bound r i width
  choose D hD hwindows using exists_cornerWindows_bound k
  let S := ∑ i ∈ Finset.range (n + 1), (A i + B i + D i)
  have hsum (i : ℕ) (hi : i ≤ n) : A i + B i + D i ≤ S :=
    Finset.single_le_sum (f := fun h => A h + B h + D h)
      (fun h _ => by linarith only [hA h, hB h, hD h])
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hS : 0 < S := by linarith only [hsum 0 (Nat.zero_le n), hA 0, hB 0, hD 0]
  let P : ℝ := 2 ^ n
  refine ⟨P ^ 3 * S ^ 4, by positivity, ?_⟩
  intro N Y j p hlog hp
  let R := Real.log (N : ℝ) ^ 2
  have hR : 1 ≤ R := one_le_pow₀ hlog
  have hlog₀ : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog
  let x : E := fun i => Real.log (p i) / Real.log (N : ℝ)
  let L : E →L[ℝ] E := (Real.log (N : ℝ))⁻¹ • ContinuousLinearMap.id ℝ E
  have hx : ‖x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hx0 : 0 ≤ x i := div_nonneg (Real.log_nonneg (hp i).1) hlog₀.le
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact (div_le_one hlog₀).mpr
      (Real.log_le_log (zero_lt_one.trans_le (hp i).1) (hp i).2)
  have hL : ‖L‖ ≤ 1 := by
    dsimp only [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hlog₀.le)]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ hlog) (norm_nonneg _)
      ContinuousLinearMap.norm_id_le
  have hlogs (z : E) :
      (fun i => Real.log (cornerEulerFlow p z i) / Real.log (N : ℝ)) = x + L z := by
    funext i
    have hpi : 0 < p i := zero_lt_one.trans_le (hp i).1
    change Real.log (p i * Real.exp (z i)) / Real.log (N : ℝ) =
      Real.log (p i) / Real.log (N : ℝ) + (Real.log (N : ℝ))⁻¹ * z i
    rw [Real.log_mul hpi.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  let low (z : E) := Real.smoothTransition ((∏ i, cornerEulerFlow p z i) / Y - 1)
  let high (z : E) := smoothGateUpperStep ((N : ℝ) / R) ((N : ℝ) - ∏ i, cornerEulerFlow p z i)
  let wall (z : E) := manuscriptWSeedCornerLogRamp width (x + L z)
  let win (z : E) := ∏ i, Part3.originalDyadicWindow manuscriptWSeedCornerDyadicCutoff
    (j i : ℤ) (cornerEulerFlow p z i)
  have hcoord (i : Fin k) : ContDiff ℝ ∞ (fun z : E => cornerEulerFlow p z i) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_apply ℝ ℝ i))
  have hprod : ContDiff ℝ ∞ (fun z : E => ∏ i, cornerEulerFlow p z i) :=
    contDiff_prod fun i _ => hcoord i
  have hlow : ContDiff ℝ ∞ low :=
    Real.smoothTransition.contDiff.comp ((hprod.div_const Y).sub contDiff_const)
  have hhigh : ContDiff ℝ ∞ high :=
    (contDiff_smoothGateUpperStep _).comp (contDiff_const.sub hprod)
  have hwallF : ContDiff ℝ ∞ wall :=
    (contDiff_manuscriptWSeedCornerLogRamp width).comp (contDiff_const.add L.contDiff)
  have hcut : ContDiff ℝ ∞ manuscriptWSeedCornerDyadicCutoff :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hwin : ContDiff ℝ ∞ win := contDiff_prod fun i _ =>
    (Part3.originalDyadicWindow_contDiff _ hcut _).comp (hcoord i)
  have hlowB (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i low 0‖ ≤ S :=
    (hradial i N Y p hlog).1.trans (by linarith only [hsum i hi, hB i, hD i])
  have hhighB (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i high 0‖ ≤ S * R ^ n := by
    apply (hradial i N Y p hlog).2.trans
    exact mul_le_mul (by linarith only [hsum i hi, hB i, hD i])
      (pow_le_pow_right₀ hR hi) (by positivity) hS.le
  have hwallB (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i wall 0‖ ≤ S :=
    (hwall i x hx L hL).trans (by linarith only [hsum i hi, hA i, hD i])
  have hwinB (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i win 0‖ ≤ S :=
    (hwindows i j p).trans (by linarith only [hsum i hi, hA i, hB i])
  have hpair (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun z => low z * wall z) 0‖ ≤ P * (S * S) :=
    (norm_corner_mul_le i low wall hlow hwallF 0 hS.le
      (fun m hm => hlowB m (hm.trans hi)) (fun m hm => hwallB m (hm.trans hi))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity))
  have htriple (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun z => low z * wall z * win z) 0‖ ≤ P * (P * (S * S) * S) :=
    (norm_corner_mul_le i _ win (hlow.mul hwallF) hwin 0 (by positivity)
      (fun m hm => hpair m (hm.trans hi)) (fun m hm => hwinB m (hm.trans hi))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity))
  have heq : (fun z : E => manuscriptWSeedCornerSmoothProfile N Y width ((N : ℝ) / R)
      (cornerEulerFlow p z) * win z) = fun z => low z * wall z * win z * high z := by
    funext z
    unfold manuscriptWSeedCornerSmoothProfile
    rw [hlogs]
    change low z * high z * wall z * win z = _
    ring
  change ‖iteratedFDeriv ℝ n (fun z : E => manuscriptWSeedCornerSmoothProfile N Y width
    ((N : ℝ) / R) (cornerEulerFlow p z) * win z) 0‖ ≤ _
  rw [heq]
  refine (norm_corner_mul_le n _ high ((hlow.mul hwallF).mul hwin) hhigh 0
    (by positivity) htriple hhighB).trans_eq ?_
  rw [pow_mul]
  change P * (P * (P * (S * S) * S) * (S * R ^ n)) = P ^ 3 * S ^ 4 * R ^ n
  ring

/-- The actual D5- dyadic chart has all mixed Euler derivatives of order
`n` bounded by `C * (log N)^(2*n)` on the positive orthant. The constant
is uniform in the chart indices and the lower product cutoff. -/
theorem exists_manuscriptWSeedCornerSmoothChart_euler_bound
    (r n : ℕ) {width : ℝ} (hwidth : 0 < width) (hreserve : width ≤ (a / (227 / 50)) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Y : ℝ), 0 < Y → ∀ (j : Fin (5 + r) → ℕ) (p : Fin (5 + r) → ℝ),
      (∀ i, 0 < p i) →
      ‖iteratedFDeriv ℝ n (fun z : Fin (5 + r) → ℝ =>
        let u := fun i => p i * Real.exp (z i)
        manuscriptWSeedCornerSmoothProfile N Y width ((N : ℝ) / Real.log (N : ℝ) ^ 2) u *
          ∏ i, Part3.originalDyadicWindow manuscriptWSeedCornerDyadicCutoff (j i : ℤ) (u i)) 0‖ ≤
        C * Real.log (N : ℝ) ^ (2 * n) := by
  obtain ⟨C, hC, hbox⟩ := exists_cornerChart_box_euler_bound r n width
  let eta := (a / (227 / 50)) / 2
  have heta : 0 < eta := by norm_num [eta, a]
  have hfloor : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ eta :=
    ((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hlog : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfloor, hlog, eventually_ge_atTop (2 : ℕ)] with N hfloor hlog hN
  intro Y hY j p hp
  by_cases hb : ∀ i, 1 ≤ p i ∧ p i ≤ (N : ℝ)
  · exact hbox N Y j p hlog hb
  let collar := (N : ℝ) / Real.log (N : ℝ) ^ 2
  let f (z : Fin (5 + r) → ℝ) := manuscriptWSeedCornerSmoothProfile N Y width collar
    (cornerEulerFlow p z) * ∏ i, Part3.originalDyadicWindow manuscriptWSeedCornerDyadicCutoff
      (j i : ℤ) (cornerEulerFlow p z i)
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hcolPos : 0 < collar := div_pos (zero_lt_one.trans hNr) (by positivity)
  have hcolLe : collar ≤ (N : ℝ) := (div_le_iff₀ (by positivity : 0 < Real.log (N : ℝ) ^ 2)).mpr
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hlog))
  have hsupport (z : Fin (5 + r) → ℝ) (hz : f z ≠ 0) (i : Fin (5 + r)) :
      1 ≤ cornerEulerFlow p z i ∧ cornerEulerFlow p z i ≤ (N : ℝ) := by
    let v := cornerEulerFlow p z
    have hv (j : Fin (5 + r)) : 0 < v j := mul_pos (hp j) (Real.exp_pos _)
    obtain ⟨hmin, _, hmax⟩ := manuscriptWSeedCornerSmoothProfile_support (by omega : 1 < N)
      hwidth hY hcolPos hv (left_ne_zero_of_mul hz)
    have htwo (j : Fin (5 + r)) : 2 ≤ v j :=
      (hfloor.trans (Real.rpow_le_rpow_of_exponent_le hNr.le
        (by dsimp only [eta]; linarith only [hreserve]))).trans (hmin j).le
    refine ⟨(by norm_num : (1 : ℝ) ≤ 2).trans (htwo i), ?_⟩
    classical
    let : Nontrivial (Fin (5 + r)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hji⟩ := exists_ne i
    have hvprod : 2 ≤ ∏ l ∈ Finset.univ.erase i, v l := by
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ v hj]
      exact (htwo j).trans (le_mul_of_one_le_right (hv j).le
        (Finset.one_le_prod (fun l _ => by linarith only [htwo l])))
    have hp2 : v i * 2 ≤ ∏ j, v j := by
      rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
      exact mul_le_mul_of_nonneg_left hvprod (hv i).le
    change v i ≤ (N : ℝ)
    linarith only [hp2, hmax, hcolLe]
  obtain ⟨i, hi⟩ := not_forall.mp hb
  have hcoord : ContinuousAt (fun z : Fin (5 + r) → ℝ => cornerEulerFlow p z i) 0 :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_apply i))).continuousAt
  have hzero : cornerEulerFlow p 0 i = p i := by simp [cornerEulerFlow]
  have hloc : f =ᶠ[𝓝 0] fun _ => 0 := by
    rcases not_and_or.mp hi with hlo | hhi
    · have hi' : cornerEulerFlow p 0 i < 1 := by rw [hzero]; exact lt_of_not_ge hlo
      filter_upwards [hcoord.eventually_lt continuousAt_const hi'] with z hz
      exact not_not.mp (fun hf => (not_lt_of_ge (hsupport z hf i).1) hz)
    · have hi' : (N : ℝ) < cornerEulerFlow p 0 i := by rw [hzero]; exact lt_of_not_ge hhi
      filter_upwards [continuousAt_const.eventually_lt hcoord hi'] with z hz
      exact not_not.mp (fun hf => (not_lt_of_ge (hsupport z hf i).2) hz)
  change ‖iteratedFDeriv ℝ n f 0‖ ≤ _
  rw [(hloc.iteratedFDeriv ℝ n).eq_of_nhds]
  have hz : ‖iteratedFDeriv ℝ n (fun _ : Fin (5 + r) → ℝ => (0 : ℝ)) 0‖ = 0 := by
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
    | succ n => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
  rw [hz]
  exact mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hlog) _)

end

end ImbalancedChen.P5U6CausalLevelGeometry
