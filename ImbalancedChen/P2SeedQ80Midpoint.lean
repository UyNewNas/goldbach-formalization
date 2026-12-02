import ImbalancedChen.P2SeedOriginalQ80Darboux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Second-order midpoint enclosures of the original seed expressions.
The grid uses directed point evaluations and an explicit curvature budget.
-/

namespace ImbalancedChen.P2SeedOriginalQ80Darboux

open Set MeasureTheory
open scoped Interval
open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricLogPointInterpreter

/-- Symbolic derivative. Its division nodes only use denominators already
required to be positive by the original expression. -/
def Expr.diff : Expr → Expr
  | .var => .rat 1
  | .rat _ => .rat 0
  | .add a b => .add a.diff b.diff
  | .sub a b => .sub a.diff b.diff
  | .mul a b => .add (.mul a.diff b) (.mul a b.diff)
  | .div a b => .sub (.div a.diff b) (.mul (.div a b) (.div b.diff b))
  | .log a => .div a.diff a

theorem Expr.diff_valid (e : Expr) {box : I80} (h : e.Valid box) :
    e.diff.Valid box := by
  induction e with
  | var | rat => trivial
  | add a b ha hb | sub a b ha hb =>
      exact ⟨ha h.1, hb h.2⟩
  | mul a b ha hb =>
      exact ⟨⟨ha h.1, h.2⟩, ⟨h.1, hb h.2⟩⟩
  | div a b ha hb =>
      exact ⟨⟨ha h.1, h.2⟩, ⟨h, hb h.2.1, h.2⟩⟩
  | log a ha =>
      exact ⟨ha h.1, h⟩

theorem Expr.hasDerivAt {box : I80} {x : ℝ} (hx : box.Contains x)
    (e : Expr) (h : e.Valid box) : HasDerivAt e.real (e.diff.real x) x := by
  induction e with
  | var =>
      change HasDerivAt (fun y : ℝ => y) ((1 : ℚ) : ℝ) x
      rw [Rat.cast_one]
      exact hasDerivAt_id x
  | rat q => simpa [Expr.diff, Expr.real] using hasDerivAt_const x (q : ℝ)
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | sub a b ha hb => exact (ha h.1).sub (hb h.2)
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | div a b ha hb =>
      have hb0 := (b.eval_positive hx h.2.1 h.2.2).ne'
      apply ((ha h.1).div (hb h.2.1) hb0).congr_deriv
      simp only [Expr.diff, Expr.real]
      field_simp
  | log a ha =>
      have ha0 := (a.eval_positive hx h.1 h.2).ne'
      exact (ha h.1).log ha0

/-- A cell cover including both endpoints of the entire grid. -/
theorem grid_cover {a b : ℚ} {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
    ∃ j : Fin n, x ∈ Icc (node a b n j : ℝ) (node a b n (j+1) : ℝ) := by
  have cover (k : ℕ) (hk : k ≤ n) (hkx : x ≤ (node a b n k : ℝ)) :
      x = a ∧ k = 0 ∨
        ∃ j : Fin n, x ∈ Icc (node a b n j : ℝ) (node a b n (j+1) : ℝ) := by
    induction k with
    | zero =>
        left
        exact ⟨hx.1.antisymm' (by simpa only [node_zero] using hkx), rfl⟩
    | succ k ih =>
        right
        by_cases hxl : (node a b n k : ℝ) ≤ x
        · exact ⟨⟨k, hk⟩, hxl, hkx⟩
        · rcases ih (by omega) (le_of_not_ge hxl) with ⟨heq, hk0⟩ | h
          · subst k
            exact ⟨⟨0, hk⟩, by simp [node_zero, heq], hkx⟩
          · exact h
  rcases cover n le_rfl (by simpa only [node_top a b hn] using hx.2) with ⟨_, h⟩ | h
  · omega
  · exact h

/-- A finite curvature bound, using the closed cell intervals of a coarse grid. -/
def CurvatureCheck (e : Expr) (a b : ℚ) (n : ℕ) (M : ℚ) : Prop :=
  ∀ j : Fin n, let bounds := e.diff.diff.eval (gridBox a b n j)
    e.Valid (gridBox a b n j) ∧ -M ≤ bounds.decodeLo ∧ bounds.decodeHi ≤ M

noncomputable instance (e : Expr) (a b : ℚ) (n : ℕ) (M : ℚ) :
    Decidable (CurvatureCheck e a b n M) := by
  unfold CurvatureCheck
  infer_instance

theorem curvature_sound {e : Expr} {a b M : ℚ} {n : ℕ}
    (hn : 0 < n) (h : CurvatureCheck e a b n M) {x : ℝ}
    (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
    HasDerivAt e.real (e.diff.real x) x ∧
      HasDerivAt e.diff.real (e.diff.diff.real x) x ∧
      ‖e.diff.diff.real x‖ ≤ (M : ℝ) := by
  obtain ⟨j,hj⟩ := grid_cover hn hx
  have hh := gridBox_contains a b n j hj
  obtain ⟨hv, hl, hu⟩ := h j
  have hval := e.diff.diff.eval_contains hh (e.diff.diff_valid (e.diff_valid hv))
  refine ⟨e.hasDerivAt hh hv, e.diff.hasDerivAt hh (e.diff_valid hv), ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  have hl' : -(M : ℝ) ≤ (e.diff.diff.eval (gridBox a b n j)).decodeLo := by exact_mod_cast hl
  have hu' : ((e.diff.diff.eval (gridBox a b n j)).decodeHi : ℝ) ≤ M := by exact_mod_cast hu
  exact ⟨hl'.trans hval.1, hval.2.trans hu'⟩

/-- Integrating the linear part at a midpoint contributes exactly its
midpoint value times the width. Two derivative bounds control the remainder. -/
theorem midpoint_mean_error {f df ddf : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hM : 0 ≤ M) (hd : ∀ x ∈ Icc a b, HasDerivAt f (df x) x)
    (hdd : ∀ x ∈ Icc a b, HasDerivAt df (ddf x) x)
    (hc : ∀ x ∈ Icc a b, ‖ddf x‖ ≤ M) :
    |(∫ x in a..b, f x) / (b-a) - f ((a+b)/2)| ≤ M*((b-a)/2)^2 := by
  let m : ℝ := (a+b)/2
  let affine : ℝ → ℝ := fun x => f m + df m * (x-m)
  let error : ℝ → ℝ := fun x => f x - affine x
  have hm : m ∈ Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hdist (x : ℝ) (hx : x ∈ Icc a b) : |x-m| ≤ (b-a)/2 := by
    rw [abs_le]
    dsimp [m]
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hlip (x : ℝ) (hx : x ∈ Icc a b) : ‖df x-df m‖ ≤ M*((b-a)/2) := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hdd y hy).hasDerivWithinAt) hc hm hx
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hdist x hx) hM)
  have hdA (x : ℝ) : HasDerivAt affine (df m) x := by
    simpa [affine] using (((hasDerivAt_id x).sub_const m).const_mul (df m)).const_add (f m)
  have hRem (x : ℝ) (hx : x ∈ Icc a b) : ‖error x‖ ≤ M*((b-a)/2)^2 := by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => ((hd y hy).sub (hdA y)).hasDerivWithinAt) hlip hm hx
    have h0 : error m = 0 := by simp [error, affine]
    change ‖error x - error m‖ ≤ _ at h
    rw [h0, sub_zero] at h
    rw [pow_two, ← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hdist x hx) (by positivity))
  have hf : IntervalIntegrable f volume a b :=
    (show ContinuousOn f (Icc a b) from fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hab.le
  have hAi : IntervalIntegrable affine volume a b :=
    (show Continuous affine by unfold affine; fun_prop).intervalIntegrable a b
  have hAiEq : (∫ x in a..b, affine x) = (b-a) * f m := by
    have haffc : Continuous (fun x : ℝ => df m * (x - m)) := by fun_prop
    have hid : IntervalIntegrable (fun x : ℝ => x) volume a b :=
      continuous_id.intervalIntegrable a b
    simp only [affine]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (haffc.intervalIntegrable a b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hid intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    dsimp [m]
    ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := error) (C := M*((b-a)/2)^2) (fun x hx => by
      rw [uIoc_of_le hab.le] at hx
      exact hRem x ⟨hx.1.le, hx.2⟩)
  change ‖∫ x in a..b, f x - affine x‖ ≤ _ at hb
  rw [intervalIntegral.integral_sub hf hAi, hAiEq, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab)] at hb
  change |(∫ x in a..b, f x) / (b-a) - f m| ≤ _
  rw [div_sub' (sub_pos.mpr hab).ne', abs_div, abs_of_pos (sub_pos.mpr hab)]
  apply (div_le_iff₀ (sub_pos.mpr hab)).2
  simpa only [mul_comm] using hb

def midpoint (a b : ℚ) (n j : ℕ) : ℚ := (node a b n j + node a b n (j+1))/2

def MidpointsValid (e : Expr) (a b : ℚ) (n : ℕ) : Prop :=
  ∀ j : Fin n, e.Valid (I80.point (midpoint a b n j))

noncomputable instance (e : Expr) (a b : ℚ) (n : ℕ) : Decidable (MidpointsValid e a b n) := by
  unfold MidpointsValid
  infer_instance

def midpointRadius (a b M : ℚ) (n : ℕ) : ℚ := M * (step a b n / 2)^2

/-- Set the enclosure radius once for the composite mean, using the same
curvature bound and width on every cell. -/
def midpointEnclosure (e : Expr) (a b M : ℚ) (n : ℕ) : I80 :=
  let values := sumCells (fun j => e.eval (I80.point (midpoint a b n j))) n
  let radius := (n : ℤ) * (I80.point (midpointRadius a b M n)).hi
  (⟨values.lo - radius, values.hi + radius⟩ : I80).mul (I80.point (step a b n))

private theorem grid_cell_subset {a b : ℚ} {n j : ℕ} (hab : a < b) (hn : 0 < n)
    (hj : j < n) :
    Icc (node a b n j : ℝ) (node a b n (j+1) : ℝ) ⊆ Icc (a : ℝ) (b : ℝ) := by
  have mono : Monotone fun k => node a b n k := by
    intro k l hkl
    have hrat : (k : ℚ) ≤ (l : ℚ) := by exact_mod_cast hkl
    have hnR : 0 ≤ (n : ℚ) := Nat.cast_nonneg n
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrat (sub_nonneg.mpr hab.le)) hnR)
  intro x hx
  have ha : (a : ℝ) ≤ (node a b n j : ℝ) := by
    have h := mono (Nat.zero_le j)
    change node a b n 0 ≤ node a b n j at h
    rw [node_zero] at h
    exact_mod_cast h
  have hb : (node a b n (j+1) : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (show node a b n (j+1) ≤ b by
      conv_rhs => rw [← node_top a b hn]
      exact mono (Nat.succ_le_of_lt hj))
  exact ⟨ha.trans hx.1, hx.2.trans hb⟩

theorem midpointEnclosure_contains (e : Expr) (a b M : ℚ) (n coarse : ℕ)
    (hab : a < b) (hn : 0 < n) (hcoarse : 0 < coarse) (hM : 0 ≤ M)
    (hc : CurvatureCheck e a b coarse M) (hv : MidpointsValid e a b n) :
    (midpointEnclosure e a b M n).Contains (∫ u in (a : ℝ)..(b : ℝ), e.real u) := by
  let values : ℕ → I80 := fun j => e.eval (I80.point (midpoint a b n j))
  let R := (I80.point (midpointRadius a b M n)).hi
  let pad : ℕ → I80 := fun j => ⟨(values j).lo-R, (values j).hi+R⟩
  have hd : 0 < (step a b n : ℝ) := by exact_mod_cast step_pos hab hn
  have hMR : (0 : ℝ) ≤ M := by exact_mod_cast hM
  have hwidth (j : ℕ) : (node a b n (j+1) : ℝ) - (node a b n j : ℝ) =
      (step a b n : ℝ) := by exact_mod_cast node_step a b n j
  have hderiv (j : ℕ) (hj : j < n) (u : ℝ)
      (hu : u ∈ Icc (node a b n j : ℝ) (node a b n (j+1) : ℝ)) :=
    curvature_sound hcoarse hc (grid_cell_subset hab hn hj hu)
  have hi (j : ℕ) (hj : j < n) : IntervalIntegrable e.real volume
      (node a b n j : ℝ) (node a b n (j+1) : ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc
    · exact (sub_pos.mp ((hwidth j).trans_gt hd)).le
    · intro u hu
      exact (hderiv j hj u hu).1.continuousAt.continuousWithinAt
  have hmean (j : ℕ) (hj : j < n) :
      (pad j).Contains ((∫ u in (node a b n j : ℝ)..(node a b n (j+1) : ℝ), e.real u) /
        (step a b n : ℝ)) := by
    have hw := hwidth j
    have herr := midpoint_mean_error (sub_pos.mp (hw.trans_gt hd)) hMR
      (fun u hu => (hderiv j hj u hu).1) (fun u hu => (hderiv j hj u hu).2.1)
      (fun u hu => (hderiv j hj u hu).2.2)
    rw [hw, abs_le] at herr
    have hm : ((midpoint a b n j : ℚ) : ℝ) =
        ((node a b n j : ℝ) + (node a b n (j+1) : ℝ))/2 := by
      simp [midpoint]
    rw [← hm] at herr
    have hv' := (contains_iff _ _).1 (e.eval_contains
      (I80.point_contains (midpoint a b n j)) (hv ⟨j,hj⟩))
    have hR := ((contains_iff _ _).1 (I80.point_contains (midpointRadius a b M n))).2
    change ((midpointRadius a b M n : ℚ) : ℝ) ≤ decode R at hR
    push_cast [midpointRadius] at hR
    apply (contains_iff _ _).2
    change decode ((values j).lo - R) ≤ _ ∧ _ ≤ decode ((values j).hi + R)
    simp only [decode, Int.cast_sub, Int.cast_add, sub_div, add_div] at hv' hR ⊢
    change ((values j).lo : ℝ) / (Q : ℝ) ≤ _ ∧ _ ≤ ((values j).hi : ℝ) / (Q : ℝ) at hv'
    exact ⟨by linarith only [hv'.1, herr.1, hR], by linarith only [hv'.2, herr.2, hR]⟩
  have hs := (sumCells_contains e a b n pad hi hmean n le_rfl).2
  rw [node_top a b hn] at hs
  have hpad (k : ℕ) :
      sumCells pad k =
        ⟨(sumCells values k).lo - k * R, (sumCells values k).hi + k * R⟩ := by
    induction k with
    | zero => simp [sumCells, I80.raw]
    | succ k ih =>
        rw [sumCells, ih, sumCells]
        simp only [pad, I80.add, Nat.cast_succ]
        congr 1 <;> ring
  rw [hpad] at hs
  have hp := I80.mul_contains hs (I80.point_contains (step a b n))
  simpa only [midpointEnclosure, div_mul_cancel₀ _ hd.ne'] using hp

end ImbalancedChen.P2SeedOriginalQ80Darboux
