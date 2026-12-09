import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Push
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The literal eight-branch variable envelope

At residue exponent `alpha = 1` and spectral exponent `7/32`, this file
retains all eight branches and every gate in the manuscript's definition.
It proves the six-branch identity on `0 ≤ z ≤ y ≤ x ≤ 25/128`, including
the boundary `z = 0`. This is an algebraic result, not a distribution or
sieve estimate, and makes no claim for perturbed residue exponents.

Reference: manuscript section "A continuous six-branch expression on the
ordered domain", `variable-envelope-simplification.tex`; the starting
functions specialize Lichtman, arXiv:2309.08522v1, (6.2) and (6.4).
-/

namespace ImbalancedChen
namespace VariableEnvelope

noncomputable section

/-- The crossing point of the two active affine branches. -/
def mu : ℝ := 25 / 128

/-- The global upper bound for the simplified level. -/
def cap : ℝ := 153 / 256

def A (t : ℝ) : ℝ := (1 + t) / 2
def C (t : ℝ) : ℝ := 57 / 64 - 3 / 2 * t
def B (t : ℝ) : ℝ := cap - 3 / 8 * t

/-- The original three-way minimum, before removing its middle branch. -/
def v (t : ℝ) : ℝ := min (A t) (min ((32 - 34 * t) / 39) (C t))

/-- The original gate: retain the value at equality, and return zero on failure. -/
def psi (a b : ℝ) : ℝ := if b ≤ a then a else 0

/-- The inner minimum in the original `w` branch. -/
def wInner (_a b c : ℝ) : ℝ :=
  min ((66 - 34 * c) / 107) (min (B c) (1 - 2 * b))

/-- The original gated `w` branch. -/
def w (a b c : ℝ) : ℝ := psi (wInner a b c) (A a)

/-- All eight original branches, with both `w` and both pair gates intact. -/
def original (x y z : ℝ) : ℝ :=
  max (v x) (max (v y) (max (v (x + y)) (max (v (x + y + z))
    (max (w x y z) (max (w x z y)
      (max (psi (v (x + z)) (x + 2 * y + z))
        (psi (v (y + z)) (2 * x + y + z))))))))

/-- The six continuous branches, asserted equal to `original` only on the ordered domain. -/
def six (x y z : ℝ) : ℝ :=
  max (v x) (max (v (x + y)) (max (v (x + y + z))
    (max (B z) (max (v (x + z)) (v (y + z))))))

/-- The closed ordered domain; the manuscript additionally assumes `0 < z`. -/
def Ordered (x y z : ℝ) : Prop := 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ≤ mu

/-- The middle affine branch is redundant (even for negative inputs). -/
theorem v_eq_min (t : ℝ) : v t = min (A t) (C t) := by
  have h : min (A t) (C t) ≤ (32 - 34 * t) / 39 := by
    by_cases ht : t ≤ mu
    · exact (min_le_left _ _).trans (by dsimp [A, mu] at *; linarith)
    · exact (min_le_right _ _).trans (by dsimp [C, mu] at *; linarith)
  apply le_antisymm
  · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
  · exact le_min (min_le_left _ _) (le_min h (min_le_right _ _))

theorem v_eq_A {t : ℝ} (ht : t ≤ mu) : v t = A t := by
  rw [v_eq_min, min_eq_left]
  dsimp [A, C, mu] at *
  linarith

theorem v_eq_C {t : ℝ} (ht : mu ≤ t) : v t = C t := by
  rw [v_eq_min, min_eq_right]
  dsimp [A, C, mu] at *
  linarith

theorem v_le_cap (t : ℝ) : v t ≤ cap := by
  by_cases ht : t ≤ mu
  · rw [v_eq_A ht]
    dsimp [A, mu, cap] at *
    linarith
  · rw [v_eq_C (le_of_not_ge ht)]
    dsimp [C, mu, cap] at *
    linarith

/-- Both original inner minima reduce to `B` on the required coordinate ranges. -/
theorem wInner_eq_B (a : ℝ) {b c : ℝ} (hb : b ≤ mu) (hc : 0 ≤ c) :
    wInner a b c = B c := by
  have h₁ : B c ≤ (66 - 34 * c) / 107 := by
    dsimp [B, cap]; linarith
  have h₂ : B c ≤ 1 - 2 * b := by
    dsimp [B, cap, mu] at *; linarith
  simp only [wInner, min_eq_left h₂, min_eq_right h₁]

/-- A nonnegative baseline absorbs a failed gate. -/
theorem max_psi_eq {b a t : ℝ} (hb : 0 ≤ b) (hgate : b ≤ a → t ≤ a) :
    max b (psi a t) = max b a := by
  by_cases ht : t ≤ a
  · simp [psi, ht]
  · have hab : a ≤ b := le_of_not_ge (fun h => ht (hgate h))
    simp [psi, ht, max_eq_left hb, max_eq_left hab]

/-- A winning pair branch has a strictly positive uniform gate surplus.
The generalized statement makes both original pair gates immediate instances. -/
theorem pair_gate_margin {x s r : ℝ} (hx : x ≤ mu) (hr : r ≤ x)
    (hwin : v x ≤ v s) : 3 / 256 ≤ v s - (s + 2 * r) := by
  rw [v_eq_A hx] at hwin
  have hs : A x ≤ C s := hwin.trans (by rw [v_eq_min]; exact min_le_right _ _)
  rw [v_eq_min]
  have hA : s + 2 * r + 3 / 256 ≤ A s := by
    dsimp [A, C, mu] at *; linarith
  have hC : s + 2 * r + 3 / 256 ≤ C s := by
    dsimp [A, C, mu] at *; linarith
  linarith [le_min hA hC]

theorem xz_gate_margin {x y z : ℝ} (h : Ordered x y z)
    (hwin : v x ≤ v (x + z)) :
    3 / 256 ≤ v (x + z) - (x + 2 * y + z) := by
  have hm := pair_gate_margin h.2.2.2 h.2.2.1 hwin
  linarith

theorem yz_gate_margin {x y z : ℝ} (h : Ordered x y z)
    (hwin : v x ≤ v (y + z)) :
    3 / 256 ≤ v (y + z) - (2 * x + y + z) := by
  have hm := pair_gate_margin h.2.2.2 (le_refl x) hwin
  linarith

private theorem max_base_max (b a c : ℝ) :
    max b (max a c) = max (max b a) (max b c) := by
  apply le_antisymm <;> simp only [max_le_iff] <;> simp

/-- The original eight branches equal the six ungated branches on the ordered domain.
No branch equality, continuity, or analytic estimate is assumed. -/
theorem original_eq_six {x y z : ℝ} (h : Ordered x y z) :
    original x y z = six x y z := by
  rcases h with ⟨hz, hzy, hyx, hx⟩
  have hy : y ≤ mu := hyx.trans hx
  have hzmu : z ≤ mu := hzy.trans hy
  have hy0 : 0 ≤ y := hz.trans hzy
  have hx0 : 0 ≤ x := hy0.trans hyx
  have hb : 0 ≤ v x := by rw [v_eq_A hx]; dsimp [A]; linarith
  have hvy : v y ≤ v x := by rw [v_eq_A hy, v_eq_A hx]; dsimp [A]; linarith
  have hBy : B y ≤ B z := by dsimp [B]; linarith
  have hw₁ : max (v x) (w x y z) = max (v x) (B z) := by
    rw [w, wInner_eq_B x hy hz]
    exact max_psi_eq hb (by intro hh; simpa only [v_eq_A hx] using hh)
  have hw₂ : max (v x) (w x z y) = max (v x) (B y) := by
    rw [w, wInner_eq_B x hzmu hy0]
    exact max_psi_eq hb (by intro hh; simpa only [v_eq_A hx] using hh)
  have hp₁ : max (v x) (psi (v (x + z)) (x + 2 * y + z)) =
      max (v x) (v (x + z)) := by
    apply max_psi_eq hb
    intro hh
    have hm := xz_gate_margin ⟨hz, hzy, hyx, hx⟩ hh
    linarith
  have hp₂ : max (v x) (psi (v (y + z)) (2 * x + y + z)) =
      max (v x) (v (y + z)) := by
    apply max_psi_eq hb
    intro hh
    have hm := yz_gate_margin ⟨hz, hzy, hyx, hx⟩ hh
    linarith
  have hsplit (a b c d e f g : ℝ) :
      max (v x) (max a (max b (max c (max d (max e (max f g)))))) =
      max (max (v x) a) (max (max (v x) b) (max (max (v x) c)
        (max (max (v x) d) (max (max (v x) e)
          (max (max (v x) f) (max (v x) g)))))) := by
    repeat rw [max_base_max (v x)]
  unfold original
  rw [hsplit, max_eq_left hvy, hw₁, hw₂, hp₁, hp₂]
  unfold six
  have habs : max (B z) (B y) = B z := max_eq_left hBy
  calc
    _ = max (v x) (max (v (x + y)) (max (v (x + y + z))
        (max (max (B z) (B y)) (max (v (x + z)) (v (y + z)))))) := by
          apply le_antisymm <;> simp only [max_le_iff] <;> simp
    _ = _ := by rw [habs]

end

end VariableEnvelope
namespace VariableEnvelope
noncomputable section
theorem v_le_six (x y z : ℝ) : v x ≤ six x y z := by
  exact le_max_left _ _

theorem B_le_six (x y z : ℝ) : B z ≤ six x y z := by
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

def qA (t : ℚ) : ℚ := (1 + t) / 2
def qC (t : ℚ) : ℚ := 57 / 64 - 3 / 2 * t
def qB (t : ℚ) : ℚ := 153 / 256 - 3 / 8 * t
def qV (t : ℚ) : ℚ := min (qA t) (qC t)
def qVLo (l u : ℚ) : ℚ := min (qA l) (qC u)
def qVHi (l u : ℚ) : ℚ :=
  if l ≤ 25 / 128 ∧ 25 / 128 ≤ u then 153 / 256 else max (qV l) (qV u)

theorem cast_qA (t : ℚ) : (qA t : ℝ) = A t := by
  simp [qA, A]

theorem cast_qC (t : ℚ) : (qC t : ℝ) = C t := by
  simp [qC, C]

theorem cast_qB (t : ℚ) : (qB t : ℝ) = B t := by
  simp [qB, B, cap]

theorem cast_qV (t : ℚ) : (qV t : ℝ) = v t := by
  simp [qV, v_eq_min, cast_qA, cast_qC]

theorem cast_qVLo (l u : ℚ) : (qVLo l u : ℝ) = min (A l) (C u) := by
  simp [qVLo, cast_qA, cast_qC]

theorem qVLo_le_v {l u : ℚ} {t : ℝ} (hl : (l : ℝ) ≤ t) (hu : t ≤ (u : ℝ)) :
    (qVLo l u : ℝ) ≤ v t := by
  rw [cast_qVLo, v_eq_min]
  apply min_le_min
  · dsimp [A]; linarith
  · dsimp [C]; linarith

theorem v_le_qVHi {l u : ℚ} {t : ℝ} (hl : (l : ℝ) ≤ t) (hu : t ≤ (u : ℝ)) :
    v t ≤ (qVHi l u : ℝ) := by
  unfold qVHi
  split_ifs with h
  · simpa [cap] using v_le_cap t
  · simp only [Rat.cast_max, cast_qV]
    by_cases hlu : u ≤ 25 / 128
    · have hur : (u : ℝ) ≤ mu := by
        have hh : (u : ℝ) ≤ ((25 / 128 : ℚ) : ℝ) := Rat.cast_le.mpr hlu
        norm_num [mu] at hh ⊢
        exact hh
      rw [v_eq_A (hu.trans hur), v_eq_A hur]
      apply le_max_of_le_right
      dsimp [A]; linarith
    · have hll : (25 / 128 : ℚ) < l := by
        have hmu : (25 / 128 : ℚ) ≤ u := le_of_not_ge hlu
        exact lt_of_not_ge (fun hh => h ⟨hh, hmu⟩)
      have hlr : mu ≤ (l : ℝ) := by
        have hh : ((25 / 128 : ℚ) : ℝ) ≤ (l : ℝ) := Rat.cast_le.mpr (le_of_lt hll)
        norm_num [mu] at hh ⊢
        exact hh
      rw [v_eq_C (hlr.trans hl), v_eq_C hlr]
      apply le_max_of_le_left
      dsimp [C]; linarith

theorem qV_eq_qA {t : ℚ} (h : t ≤ 25 / 128) : qV t = qA t := by
  apply min_eq_left
  dsimp [qA, qC]; linarith

theorem qV_eq_qC {t : ℚ} (h : 25 / 128 ≤ t) : qV t = qC t := by
  apply min_eq_right
  dsimp [qA, qC]; linarith

/-- The interval enclosure shrinks at most linearly, even when it crosses `mu`. -/
theorem qVHi_sub_qVLo_le {l u : ℚ} (hlu : l ≤ u) :
    qVHi l u - qVLo l u ≤ 3 / 2 * (u - l) := by
  unfold qVHi qVLo
  split_ifs with h
  · rcases h with ⟨hl, hu⟩
    rcases le_total (qA l) (qC u) with ha | hc
    · rw [min_eq_left ha]; dsimp [qA]; linarith
    · rw [min_eq_right hc]; dsimp [qC]; linarith
  · by_cases hu : u ≤ 25 / 128
    · rw [qV_eq_qA (hlu.trans hu), qV_eq_qA hu]
      have hmono : qA l ≤ qA u := by dsimp [qA]; linarith
      have hsmall : qA l ≤ qC u := by dsimp [qA, qC]; linarith
      rw [max_eq_right hmono, min_eq_left hsmall]
      dsimp [qA]; linarith
    · have hl : (25 / 128 : ℚ) ≤ l := by
        exact le_of_not_ge (fun hh => h ⟨hh, le_of_not_ge hu⟩)
      rw [qV_eq_qC hl, qV_eq_qC (hl.trans hlu)]
      have hmono : qC u ≤ qC l := by dsimp [qC]; linarith
      have hsmall : qC u ≤ qA l := by dsimp [qA, qC]; linarith
      rw [max_eq_left hmono, min_eq_right hsmall]
      dsimp [qC]; linarith

private theorem abs_min_sub_min_le {a b c e d : ℝ}
    (hac : |a - c| ≤ d) (hbe : |b - e| ≤ d) :
    |min a b - min c e| ≤ d := by
  exact (_root_.abs_min_sub_min_le_max a b c e).trans (max_le hac hbe)

private theorem abs_max_sub_max_le {a b c e d : ℝ}
    (hac : |a - c| ≤ d) (hbe : |b - e| ≤ d) :
    |max a b - max c e| ≤ d := by
  exact (_root_.abs_max_sub_max_le_max a b c e).trans (max_le hac hbe)

/-- The scalar tent has Lipschitz constant `3/2`, globally. -/
theorem v_abs_sub_le_of_le {s t d : ℝ} (h : |s - t| ≤ d) :
    |v s - v t| ≤ 3 / 2 * d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  rcases abs_le.mp h with ⟨h₁, h₂⟩
  rw [v_eq_min, v_eq_min]
  apply abs_min_sub_min_le
  · apply abs_le.mpr; dsimp [A]; constructor <;> linarith
  · apply abs_le.mpr; dsimp [C]; constructor <;> linarith

structure RationalBox where
  lx : ℚ
  ux : ℚ
  ly : ℚ
  uy : ℚ
  lz : ℚ
  uz : ℚ
  deriving DecidableEq, Repr

namespace RationalBox

def InBox (b : RationalBox) (x y z : ℝ) : Prop :=
  (b.lx : ℝ) ≤ x ∧ x ≤ b.ux ∧ (b.ly : ℝ) ≤ y ∧ y ≤ b.uy ∧
    (b.lz : ℝ) ≤ z ∧ z ≤ b.uz

def ValidPoint (b : RationalBox) (x y z : ℝ) : Prop :=
  b.InBox x y z ∧ Ordered x y z

def WellFormed (b : RationalBox) : Prop := b.lx ≤ b.ux ∧ b.ly ≤ b.uy ∧ b.lz ≤ b.uz

def width (b : RationalBox) : ℚ :=
  max 0 (max (b.ux - b.lx) (max (b.uy - b.ly) (b.uz - b.lz)))

theorem wellFormed_of_inBox {b : RationalBox} {x y z : ℝ} (h : b.InBox x y z) :
    b.WellFormed := by
  rcases h with ⟨hlx, hux, hly, huy, hlz, huz⟩
  exact ⟨Rat.cast_le.mp (hlx.trans hux), Rat.cast_le.mp (hly.trans huy),
    Rat.cast_le.mp (hlz.trans huz)⟩

theorem width_nonneg (b : RationalBox) : 0 ≤ b.width := le_max_left _ _

theorem coordinate_widths_le (b : RationalBox) :
    b.ux - b.lx ≤ b.width ∧ b.uy - b.ly ≤ b.width ∧ b.uz - b.lz ≤ b.width := by
  simp [width]

end RationalBox
def extendedFirstStop : ℝ := 19 / 96

def extendedDistributionCap : ℝ := 299 / 500

theorem rationalInterval_v_error {l u : ℚ} {x : ℝ}
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    v x - qVLo l u ≤ (3 / 2 : ℝ) * ((u : ℝ) - l) := by
  have hlu : l ≤ u := by exact_mod_cast hl.trans hu
  have hg : (qVHi l u : ℝ) - qVLo l u ≤ (3 / 2 : ℝ) * ((u : ℝ) - l) := by
    have hh := Rat.cast_le (K := ℝ) |>.mpr (qVHi_sub_qVLo_le hlu)
    push_cast at hh
    exact hh
  linarith [v_le_qVHi hl hu]

end
end VariableEnvelope
namespace HistoricalThirdCoarse
noncomputable section
open VariableEnvelope
def xzGap (b : RationalBox) : ℝ :=
  v ((b.ux : ℝ) + b.uz) - ((b.ux : ℝ) + 2 * b.uy + b.uz)

/-- Exact whole-rectangle infimum of the complete yz selected-gate gap. -/
def yzGap (b : RationalBox) : ℝ :=
  v ((b.uy : ℝ) + b.uz) - (2 * (b.ux : ℝ) + b.uy + b.uz)

def rescue (b : RationalBox) : ℚ := max (qA b.lx) (qB b.uz)

theorem rescue_le {b : RationalBox} {x y z : ℝ} (h : b.InBox x y z) :
    (rescue b : ℝ) ≤ max (A x) (VariableEnvelope.B z) := by
  simp only [rescue, Rat.cast_max, cast_qA, cast_qB]
  apply max_le_max <;> dsimp [A, VariableEnvelope.B] <;> linarith [h.1, h.2.2.2.2.2]

def fullGamma (e : ℝ) (b : RationalBox) : ℚ :=
  let g0 := qVLo b.lx b.ux
  max g0 (max (qVLo (b.lx + b.ly) (b.ux + b.uy))
    (max (qVLo (b.lx + b.ly + b.lz) (b.ux + b.uy + b.uz))
      (max (rescue b)
        (max (if e ≤ xzGap b then qVLo (b.lx + b.lz) (b.ux + b.uz) else g0)
          (if e ≤ yzGap b then qVLo (b.ly + b.lz) (b.uy + b.uz) else g0)))))

/-- The full rule is used only wholly below mu-4e; every other box uses v. -/
def gamma (e : ℝ) (b : RationalBox) : ℚ :=
  if (b.ux : ℝ) ≤ mu - 4 * e then fullGamma e b else qVLo b.lx b.ux

def initial (e : ℝ) : ℝ := extendedDistributionCap - 2 * e

def levelExponent (e : ℝ) (b : RationalBox) : ℝ := (gamma e b : ℝ) - 2 * e

theorem baseline_le_fullGamma (e : ℝ) (b : RationalBox) :
    qVLo b.lx b.ux ≤ fullGamma e b := le_max_left _ _

theorem fullGamma_le_original (e : ℝ) (b : RationalBox) {x y z : ℝ}
    (ht : b.InBox x y z) (ho : Ordered x y z) :
    (fullGamma e b : ℝ) ≤ original x y z := by
  have h0 := qVLo_le_v ht.1 ht.2.1
  have hxy : (qVLo (b.lx + b.ly) (b.ux + b.uy) : ℝ) ≤ v (x + y) := by
    apply qVLo_le_v <;> push_cast <;> linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1]
  have hxyz : (qVLo (b.lx + b.ly + b.lz) (b.ux + b.uy + b.uz) : ℝ) ≤
      v (x + y + z) := by
    apply qVLo_le_v <;> push_cast <;>
      linarith [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2]
  have hxz : (qVLo (b.lx + b.lz) (b.ux + b.uz) : ℝ) ≤ v (x + z) := by
    apply qVLo_le_v <;> push_cast <;> linarith [ht.1, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2]
  have hyz : (qVLo (b.ly + b.lz) (b.uy + b.uz) : ℝ) ≤ v (y + z) := by
    apply qVLo_le_v <;> push_cast <;>
      linarith [ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2]
  have hs0 := v_le_six x y z
  have hsxy : v (x + y) ≤ six x y z := by simp [six]
  have hsxyz : v (x + y + z) ≤ six x y z := by simp [six]
  have hsxz : v (x + z) ≤ six x y z := by simp [six]
  have hsyz : v (y + z) ≤ six x y z := by simp [six]
  have hr : (rescue b : ℝ) ≤ six x y z := by
    apply (rescue_le ht).trans
    rw [← v_eq_A ho.2.2.2]
    exact max_le hs0 (B_le_six x y z)
  rw [original_eq_six ho]
  unfold fullGamma
  simp only [Rat.cast_max, max_le_iff]
  refine ⟨h0.trans hs0, hxy.trans hsxy, hxyz.trans hsxyz, hr, ?_, ?_⟩
  · split_ifs
    · exact hxz.trans hsxz
    · exact h0.trans hs0
  · split_ifs
    · exact hyz.trans hsyz
    · exact h0.trans hs0

end
end HistoricalThirdCoarse
namespace P5HistoricalRectangularGammaTransport
noncomputable section
open VariableEnvelope HistoricalThirdCoarse
theorem coordinate_widths (b : RationalBox) (chi : ℝ)
    (hw : (b.width : ℝ) ≤ chi) :
    (b.ux : ℝ) - b.lx ≤ chi ∧ (b.uy : ℝ) - b.ly ≤ chi ∧
      (b.uz : ℝ) - b.lz ≤ chi := by
  have hx : (b.ux : ℝ) - b.lx ≤ b.width := by
    exact_mod_cast b.coordinate_widths_le.1
  have hy : (b.uy : ℝ) - b.ly ≤ b.width := by
    exact_mod_cast b.coordinate_widths_le.2.1
  have hz : (b.uz : ℝ) - b.lz ≤ b.width := by
    exact_mod_cast b.coordinate_widths_le.2.2
  exact ⟨hx.trans hw, hy.trans hw, hz.trans hw⟩

/-- The actual upper-corner selected gaps lose at most 7 chi. -/
theorem pair_gap_lower (b : RationalBox) (chi : ℝ)
    (hw : (b.width : ℝ) ≤ chi) {x y z : ℝ} (ht : b.InBox x y z) :
    v (x + z) - (x + 2 * y + z) - 7 * chi ≤ xzGap b ∧
      v (y + z) - (2 * x + y + z) - 7 * chi ≤ yzGap b := by
  obtain ⟨hx, hy, hz⟩ := coordinate_widths b chi hw
  have hxz : |((b.ux : ℝ) + b.uz) - (x + z)| ≤ 2 * chi := by
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2]
  have hyz : |((b.uy : ℝ) + b.uz) - (y + z)| ≤ 2 * chi := by
    apply abs_le.mpr
    constructor <;> linarith [ht.2.2.1, ht.2.2.2.1,
      ht.2.2.2.2.1, ht.2.2.2.2.2]
  have hvxz := (abs_le.mp (v_abs_sub_le_of_le hxz)).1
  have hvyz := (abs_le.mp (v_abs_sub_le_of_le hyz)).1
  constructor <;> dsimp only [xzGap, yzGap] <;>
    linarith [ht.1, ht.2.2.1, ht.2.2.2.2.1]

theorem winning_pairs_admitted (e chi : ℝ) (b : RationalBox)
    (hw : (b.width : ℝ) ≤ chi) {x y z : ℝ} (ht : b.InBox x y z)
    (ho : Ordered x y z) (hfine : e + 7 * chi ≤ 3 / 256) :
    (v x ≤ v (x + z) → e ≤ xzGap b) ∧
      (v x ≤ v (y + z) → e ≤ yzGap b) := by
  have hg := pair_gap_lower b chi hw ht
  constructor
  · intro hwin
    have hm := xz_gate_margin ho hwin
    linarith [hg.1]
  · intro hwin
    have hm := yz_gate_margin ho hwin
    linarith [hg.2]

/-- All six original branches, including both selected nonleading pairs
and the max(A,W) rescue, feed the independently defined rectangular rule.
No branch choice, pair licence or approximation estimate is an input. -/
theorem fullGamma_error (e chi : ℝ) (b : RationalBox)
    (hchi : 0 ≤ chi) (hw : (b.width : ℝ) ≤ chi)
    {x y z : ℝ} (ht : b.InBox x y z) (ho : Ordered x y z)
    (hfine : e + 7 * chi ≤ 3 / 256) :
    0 ≤ six x y z - (fullGamma e b : ℝ) ∧
      six x y z - (fullGamma e b : ℝ) ≤ (9 / 2 : ℝ) * chi := by
  obtain ⟨hx, hy, hz⟩ := coordinate_widths b chi hw
  have hbase := rationalInterval_v_error ht.1 ht.2.1
  have hxy := rationalInterval_v_error
    (l := b.lx + b.ly) (u := b.ux + b.uy) (x := x + y)
    (by push_cast; linarith [ht.1, ht.2.2.1])
    (by push_cast; linarith [ht.2.1, ht.2.2.2.1])
  have hxyz := rationalInterval_v_error
    (l := b.lx + b.ly + b.lz) (u := b.ux + b.uy + b.uz) (x := x + y + z)
    (by push_cast; linarith [ht.1, ht.2.2.1, ht.2.2.2.2.1])
    (by push_cast; linarith [ht.2.1, ht.2.2.2.1, ht.2.2.2.2.2])
  have hxz := rationalInterval_v_error
    (l := b.lx + b.lz) (u := b.ux + b.uz) (x := x + z)
    (by push_cast; linarith [ht.1, ht.2.2.2.2.1])
    (by push_cast; linarith [ht.2.1, ht.2.2.2.2.2])
  have hyz := rationalInterval_v_error
    (l := b.ly + b.lz) (u := b.uy + b.uz) (x := y + z)
    (by push_cast; linarith [ht.2.2.1, ht.2.2.2.2.1])
    (by push_cast; linarith [ht.2.2.2.1, ht.2.2.2.2.2])
  push_cast at hxy hxyz hxz hyz
  have hb : (qVLo b.lx b.ux : ℝ) ≤ fullGamma e b := by
    exact_mod_cast baseline_le_fullGamma e b
  have hp : (qVLo (b.lx + b.ly) (b.ux + b.uy) : ℝ) ≤ fullGamma e b := by
    simp [fullGamma]
  have ht3 : (qVLo (b.lx + b.ly + b.lz) (b.ux + b.uy + b.uz) : ℝ) ≤
      fullGamma e b := by simp [fullGamma]
  have hr : (rescue b : ℝ) ≤ fullGamma e b := by simp [fullGamma]
  have hWr : VariableEnvelope.B z - (3 / 8 : ℝ) * chi ≤ (rescue b : ℝ) := by
    simp only [rescue, Rat.cast_max, cast_qA, cast_qB]
    apply le_max_of_le_right
    dsimp only [VariableEnvelope.B]
    linarith [ht.2.2.2.2.1]
  have hpair := winning_pairs_admitted e chi b hw ht ho hfine
  have hXZ : v (x + z) ≤ (fullGamma e b : ℝ) + (9 / 2 : ℝ) * chi := by
    by_cases hwin : v x ≤ v (x + z)
    · have hg : (qVLo (b.lx + b.lz) (b.ux + b.uz) : ℝ) ≤ fullGamma e b := by
        simp [fullGamma, hpair.1 hwin]
      linarith
    · have hlose := lt_of_not_ge hwin
      linarith
  have hYZ : v (y + z) ≤ (fullGamma e b : ℝ) + (9 / 2 : ℝ) * chi := by
    by_cases hwin : v x ≤ v (y + z)
    · have hg : (qVLo (b.ly + b.lz) (b.uy + b.uz) : ℝ) ≤ fullGamma e b := by
        simp [fullGamma, hpair.2 hwin]
      linarith
    · have hlose := lt_of_not_ge hwin
      linarith
  have hupper := fullGamma_le_original e b ht ho
  rw [original_eq_six ho] at hupper
  refine ⟨sub_nonneg.mpr hupper, ?_⟩
  have hmax : six x y z ≤ (fullGamma e b : ℝ) + (9 / 2 : ℝ) * chi := by
    unfold six
    exact max_le (by linarith) (max_le (by linarith)
      (max_le (by linarith) (max_le (by linarith) (max_le hXZ hYZ))))
  linarith


#print axioms VariableEnvelope.original_eq_six
#print axioms VariableEnvelope.pair_gate_margin
#print axioms VariableEnvelope.xz_gate_margin
#print axioms VariableEnvelope.yz_gate_margin
#print axioms VariableEnvelope.qVLo_le_v
#print axioms VariableEnvelope.qVHi_sub_qVLo_le
#print axioms VariableEnvelope.v_abs_sub_le_of_le
#print axioms VariableEnvelope.rationalInterval_v_error
#print axioms VariableEnvelope.RationalBox.coordinate_widths_le
#print axioms HistoricalThirdCoarse.fullGamma_le_original
#print axioms coordinate_widths
#print axioms pair_gap_lower
#print axioms winning_pairs_admitted
#print axioms fullGamma_error
end
end P5HistoricalRectangularGammaTransport
end ImbalancedChen
