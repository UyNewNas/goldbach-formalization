import ImbalancedChen.ActualThirdOriginalBoxMoments
import ImbalancedChen.P2OriginalCompactPrimitive2D

/-! The exact analytic and rounding rules of the new compact-third
primitive evaluator. The actual lower sieve factor is fixed, including its
zero extension below two. These are the rules used by certify_compact_2d.py,
not an alternative sieve model. Pointwise Q80 bounds must be supplied by
the original delayed-function table before any numerical cell is accepted. -/

namespace ImbalancedChen.P2OriginalCompactPrimitive2DSoundness

noncomputable section
open Set MeasureTheory
open OriginalU2CoupledRecurrenceSourceOnly

abbrev fbar := actualExtendedThirdLowerFactor

def primitive (s : ℝ) : ℝ := ∫ t in (2 : ℝ)..s, fbar t

/-- Concavity is used only on the interval above two. Pairing t with a+b-t
proves both ordinary trapezoid and midpoint bounds without differentiating
at the original delay knots. -/
theorem primitive_cell_bounds {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b-a)*(fbar a+fbar b)/2 ≤ (∫ t in a..b, fbar t) ∧
      (∫ t in a..b, fbar t) ≤ (b-a)*fbar ((a+b)/2) := by
  by_cases he : a = b
  · subst b
    simp
  have hab' : a < b := lt_of_le_of_ne hab he
  have hcont : Continuous fbar := continuous_actualExtendedThirdLowerFactor
  have hreflect : Continuous (fun t : ℝ => fbar (a+b-t)) :=
    hcont.comp (continuous_const.sub continuous_id)
  have hi : IntervalIntegrable fbar volume a b := hcont.intervalIntegrable a b
  have hr : IntervalIntegrable (fun t : ℝ => fbar (a+b-t)) volume a b :=
    hreflect.intervalIntegrable a b
  have hsym : (∫ t in a..b, fbar (a+b-t)) = ∫ t in a..b, fbar t := by
    rw [intervalIntegral.integral_comp_sub_left]
    rw [show a+b-b=a by ring, show a+b-a=b by ring]
  have hs : (∫ t in a..b, fbar t+fbar (a+b-t)) =
      2*(∫ t in a..b, fbar t) := by
    rw [intervalIntegral.integral_add hi hr, hsym]
    ring
  have hlow (t : ℝ) (ht : t ∈ Icc a b) :
      fbar a+fbar b ≤ fbar t+fbar (a+b-t) := by
    have htr : a+b-t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := actual_lower_query_endpoint_chord ha hab' ht
      (le_refl (fbar a)) (le_refl (fbar b))
    have h2 := actual_lower_query_endpoint_chord ha hab' htr
      (le_refl (fbar a)) (le_refl (fbar b))
    have hw : (t-a)/(b-a)+(a+b-t-a)/(b-a)=1 := by
      rw [← add_div]
      have hd : b-a ≠ 0 := (sub_pos.mpr hab').ne'
      field_simp [hd]
      ring
    have hx : fbar a+(t-a)/(b-a)*(fbar b-fbar a)+
        (fbar a+(a+b-t-a)/(b-a)*(fbar b-fbar a)) = fbar a+fbar b := by
      calc
        _ = 2*fbar a+((t-a)/(b-a)+(a+b-t-a)/(b-a))*(fbar b-fbar a) := by ring
        _ = _ := by rw [hw]; ring
    linarith only [h1,h2,hx]
  have hup (t : ℝ) (ht : t ∈ Icc a b) :
      fbar t+fbar (a+b-t) ≤ 2*fbar ((a+b)/2) := by
    have ht2 : t ∈ Ici (2:ℝ) := ha.trans ht.1
    have hr2 : a+b-t ∈ Ici (2:ℝ) := by
      change 2 ≤ a+b-t
      linarith [ht.2]
    have hc := actual_lower_concaveOn_Ici_two.2 ht2 hr2
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2+1/2=1 by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show (1:ℝ)/2*t+1/2*(a+b-t)=(a+b)/2 by ring] at hc
    linarith only [hc]
  have hc (v : ℝ) : IntervalIntegrable (fun _ : ℝ => v) volume a b :=
    continuousOn_const.intervalIntegrable
  have hL := intervalIntegral.integral_mono_on hab (hc (fbar a+fbar b))
    (hi.add hr) hlow
  have hU := intervalIntegral.integral_mono_on hab (hi.add hr)
    (hc (2*fbar ((a+b)/2))) hup
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hL hU
  rw [hs] at hL hU
  constructor <;> linarith only [hL,hU]

theorem primitive_add_cell (a b : ℝ) :
    primitive b = primitive a + ∫ t in a..b, fbar t := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (continuous_actualExtendedThirdLowerFactor.intervalIntegrable (μ := volume) 2 a)
    (continuous_actualExtendedThirdLowerFactor.intervalIntegrable (μ := volume) a b)).symm

theorem primitive_zero_below_two {s : ℝ} (hs : s ≤ 2) : primitive s = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_symm]
  have h : (∫ t in s..(2:ℝ), fbar t) = ∫ _ : ℝ in s..(2:ℝ), 0 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact actualExtendedThirdLowerFactor_of_le_two ht.2
  rw [h]
  simp

def q80 (z : ℤ) : ℝ := (z:ℝ)/(2:ℝ)^80

def lowerIncrement (a b : ℚ) (f0 f1 : ℤ) : ℤ :=
  ⌊(b-a)*((f0:ℚ)+(f1:ℚ))/2⌋

def upperIncrement (a b : ℚ) (mid : ℤ) : ℤ :=
  ⌈(b-a)*(mid:ℚ)⌉

private theorem q80_add (a b : ℤ) : q80 (a+b) = q80 a+q80 b := by
  unfold q80
  push_cast
  ring

private theorem lowerIncrement_sound (a b : ℚ) (f0 f1 : ℤ) :
    q80 (lowerIncrement a b f0 f1) ≤
      ((b:ℝ)-(a:ℝ))*(q80 f0+q80 f1)/2 := by
  have h : ((lowerIncrement a b f0 f1 : ℤ):ℝ) ≤
      (((b-a)*((f0:ℚ)+(f1:ℚ))/2 : ℚ):ℝ) := by
    unfold lowerIncrement
    exact_mod_cast (Int.floor_le ((b-a)*((f0:ℚ)+(f1:ℚ))/2))
  unfold q80
  calc
    _ ≤ (((b-a)*((f0:ℚ)+(f1:ℚ))/2 : ℚ):ℝ)/(2:ℝ)^80 :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by push_cast; ring

private theorem upperIncrement_sound (a b : ℚ) (mid : ℤ) :
    ((b:ℝ)-(a:ℝ))*q80 mid ≤ q80 (upperIncrement a b mid) := by
  have h : (((b-a)*(mid:ℚ):ℚ):ℝ) ≤ ((upperIncrement a b mid : ℤ):ℝ) := by
    exact_mod_cast (Int.le_ceil ((b-a)*(mid:ℚ)))
  unfold q80
  calc
    _ = (((b-a)*(mid:ℚ):ℚ):ℝ)/(2:ℝ)^80 := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

/-- The exact floor/ceiling increments of Primitive.p and its node
accumulation. For a full grid cell use b-a=1/16384. For the partial query
cell, a is the left grid point and b is the query itself. -/
theorem primitive_rounded_step (a b : ℚ) (ha : 2 ≤ a) (hab : a ≤ b)
    (pLo pHi f0 f1 midHi : ℤ)
    (hp : q80 pLo ≤ primitive (a:ℝ) ∧ primitive (a:ℝ) ≤ q80 pHi)
    (h0 : q80 f0 ≤ fbar (a:ℝ))
    (h1 : q80 f1 ≤ fbar (b:ℝ))
    (hm : fbar (((a:ℝ)+(b:ℝ))/2) ≤ q80 midHi) :
    q80 (pLo+lowerIncrement a b f0 f1) ≤ primitive (b:ℝ) ∧
      primitive (b:ℝ) ≤ q80 (pHi+upperIncrement a b midHi) := by
  have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have habR : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have hwidth : 0 ≤ (b:ℝ)-(a:ℝ) := sub_nonneg.mpr habR
  have h := primitive_cell_bounds haR habR
  have hL : q80 (lowerIncrement a b f0 f1) ≤ ∫ t in (a:ℝ)..(b:ℝ), fbar t :=
    (lowerIncrement_sound a b f0 f1).trans
      ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h0 h1) hwidth) (by norm_num : (0:ℝ) ≤ 2)).trans h.1)
  have hU : (∫ t in (a:ℝ)..(b:ℝ), fbar t) ≤ q80 (upperIncrement a b midHi) :=
    h.2.trans ((mul_le_mul_of_nonneg_left hm hwidth).trans (upperIncrement_sound a b midHi))
  rw [primitive_add_cell (a:ℝ) (b:ℝ), q80_add, q80_add]
  exact ⟨add_le_add hp.1 hL, add_le_add hp.2 hU⟩

def grid (i : ℕ) : ℚ := 2+(i:ℚ)/16384

/-- The recurrence records exactly the cumulative Q80 pair, not the
untrusted floating point output of a quadrature program. -/
def primitivePrefix (endpointLo midHi : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | i+1 =>
    let p := primitivePrefix endpointLo midHi i
    (p.1+lowerIncrement (grid i) (grid (i+1)) (endpointLo i) (endpointLo (i+1)),
      p.2+upperIncrement (grid i) (grid (i+1)) (midHi i))

theorem prefix_sound (endpointLo midHi : ℕ → ℤ) (n : ℕ)
    (hlo : ∀ i ≤ n, q80 (endpointLo i) ≤ fbar (grid i:ℝ))
    (hmid : ∀ i < n, fbar (((grid i:ℝ)+(grid (i+1):ℝ))/2) ≤ q80 (midHi i)) :
    q80 (primitivePrefix endpointLo midHi n).1 ≤ primitive (grid n:ℝ) ∧
      primitive (grid n:ℝ) ≤ q80 (primitivePrefix endpointLo midHi n).2 := by
  induction n with
  | zero =>
    norm_num [primitivePrefix, grid, q80, primitive]
  | succ n ih =>
    have hp := ih (fun i hi => hlo i (hi.trans (Nat.le_succ n)))
      (fun i hi => hmid i (hi.trans (Nat.lt_succ_self n)))
    have ha : 2 ≤ grid n := by
      unfold grid
      have hn : 0 ≤ (n:ℚ)/16384 := by positivity
      linarith
    have hb : grid n ≤ grid (n+1) := by
      unfold grid
      push_cast
      linarith
    exact primitive_rounded_step (grid n) (grid (n+1)) ha hb
      (primitivePrefix endpointLo midHi n).1 (primitivePrefix endpointLo midHi n).2
      (endpointLo n) (endpointLo (n+1)) (midHi n) hp
      (hlo n (Nat.le_succ n)) (hlo (n+1) le_rfl) (hmid n (Nat.lt_succ_self n))

/-- The exact actual tail rule behind Primitive.p for s >= 12. The upper
endpoint is the actual normalized upper sieve factor at twelve, not a
limit estimate for the lower function. -/
theorem primitive_tail_bounds {s : ℝ} (hs : 12 ≤ s) :
    primitive 12+(s-12)*fbar 12 ≤ primitive s ∧
      primitive s ≤ primitive 12+(s-12)*upper 12 := by
  have hi : IntervalIntegrable fbar volume 12 s :=
    continuous_actualExtendedThirdLowerFactor.intervalIntegrable 12 s
  have hc (v : ℝ) : IntervalIntegrable (fun _ : ℝ => v) volume 12 s :=
    continuousOn_const.intervalIntegrable
  have hl := intervalIntegral.integral_mono_on hs (hc (fbar 12)) hi
    (fun t ht => monotone_actualExtendedThirdLowerFactor ht.1)
  have hu := intervalIntegral.integral_mono_on hs hi (hc (upper 12))
    (fun t ht => by
      have ht2 : 2 ≤ t := by linarith [ht.1]
      change actualExtendedThirdLowerFactor t ≤ upper 12
      rw [← lower_eq_actual ht2]
      exact (lower_le_upper ht2).trans
        (upper_antitone (show (12:ℝ) ∈ Ici 2 by norm_num) ht2 ht.1))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hl hu
  rw [primitive_add_cell 12 s]
  exact ⟨add_le_add le_rfl hl,add_le_add le_rfl hu⟩

end
end ImbalancedChen.P2OriginalCompactPrimitive2DSoundness

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DSoundness.primitive_cell_bounds
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DSoundness.primitive_rounded_step
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DSoundness.prefix_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DSoundness.primitive_tail_bounds
