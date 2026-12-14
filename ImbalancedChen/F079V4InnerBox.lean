import Mathlib.Tactic
import ImbalancedChen.F079V4ThinBandPrice

/-! F079.box: strict inner box cutoff geometry and count sandwich.
The actual finite affine partition, ordinary sieve licenses and thin-band
cost are not supplied by these local inequalities. -/
namespace ImbalancedChen.F079V4InnerBox

open F076V4UniformMesh

theorem strict_box_midpoint {cHi bLo : ℝ} (h : cHi < bLo) :
    cHi < (cHi+bLo)/2 ∧ (cHi+bLo)/2 < bLo := by
  constructor <;> linarith

theorem uniform_gap_box {c0 b0 cHi bLo gap : ℝ}
    (hg : 0 < gap) (hgap : c0+gap ≤ b0)
    (hc : cHi ≤ c0+gap/4) (hb : b0-gap/4 ≤ bLo) :
    cHi < bLo := by linarith

theorem constant_permission {X : Type} (c b : X → ℝ)
    (cHi bLo : ℝ) (hc : ∀ x, c x ≤ cHi)
    (hb : ∀ x, bLo ≤ b x) (h : cHi < bLo) :
    ∃ chi : ℝ, ∀ x, c x < chi ∧ chi ≤ b x := by
  obtain ⟨h1,h2⟩ := strict_box_midpoint h
  exact ⟨(cHi+bLo)/2, fun x => ⟨(hc x).trans_lt h1, h2.le.trans (hb x)⟩⟩

theorem ratio_order {L c t : ℝ} (hc : 0 < c) :
    L/c ≤ t ↔ L ≤ t*c := div_le_iff₀ hc

theorem ratio_variation {L L' c c' ell U e : ℝ}
    (hell : 0 < ell) (hc : ell ≤ c) (hc' : ell ≤ c')
    (hL : |L'| ≤ U) (he : 0 ≤ e)
    (h1 : |L-L'| ≤ e) (h2 : |c-c'| ≤ e) :
    |L/c-L'/c'| ≤ e/ell + U*e/ell^2 := by
  have cp : 0 < c := hell.trans_le hc
  have cp' : 0 < c' := hell.trans_le hc'
  have hU : 0 ≤ U := (abs_nonneg L').trans hL
  have hsplit : L/c-L'/c' = (L-L')/c + L'*(c'-c)/(c*c') := by
    field_simp [cp.ne',cp'.ne']
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos cp, abs_div, abs_mul, abs_of_pos (mul_pos cp cp')]
  have h2' : |c'-c| ≤ e := by rwa [abs_sub_comm]
  have hfirst : |L-L'|/c ≤ e/ell :=
    (div_le_div_of_nonneg_right h1 cp.le).trans (div_le_div_of_nonneg_left he hell hc)
  have hprod : ell^2 ≤ c*c' := by
    rw [pow_two]
    exact mul_le_mul hc hc' hell.le cp.le
  have hsecond : |L'| * |c'-c| / (c*c') ≤ U*e/ell^2 :=
    (div_le_div_of_nonneg_right (mul_le_mul hL h2' (abs_nonneg _) hU) (mul_pos cp cp').le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hU he) (by positivity) hprod)
  linarith

/-- An ordinary count is antitone in physical cutoff; sandwich uses the
same labelled family at both endpoint cutoffs. -/
theorem cutoff_sandwich (Phi : ℝ → ℝ) (hanti : Antitone Phi)
    {lo c hi : ℝ} (hl : lo ≤ c) (hh : c ≤ hi) :
    Phi hi ≤ Phi c ∧ Phi c ≤ Phi lo :=
  ⟨hanti hh, hanti hl⟩

theorem thin_band_transfer {old trimmed band lower upper cost : ℝ}
    (h : trimmed = old + band) (hn : 0 ≤ band) (hb : band ≤ cost)
    (hl : lower ≤ trimmed) (hu : trimmed ≤ upper) :
    lower-cost ≤ old ∧ old ≤ upper := by
  constructor <;> linarith


/-- Actual labelled-count transfer once the band is decomposed into
prime children and each child has the Chen reciprocal price C/(q-2).
The analytic thin-band cost is now supplied by F079V4ThinBandPrice;
only the arithmetic decomposition and per-prime child bound remain. -/
theorem marked_thin_band_transfer
    {u delta C eps : ℝ} (hu : 0<u) (hdelta : 0<delta)
    (hC : 0≤C) (heps : 0<eps)
    (old trimmed lower upper : ℕ → ℝ)
    (child : ℕ → ℕ → ℝ)
    (hdecomp : ∀ N,
      trimmed N = old N +
        ∑ q ∈ primeInterval N u (u+delta),child N q)
    (hchild0 : ∀ N q, q∈primeInterval N u (u+delta) → 0≤child N q)
    (hchild : ∀ N q, q∈primeInterval N u (u+delta) →
      child N q≤C/((q:ℝ)-2))
    (hlower : ∀ N, lower N≤trimmed N)
    (hupper : ∀ N, trimmed N≤upper N) :
    ∀ᶠ N : ℕ in atTop,
      lower N-(C*(delta/u)+eps)≤old N ∧ old N≤upper N := by
  have hcost := F079V4ThinBandPrice.marked_child_band_eventual_cost
    hu hdelta hC heps child hchild
  filter_upwards [hcost] with N hN
  have hband0 : 0≤
      ∑ q ∈ primeInterval N u (u+delta),child N q := by
    apply Finset.sum_nonneg
    intro q hq
    exact hchild0 N q hq
  have hband := hdecomp N
  constructor <;> nlinarith

#print axioms constant_permission
#print axioms ratio_variation
#print axioms cutoff_sandwich
#print axioms thin_band_transfer
#print axioms marked_thin_band_transfer
end ImbalancedChen.F079V4InnerBox
