import ImbalancedChen.HistoricalThirdCoarsePolicy

/-! Audit of the literal historical fallback against the selected-subset
gate of the frozen three-factor proof. This is a necessary condition
on the existing parameters, not a replacement sieve policy. -/
namespace ImbalancedChen.P3BF043FallbackCoverAudit
noncomputable section
open scoped Classical
open HistoricalThirdCoarse

/-- On a missed historical third-cell lookup the physical level is the
actual fallback. Any auxiliary cover satisfying the second upper
selected-subset gate of the frozen proof forces a lower bound on e.
Here q0=log_x N>=1 and alpha0>=q0. No change of group assignment
can remove this necessary restriction. -/
theorem missed_lookup_cover_requires_buffer
    (e chi : ℝ) (m : ℕ) (t : Fin 3 → ℝ)
    (hmiss : ∀ j ∈ cells e chi m, t ∉ logPrimeMeshCell 0 (19/96) m j)
    {ell q0 alpha0 ζ b : ℝ} (hell0 : 0 ≤ ell)
    (hcover : exponent e chi m t ≤ ell)
    (hq0 : 1 ≤ q0) (halpha : q0 ≤ alpha0)
    (hlo : 2*(q0*ell+2*ζ)-1 ≤ b)
    (hhi : b ≤ (2-2*(q0*ell+2*ζ)-alpha0*(7/32))/3) :
    11/64000 + ζ ≤ e := by
  have hphys := exponent_outside e chi m t hmiss
  rw [hphys] at hcover
  norm_num [initial, VariableEnvelope.extendedDistributionCap] at hcover
  have hmul : ell ≤ q0*ell := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq0) hell0]
  have ha : 1 ≤ alpha0 := hq0.trans halpha
  linarith only [hcover,hmul,ha,hlo,hhi]

/-- For the small buffers of the accepted literal Full87 witness, the
fallback cannot have an auxiliary cover with the original selected
subset inequalities. This includes either ordering of the three
capacities. -/
theorem missed_lookup_no_selected_cover
    (e chi : ℝ) (m : ℕ) (t : Fin 3 → ℝ)
    (hmiss : ∀ j ∈ cells e chi m, t ∉ logPrimeMeshCell 0 (19/96) m j)
    (he : e ≤ 1/10000) {ell q0 alpha0 ζ b : ℝ}
    (hcover : exponent e chi m t ≤ ell)
    (hq0 : 1 ≤ q0) (halpha : q0 ≤ alpha0) (hζ : 0 ≤ ζ) :
    ¬ (2*(q0*ell+2*ζ)-1 ≤ b ∧
      b ≤ (2-2*(q0*ell+2*ζ)-alpha0*(7/32))/3) := by
  rintro ⟨hlo,hhi⟩
  have hell : 0 ≤ ell := by
    rw [exponent_outside e chi m t hmiss] at hcover
    norm_num [initial, VariableEnvelope.extendedDistributionCap] at hcover
    linarith only [hcover,he]
  have h := missed_lookup_cover_requires_buffer e chi m t hmiss
    hell hcover hq0 halpha hlo hhi
  linarith only [h,he,hζ]

end
end ImbalancedChen.P3BF043FallbackCoverAudit
