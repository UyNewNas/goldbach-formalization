import ImbalancedChen.RealHalfProductMassSuppliers

/-!
# The strict complete-product endpoint in F049

The frozen manuscript uses `r * q < N`, whereas the existing, unconditional
ordered source-mass supplier uses `r * q ≤ N`.  The ordered pair/source
bijection already counts each product once, including prime squares.
Consequently the only extra source integer is `N` itself.

This file removes that one endpoint and reuses the existing manuscript-cutoff
mass limit.  It introduces no new prime-distribution premise and no change
to the strict badness wall, the ordering, the cutoff, or the normalization.
-/

namespace ImbalancedChen

noncomputable section

open Filter Topology

/-- The strict product cap removes precisely the possible source integer `N`.
The source membership theorem supplies the inclusive cap needed here. -/
theorem realHalfProductSource_filter_lt_eq_erase
    (b : ℝ) (N : ℕ) (T : ℝ) :
    (realHalfProductSource b N T).filter (fun m => m < N) =
      (realHalfProductSource b N T).erase N := by
  classical
  ext m
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hm, hlt⟩
    exact ⟨by omega, hm⟩
  · rintro ⟨hne, hm⟩
    have hmN : m ≤ N := (mem_realHalfProductSource.mp hm).1
    exact ⟨hm, by omega⟩

/-- The literal strict and inclusive ordered-source masses differ by at most
one.  This is a count of source integers, so no factor multiplicity enters. -/
theorem realHalfProductSource_strict_endpoint_error
    (b : ℝ) (N : ℕ) (T : ℝ) :
    |(((realHalfProductSource b N T).filter (fun m => m < N)).card : ℝ) -
        ((realHalfProductSource b N T).card : ℝ)| ≤ 1 := by
  classical
  have hpoint :
      (realHalfProductSource b N T).filter (fun m => ¬m < N) ⊆ {N} := by
    intro m hm
    obtain ⟨hsource, hnot⟩ := Finset.mem_filter.mp hm
    have hmN : m ≤ N := (mem_realHalfProductSource.mp hsource).1
    have hmEq : m = N := by omega
    simpa only [Finset.mem_singleton] using hmEq
  have hpointCard :
      ((realHalfProductSource b N T).filter (fun m => ¬m < N)).card ≤ 1 := by
    simpa only [Finset.card_singleton] using Finset.card_le_card hpoint
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := realHalfProductSource b N T) (fun m => m < N)
  have hsplitR :
      (((realHalfProductSource b N T).filter (fun m => m < N)).card : ℝ) +
          (((realHalfProductSource b N T).filter (fun m => ¬m < N)).card : ℝ) =
        ((realHalfProductSource b N T).card : ℝ) := by
    exact_mod_cast hsplit
  have hpointNonneg :
      0 ≤ (((realHalfProductSource b N T).filter (fun m => ¬m < N)).card : ℝ) :=
    Nat.cast_nonneg _
  have hpointLe :
      (((realHalfProductSource b N T).filter (fun m => ¬m < N)).card : ℝ) ≤ 1 := by
    exact_mod_cast hpointCard
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The actual ordered bad-semiprime mass with the manuscript's strict
complete-product cap.  The existing all-real-`b` supplier supplies the whole
analytic limit; the only new payment is the single integer at `m = N`.
Prime squares remain in the source throughout. -/
theorem tendsto_realHalfProductSource_strict_manuscriptCutoff_mass_of_suppliers
    {b κ : ℝ} (hb : 0 < b) (hb1 : b < 1) (hκ : 0 < κ) :
    Tendsto (fun N : ℕ =>
      (((realHalfProductSource b N
        (manuscriptHalfProductCutoff κ N)).filter (fun m => m < N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)))
      atTop (𝓝 (Real.log (1 / b))) := by
  classical
  have hmass :=
    tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers hb hb1 hκ
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hepsilon2 : 0 < epsilon / 2 := half_pos hepsilon
  have hnear := (Metric.tendsto_nhds.mp hmass) (epsilon / 2) hepsilon2
  have hunit : ∀ᶠ N : ℕ in atTop,
      1 ≤ (epsilon / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
    filter_upwards
      [eventually_manuscriptHalfProductCutoff_add_one_le_massScale
        hκ (epsilon / 2) hepsilon2] with N hcut
    have hcutNonneg := manuscriptHalfProductCutoff_nonneg κ N
    linarith
  filter_upwards [hnear, hunit, eventually_ge_atTop (2 : ℕ)] with
    N hnearN hunitN hN
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hscale : 0 < (N : ℝ) / Real.log (N : ℝ) :=
    div_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)
  have herr :
      |(((realHalfProductSource b N
          (manuscriptHalfProductCutoff κ N)).filter (fun m => m < N)).card : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ)) -
        ((realHalfProductSource b N
          (manuscriptHalfProductCutoff κ N)).card : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ))| ≤ epsilon / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hscale]
    apply (div_le_iff₀ hscale).mpr
    exact (realHalfProductSource_strict_endpoint_error b N
      (manuscriptHalfProductCutoff κ N)).trans hunitN
  rw [Real.dist_eq] at hnearN ⊢
  have htriangle := abs_add_le
    ((((realHalfProductSource b N
        (manuscriptHalfProductCutoff κ N)).filter (fun m => m < N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)) -
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff κ N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)))
    (((realHalfProductSource b N
        (manuscriptHalfProductCutoff κ N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)) - Real.log (1 / b))
  have heq :
      (((realHalfProductSource b N
          (manuscriptHalfProductCutoff κ N)).filter (fun m => m < N)).card : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ)) -
        ((realHalfProductSource b N
          (manuscriptHalfProductCutoff κ N)).card : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ)) +
        (((realHalfProductSource b N
          (manuscriptHalfProductCutoff κ N)).card : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ)) - Real.log (1 / b)) =
      (((realHalfProductSource b N
          (manuscriptHalfProductCutoff κ N)).filter (fun m => m < N)).card : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ)) - Real.log (1 / b) := by ring
  rw [heq] at htriangle
  linarith

end

end ImbalancedChen
