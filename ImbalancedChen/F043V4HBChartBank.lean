import ImbalancedChen.F043V4HBOriginalWindow

/-! F043.11.rev1: consume the complete original dyadic partition before
the exact order-three HB expansion. The original rho and complete
product carrier remain common. The geometric licensing of W is still
a caller obligation, not a consequence of this finite identity. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

theorem pp_concreteCharts_heathBrown_exact
    (k P N X : ℕ) (Q B : Finset ℕ) (rho : ℕ → ℝ)
    (W : (Fin k → Fin (P+1)) → ℝ)
    (hX : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      labelledProduct t ≤ X)
    (hB : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      labelledProduct t ∈ B) :
    let J := Fintype.piFinset (fun _ : Fin k => range (capChartHeight X))
    let V := fun (j : Fin k → ℕ) t =>
      W t * originalDyadicChartWeight capDyadicProfile 1 j t
    (primeProductSignedError k P N Q rho W : ℂ) =
      ∑ j ∈ J,
        ((∑ o : Fin k → Fin 3, finiteProductSignedError B Q N
          (fun q => (rho q:ℂ))
          (labelledHeathBrownOrderMass k P (hbOriginalScale 1 j) (V j) o)) -
         finiteProductSignedError B Q N (fun q => (rho q:ℂ))
           (labelledProperPowerResidual k P (V j))) := by
  dsimp only
  obtain ⟨_,hlo,hhi,_⟩ := capDyadicProfile_properties
  have hpart := primeProductSignedError_eq_sum_originalDyadicCharts
    k P N Q rho W capDyadicProfile 1 (capChartHeight X) hlo hhi
    (fun t ht hw => (capChartHeight_covers k P X t ht (hX t ht hw)).1)
    (fun t ht hw => (capChartHeight_covers k P X t ht (hX t ht hw)).2)
  calc
    _ = ∑ j ∈ Fintype.piFinset (fun _ : Fin k => range (capChartHeight X)),
        (primeProductSignedError k P N Q rho
          (fun t => W t * originalDyadicChartWeight capDyadicProfile 1 j t) : ℂ) := by
      exact_mod_cast hpart
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact pp_originalChart_heathBrown_exact k P N Q B rho 1 j W hB

#print axioms pp_concreteCharts_heathBrown_exact
end
end ImbalancedChen.Part3.F043V4
