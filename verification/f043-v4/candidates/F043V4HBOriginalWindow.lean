import ImbalancedChen.F043V4CapSmoothCut
import ImbalancedChen.Part3LabelledHeathBrown
import ImbalancedChen.Part3ProperPowerOriginalChart

/-! F043.11.rev1: use the actual original dyadic window as the HB
support witness. No widened upper endpoint, and no coupled sharp
condition on the independent HB occurrence slots. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators ContDiff ArithmeticFunction

def hbOriginalScale {k : ℕ} (L : ℤ) (j : Fin k → ℕ) (i : Fin k) : ℝ :=
  (2:ℝ)^(L+(j i:ℤ))

theorem capDyadicProfile_antitone : Antitone capDyadicProfile := by
  intro x y hxy
  exact Real.smoothTransition.monotone (by linarith : 2-y ≤ 2-x)

theorem hbOriginalWindow_strictSupport (L : ℤ) (j : ℕ) (x : ℝ)
    (hx : originalDyadicWindow capDyadicProfile (L+(j:ℤ)) x ≠ 0) :
    (2:ℝ)^(L+(j:ℤ))/2 < x ∧ x < 2*(2:ℝ)^(L+(j:ℤ)) := by
  obtain ⟨_,hlo,hhi,_⟩ := capDyadicProfile_properties
  have hR : 0 < (2:ℝ)^(L+(j:ℤ)) := zpow_pos (by norm_num) _
  obtain ⟨h1,h2⟩ := originalDyadicWindow_support capDyadicProfile
    (L+(j:ℤ)) x hlo hhi hx
  exact ⟨by linarith [(lt_div_iff₀ hR).mp h1],
    (div_lt_iff₀ hR).mp h2⟩

/-- The effective chart is restricted on every original integer tuple,
including tuples introduced by replacing primes with von Mangoldt/log.
No primality premise can be used for this particular support gate. -/
theorem hbOriginalChart_strictSupport {k P : ℕ} (L : ℤ)
    (j : Fin k → ℕ) (W : (Fin k → Fin (P+1)) → ℝ)
    (t : Fin k → Fin (P+1))
    (ht : W t * originalDyadicChartWeight capDyadicProfile L j t ≠ 0) :
    ∀ i : Fin k, hbOriginalScale L j i/2 < ((t i).val:ℝ) ∧
      ((t i).val:ℝ) < 2*hbOriginalScale L j i := by
  intro i
  have hw := ProperPowerOriginalChart.originalChart_window_ne_zero
    capDyadicProfile L j t (mul_ne_zero_iff.mp ht).2 i
  exact hbOriginalWindow_strictSupport L (j i) ((t i).val:ℝ) hw

/-- The actual smooth chart supplies the historical HB theorem with
its own exact physical scale. The identical signed rho and complete
product carrier are retained in the main term and the one residual. -/
theorem pp_originalChart_heathBrown_exact
    (k P N : ℕ) (Q B : Finset ℕ) (rho : ℕ → ℝ)
    (L : ℤ) (j : Fin k → ℕ) (W : (Fin k → Fin (P+1)) → ℝ)
    (hB : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 → labelledProduct t ∈ B) :
    let V := fun t => W t * originalDyadicChartWeight capDyadicProfile L j t
    (primeProductSignedError k P N Q rho V : ℂ) =
      (∑ o : Fin k → Fin 3, finiteProductSignedError B Q N
        (fun q => (rho q:ℂ)) (labelledHeathBrownOrderMass k P (hbOriginalScale L j) V o)) -
      finiteProductSignedError B Q N (fun q => (rho q:ℂ))
        (labelledProperPowerResidual k P V) := by
  dsimp only
  apply primeProductSignedError_eq_heathBrownOrders_sub_properPower
  · intro t ht hw
    exact hB t ht (mul_ne_zero_iff.mp hw).1
  · intro i
    exact (zpow_pos (by norm_num : (0:ℝ)<2) _).le
  · intro t ht i
    exact (hbOriginalChart_strictSupport L j W t ht i).2.le

#print axioms capDyadicProfile_antitone
#print axioms hbOriginalWindow_strictSupport
#print axioms hbOriginalChart_strictSupport
#print axioms pp_originalChart_heathBrown_exact
end
end ImbalancedChen.Part3.F043V4
