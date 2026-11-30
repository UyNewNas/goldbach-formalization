import ImbalancedChen.P3BCausalTailSummation
import ImbalancedChen.ActualFirstExitDensityProjection

/-! Pay the causal tail repair and small-prime attachment by two
separate halves of an arbitrary prescribed density reserve. The old
raw density is retained literally, without asserting its sharp K bound. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Filter
open scoped Classical BigOperators Topology

/-- For every positive density budget, choose a tail threshold and a
beta parameter before N. The same corrected coefficient as the
pointwise majorant and BV support theorem consumes this reserve. -/
theorem exists_corrected_rho_density_le_old_raw_reserve
    (eta epsilonMax : ℝ) (heta : 0 < eta) (hepsMax : 0 < epsilonMax) :
    ∃ h epsilon : ℝ, 0 < h ∧ h ≤ thirdPrefixTailMargin/4 ∧
      0 < epsilon ∧ epsilon < epsilonMax ∧ epsilon < 1/384 ∧
      epsilon ^ 2 ≤ thirdPrefixRho ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
        ∀ (e : ℝ) (mesh : ℕ) (cap : ℕ→ℕ),
          e ≤ 1/1000 → (N:ℝ)^thirdPrefixRho ≤ (cap N:ℝ) →
          physicalDensitySum
            (actualSmallRoughModuli (policy e h mesh N false) N (cap N)
              ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho))
            (rho e h epsilon mesh N cap) ≤
          firstExitRetainedPolynomial (actualExtendedThirdCompactUpperPolicy e h mesh N)
            primeWeight [] true 1
            (roughPrimeUniverse N (cap N) 0 ((N:ℝ)^thirdPrefixRho)) +
            eta*singularSeries N/Real.log (N:ℝ) := by
  obtain ⟨C,hC,N1,hN1,hraw⟩ := exists_root_raw_density_tail_bound
  let h := min (thirdPrefixTailMargin/4) ((eta/(2*C))^4)
  have hmargin : 0 < thirdPrefixTailMargin/4 := by norm_num [thirdPrefixTailMargin]
  have hq : 0 < eta/(2*C) := by positivity
  have hh : 0 < h := lt_min hmargin (by positivity)
  have hsmall : h ≤ thirdPrefixTailMargin/4 := min_le_left _ _
  have hcost : C*h^(1/4:ℝ) ≤ eta/2 := by
    have hroot : ((eta/(2*C))^4)^(1/4:ℝ)=eta/(2*C) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hq.le]
      norm_num
    calc
      _ ≤ C*((eta/(2*C))^4)^(1/4:ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hh.le (min_le_right _ _) (by norm_num)) hC.le
      _ = eta/2 := by rw [hroot]; field_simp [hC.ne']
  have hr : 0 < thirdPrefixRho := by norm_num [thirdPrefixRho]
  obtain ⟨epsilon,heps,_heps8,hepsMin,hepsr,N2,hN2,hattach⟩ :=
    exists_actualSmallRoughRho_density_le_full_reserve 1 thirdPrefixRho (eta/2)
      (min epsilonMax (1/384)) zero_lt_one hr (half_pos heta)
      (lt_min hepsMax (by norm_num))
  refine ⟨h,epsilon,hh,hsmall,heps,hepsMin.trans_le (min_le_left _ _),
    hepsMin.trans_le (min_le_right _ _),hepsr,max N1 N2,
    hN1.trans (le_max_left _ _),?_⟩
  intro N hN hEven e mesh cap he hcap
  have hN1' : N1 ≤ N := (le_max_left _ _).trans hN
  have hN2' : N2 ≤ N := (le_max_right _ _).trans hN
  have hnR : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog := Real.log_pos hnR
  have hseries := singularSeries_pos N
  have hnorm : 0 < Real.log (N:ℝ)/singularSeries N := div_pos hlog hseries
  let Rnew := firstExitRetainedPolynomial (policy e h mesh N)
    primeWeight [] true 1 (roughPrimeUniverse N (cap N) 0 ((N:ℝ)^thirdPrefixRho))
  let Rold := firstExitRetainedPolynomial (actualExtendedThirdCompactUpperPolicy e h mesh N)
    primeWeight [] true 1 (roughPrimeUniverse N (cap N) 0 ((N:ℝ)^thirdPrefixRho))
  have hraw' : (Real.log (N:ℝ)/singularSeries N)*(Rnew-Rold) ≤ eta/2 :=
    (hraw N hN1' hEven e h mesh (cap N) he hh hsmall).trans hcost
  have hraw'' : Rnew ≤ Rold+(eta/2)*singularSeries N/Real.log (N:ℝ) := by
    have hb : Rnew-Rold ≤ (eta/2)*singularSeries N/Real.log (N:ℝ) := by
      apply (mul_le_mul_iff_left₀ hnorm).mp
      calc
        _ ≤ eta/2 := by simpa only [mul_comm] using hraw'
        _ = _ := by field_simp [hlog.ne',hseries.ne'] <;> ring
    linarith
  have hphys := hattach N hN2' hEven (cap N) (by simpa using hcap)
    (policy e h mesh N false)
  dsimp only at hphys
  simp only [one_mul] at hphys
  have hpoly := UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained
    (policy e h mesh N) (policy_even e h mesh N) N (cap N) 0 ((N:ℝ)^thirdPrefixRho)
  change Rnew = _ at hpoly
  rw [←hpoly] at hphys
  change physicalDensitySum
    (actualSmallRoughModuli (policy e h mesh N false) N (cap N)
      ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho))
    (rho e h epsilon mesh N cap) ≤ Rold+eta*singularSeries N/Real.log (N:ℝ)
  change physicalDensitySum
    (actualSmallRoughModuli (policy e h mesh N false) N (cap N)
      ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho))
    (rho e h epsilon mesh N cap) ≤ Rnew+(eta/2)*singularSeries N/Real.log (N:ℝ) at hphys
  calc
    _ ≤ Rnew+(eta/2)*singularSeries N/Real.log (N:ℝ) := hphys
    _ ≤ (Rold+(eta/2)*singularSeries N/Real.log (N:ℝ))+(eta/2)*singularSeries N/Real.log (N:ℝ) := add_le_add hraw'' le_rfl
    _ = _ := by ring

end
end ImbalancedChen.P3BCausalTailBV
