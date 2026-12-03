import ImbalancedChen.Part3ActualContinuousPoincarePairing
import ImbalancedChen.Part3OriginalPoincarePacket
import ImbalancedChen.Part3ActualMarkedContinuousCoordinates

/-! The existing actual signed Poincare packet, with the same scales,
admits one radial probe for all entries in its physical spectral row. -/
namespace ImbalancedChen.Part3.OriginalContinuousClassRemoval20261110

noncomputable section
open scoped BigOperators

def markedRow (S : Finset ℕ) (w : ℕ → ℂ) (index : ℕ → ℤ) (R : ℤ → ℂ) : ℂ :=
  ∑ n ∈ S,w n*R (index n)

end
end ImbalancedChen.Part3.OriginalContinuousClassRemoval20261110

namespace ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110

noncomputable section
open Set MeasureTheory Complex UpperHalfPlane
open scoped UpperHalfPlane BigOperators MatrixGroups
open ActualContinuousSpatialProfiles20261110 ActualContinuousPoincarePairing20261110
open ActualOrdinaryContinuousModes20261110 ActualContinuousClassFourier20261110
open ActualCriticalCuspEvaluation20261110 ActualCuspDenominatorClasses20261110
open OriginalContinuousClassRemoval20261110 Gamma0QuotientCellPushforward20261025a

/-- The true y⁻²dy and the sqrt(y) in the K Fourier expansion both
enter the factor |m|⁻¹/². No division by a Fourier transform occurs. -/
theorem common_orderProbe (m : ℤ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (ν : ℂ) :
    orderProbe m (scaledSeed m ψ) ν = orderProbe 1 ψ ν := by
  let c := |(m : ℝ)|
  have hC : 0 < c := abs_pos.mpr (by exact_mod_cast hm)
  let F := fun u : ℝ => ((u⁻¹)^2 : ℝ) • (star (ψ u)*orderRadial 1 ν u)
  have sub := integral_comp_mul_left_Ioi' F 0 hC
  rw [mul_zero] at sub
  have jac (y : ℝ) (hy : 0 < y) :
      (y⁻¹)^2*(Real.sqrt c)⁻¹*(2*Real.sqrt y) =
        c*((c*y)⁻¹)^2*(2*Real.sqrt (c*y)) := by
    rw [Real.sqrt_mul hC.le]
    field_simp [hC.ne',hy.ne',(Real.sqrt_pos.mpr hC).ne']
    ring_nf
    simp [Real.sq_sqrt hC.le]
  change (∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (scaledSeed m ψ y)*orderRadial m ν y)) =
    ∫ u in Ioi (0 : ℝ), F u
  rw [← sub,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have harg : 2*Real.pi*|(m : ℝ)| * y = 2*Real.pi*(c*y) := by dsimp [c]; ring
  have hJ := congrArg (fun r : ℝ => (r : ℂ)) (jac y hy)
  push_cast at hJ
  let K := ComplexOrderKBridgeSourceOnly.complexOrderK ν (2*Real.pi*(c*y))
  calc
    _ = ((((y : ℂ)⁻¹)^2 * (Real.sqrt c : ℂ)⁻¹) * (2*(Real.sqrt y : ℂ))) * (star (ψ (c*y))*K) := by
      simp only [scaledSeed,orderRadial,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv,harg,
        star_mul,Complex.star_def,map_inv₀,Complex.conj_ofReal,K,c]
      ring
    _ = (((c : ℂ)*(((c : ℂ)*(y : ℂ))⁻¹)^2)*(2*(Real.sqrt (c*y) : ℂ))) * (star (ψ (c*y))*K) := by rw [hJ]
    _ = c • F (c*y) := by
      simp only [F,orderRadial,Int.cast_one,abs_one,mul_one,Complex.real_smul,Complex.ofReal_pow,
        Complex.ofReal_inv,Complex.ofReal_mul,K]
      ring

theorem common_radialProbe (m : ℤ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (t : ℝ) :
    radialProbe m (scaledSeed m ψ) t = radialProbe 1 ψ t :=
  common_orderProbe m hm ψ (criticalPoint t-1/2)

/-- The physical spectrum depends only on the actual quotient representative
up to almost-everywhere equality. -/
theorem spectrum_congr_ae (N : ℕ) [NeZero N] {F G : Gamma0OrbitSpace N → ℂ}
    (h : F =ᵐ[carrierPushforward N] G) (a : Parameters N) (t : ℝ) :
    spectrum N F a t = spectrum N G a t := by
  apply integral_congr_ae
  filter_upwards [h] with u hu
  rw [hu]

theorem packet_spectrum (N : ℕ) [NeZero N] (one : Bool) (S : Finset ℕ) (w : ℕ → ℂ) (ind : ℕ → ℤ)
    (hn : ∀ b ∈ S, ind b ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) (a : Parameters N) (t : ℝ) :
    Integrable (fun u => star (packet N one S w ind ψ u)*quotientProfile a t u) (carrierPushforward N) ∧
    spectrum N (packet N one S w ind ψ) a t =
      radialProbe 1 ψ t*markedRow S w ind (fun n => nativeR a one n t) := by
  let P := fun b => originalPoincare N one (ind b) (scaledSeed (ind b) ψ)
  let E := quotientProfile a t
  have H (b : ℕ) (hb : b ∈ S) :
      Integrable (fun u => star (P b u)*E u) (carrierPushforward N) ∧
      (∫ u,star (P b u)*E u ∂carrierPushforward N) = radialProbe 1 ψ t*nativeR a one (ind b) t := by
    obtain ⟨h₁,h₂,h₃⟩ := scaled_test (ind b) (hn b hb) ψ hψ hc hpos
    simpa only [P,E,common_radialProbe (ind b) (hn b hb)] using
      original_spatial_pairing a one (ind b) (hn b hb) _ h₁ h₂ h₃ t
  have hsum (u : Gamma0OrbitSpace N) : star (packet N one S w ind ψ u)*E u =
      ∑ b ∈ S,w b*(star (P b u)*E u) := by
    simp only [packet,star_sum,star_mul,star_star,Finset.sum_mul,P]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hI (b : ℕ) (hb : b ∈ S) : Integrable (fun u => w b*(star (P b u)*E u)) (carrierPushforward N) :=
    (H b hb).1.const_mul _
  change Integrable (fun u => star (packet N one S w ind ψ u)*E u) _ ∧
    (∫ u, star (packet N one S w ind ψ u)*E u ∂_) = _
  simp_rw [hsum]
  refine ⟨integrable_finsetSum S hI,?_⟩
  rw [integral_finsetSum S hI,markedRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [integral_const_mul,(H b hb).2]
  ring

end
end ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110
