import ImbalancedChen.Part3Gamma0QuotientCellPushforward

namespace ImbalancedChen.Part3.Gamma0QuotientContinuousFaithfulness20261202

noncomputable section
open Set MeasureTheory Filter UpperHalfPlane
open scoped UpperHalfPlane Pointwise MatrixGroups
open Gamma0FiniteMeasureCarrier20261024z Gamma0QuotientCellPushforward20261025a
open UpperHalfPlaneHyperbolicMeasure20261024z

/-- Quotient almost-everywhere equality transfers along the actual countable
Gamma0 translates of the original carrier. Each translate gives the same
quotient measure, and every upper-half-plane point is in one translate. -/
theorem quotient_ae_pullback_full (N : ℕ) [NeZero N]
    {F G : Gamma0OrbitSpace N → ℂ} (h : F =ᵐ[carrierPushforward N] G) :
    (F ∘ orbitProjection N) =ᵐ[(volume : Measure ℍ)]
      (G ∘ orbitProjection N) := by
  let cell (γ : CongruenceSubgroup.Gamma0 N) : Set ℍ := γ • gamma0Carrier N
  have hcell (γ : CongruenceSubgroup.Gamma0 N) :
      (F ∘ orbitProjection N) =ᵐ[(volume : Measure ℍ).restrict (cell γ)]
        (G ∘ orbitProjection N) := by
    have hmap : F =ᵐ[cellPushforward N (cell γ)] G := by
      rw [show cell γ = γ • gamma0Carrier N from rfl, cellPushforward_gamma0_translate]
      exact h
    exact ae_of_ae_map (orbitProjection_measurable N).aemeasurable hmap
  have hcover : (⋃ γ, cell γ) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨γ, hγ⟩ := exists_gamma0_smul_mem_carrier N z
    refine mem_iUnion.mpr ⟨γ⁻¹, ?_⟩
    change z ∈ γ⁻¹ • gamma0Carrier N
    rw [mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact hγ
  let : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by
    change Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  let : Countable SL(2, ℤ) :=
    (show Function.Injective (fun g : SL(2, ℤ) =>
      (g : Matrix (Fin 2) (Fin 2) ℤ)) from Subtype.coe_injective).countable
  let : Countable (CongruenceSubgroup.Gamma0 N) := inferInstance
  have hall := (ae_eq_restrict_iUnion_iff cell
    (F ∘ orbitProjection N) (G ∘ orbitProjection N)).mpr hcell
  simpa only [hcover, Measure.restrict_univ] using hall

/-- The actual quotient measure determines a continuous pullback at every
point by full support of the canonical hyperbolic measure. -/
theorem quotient_ae_continuous_pullback_eq (N : ℕ) [NeZero N]
    {F G : Gamma0OrbitSpace N → ℂ} (h : F =ᵐ[carrierPushforward N] G)
    (hF : Continuous (F ∘ orbitProjection N)) (hG : Continuous (G ∘ orbitProjection N)) :
    F ∘ orbitProjection N = G ∘ orbitProjection N := by
  let : coordinateMeasure.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure ℂ) UpperHalfPlane.isOpenEmbedding_coe
  let : (volume : Measure ℍ).IsOpenPosMeasure :=
    coordinateMeasure_absolutelyContinuous_hyperbolic.isOpenPosMeasure
  exact Measure.eq_of_ae_eq (quotient_ae_pullback_full N h) hF hG

/-- Continuous representatives agree at each orbit in the actual quotient. -/
theorem quotient_ae_eq_of_continuous_pullbacks (N : ℕ) [NeZero N]
    {F G : Gamma0OrbitSpace N → ℂ} (h : F =ᵐ[carrierPushforward N] G)
    (hF : Continuous (F ∘ orbitProjection N)) (hG : Continuous (G ∘ orbitProjection N)) :
    F = G := by
  have heq := quotient_ae_continuous_pullback_eq N h hF hG
  funext q
  exact Quotient.inductionOn q (fun z => congrFun heq z)

end
end ImbalancedChen.Part3.Gamma0QuotientContinuousFaithfulness20261202
