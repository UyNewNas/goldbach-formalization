import ImbalancedChen.Part3OriginalHeckeStripPairing
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

namespace ImbalancedChen.Part3.OriginalHolomorphicPoincare20261112

noncomputable section
open MeasureTheory Filter UpperHalfPlane Complex Set
open scoped MatrixGroups ModularForm UpperHalfPlane ComplexConjugate Topology InnerProductSpace
open OriginalHolomorphicCuspFrames20261110 OriginalHolomorphicPeterssonSpace20261112
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalPeterssonPretrace20261112 OriginalHeckeStripPairing20261112
open Gamma0FiniteMeasureCarrier20261024z
open Gamma0ParabolicCosetRows20261025a Gamma0ParabolicEffectiveDecomposition20261025a
open Gamma0ActualParabolicUnfolding20261025a

def heckeSeed (m : ℕ) (s : ℝ) (w : ℍ) : ℂ := (w.im^s : ℝ) * q w^m

def heckeP (N r m : ℕ) (s : ℝ) (w : ℍ) : ℂ :=
  ∑' Q : GammaInfinityCosets N,
    (heckeSeed m s ∣[2*(r:ℤ)] (parabolicRepresentative N Q : SL(2,ℤ))) w

private theorem density {N r : ℕ} (f : Forms N r) (m : ℕ) (s : ℝ) (w : ℍ) :
    petersson (2*(r:ℤ)) (heckeSeed m s) f w = weightSeed f m s w := by
  have h : w.im^(2*(r:ℝ)+s) = w.im^((2*r:ℕ):ℤ)*w.im^s := by
    rw [Real.rpow_add w.im_pos]
    norm_cast
  rw [weightSeed,h,petersson,heckeSeed]
  simp only [map_mul, Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_zpow,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem density_term {N r : ℕ} (f : Forms N r) (m : ℕ) (s : ℝ)
    (g : CongruenceSubgroup.Gamma0 N) (w : ℍ) :
    petersson (2*(r:ℤ)) (heckeSeed m s ∣[2*(r:ℤ)] (g:SL(2,ℤ))) f w =
      weightSeed f m s (g • w) := by
  rw [← density]
  change petersson (2*(r:ℤ)) (heckeSeed m s ∣[2*(r:ℤ)] (g:SL(2,ℤ))) f w =
    petersson (2*(r:ℤ)) (heckeSeed m s) f ((g:SL(2,ℤ)) • w)
  rw [← petersson_slash_SL]
  have hf : ((f : ℍ → ℂ) ∣[2*(r:ℤ)] (g:SL(2,ℤ))) = f :=
    SlashInvariantFormClass.slash_action_eq f _
      (Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩)
  rw [hf]

theorem density_sum {N r : ℕ} (f : Forms N r) (m : ℕ) (s : ℝ) (w : ℍ) :
    petersson (2*(r:ℤ)) (heckeP N r m s) f w =
      parabolicTraceComplex N (weightSeed f m s) w := by
  rw [parabolicTraceComplex]
  simp_rw [← density_term]
  simp only [petersson,heckeP,Complex.conj_tsum,tsum_mul_right]

theorem hecke_pairing (N r : ℕ) [NeZero N] (hr : 0 < r) (f : Forms N r) {m : ℕ} (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) :
    (∫ w in gamma0Carrier N, petersson (2*(r:ℤ)) (heckeP N r m s) f w) =
      (heckeMass r m s : ℂ)*raw N (NeZero.pos N) r 1 m f := by
  simp_rw [density_sum]
  rw [unfolded N r hr f hm hs]
  have hF : (⇑(frameForm N (NeZero.pos N) r f 1) : ℍ→ℂ)=f := by
    funext w
    rw [frameForm_apply,(two_actual_frames N (NeZero.pos N)).1]
    simp
  simp [raw,hF]

/-- Actual Petersson pairings against the full ONB give the holomorphic component
of the regularized Poincaré sum in each original weight. -/
def holComponent (N r m : ℕ) [NeZero N] (s : ℝ) : Forms N r :=
  ∑ i, conj (∫ w in gamma0Carrier N,
    petersson (2*(r:ℤ)) (heckeP N r m s) (formsBasis N r i) w) • formsBasis N r i

def rawVector (N r m : ℕ) [NeZero N] : Forms N r :=
  (InnerProductSpace.toDual ℂ (Forms N r)).symm
    ((raw N (NeZero.pos N) r 1 m).toContinuousLinearMap)

theorem holComponent_eq (N r : ℕ) [NeZero N] (hr : 0 < r) {m : ℕ} (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) :
    holComponent N r m s = (heckeMass r m s : ℂ) • rawVector N r m := by
  rw [holComponent,← basis_complete N r (rawVector N r m), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hecke_pairing N r hr _ hm hs, map_mul,Complex.conj_ofReal,smul_smul]
  congr 2
  rw [← inner_conj_symm,rawVector,InnerProductSpace.toDual_symm_apply]
  rfl

theorem heckeMass_at_zero {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    ContinuousAt (heckeMass r m) 0 ∧ heckeMass r m 0=mass r m := by
  let a (s : ℝ) := 2*(r:ℝ)+s-1
  have ha : ContinuousAt a 0 := by dsimp [a]; fun_prop
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < a 0 := by dsimp [a]; linarith
  have hΓ : ContinuousAt Real.Gamma (a 0) := by
    apply (Real.differentiableAt_Gamma (s := a 0) ?_).continuousAt
    intro n
    linarith only [hp, Nat.cast_nonneg (α := ℝ) n]
  constructor
  · change ContinuousAt (fun s : ℝ =>
      (1 / (4*Real.pi*m))^(a s) * Real.Gamma (a s)) 0
    have hb : (1 / (4*Real.pi*m) : ℝ) ≠ 0 := by positivity
    exact ((Real.continuousAt_const_rpow hb).comp ha).mul (hΓ.comp ha)
  · unfold mass heckeMass
    have hpow : (1 / (4*Real.pi*m) : ℝ)^(2*(r:ℝ)-1) =
        (1 / (4*Real.pi*m) : ℝ)^(2*r-1 : ℕ) := by
      rw [show 2*(r:ℝ)-1=((2*r-1:ℕ):ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ 2*r)]
        push_cast
        ring, Real.rpow_natCast]
    rw [add_zero, hpow]

/-- A norm limit of the actual finite projections even in the lowest holomorphic weight. -/
theorem holComponent_limit (N r : ℕ) [NeZero N] (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    Tendsto (holComponent N r m) (𝓝[>] (0:ℝ)) (𝓝 (Pvector N r 1 m)) := by
  obtain ⟨hc,hz⟩ := heckeMass_at_zero hr hm
  have ht : Tendsto (fun s : ℝ => (heckeMass r m s : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (heckeMass r m 0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds
  have h := ht.smul (tendsto_const_nhds (x:=rawVector N r m))
  rw [hz] at h
  apply h.congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with s hs
  exact (holComponent_eq N r hr hm hs).symm

end
end ImbalancedChen.Part3.OriginalHolomorphicPoincare20261112
