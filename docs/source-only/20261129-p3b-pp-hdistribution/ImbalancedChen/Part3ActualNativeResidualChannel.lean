import ImbalancedChen.Part3ActualResidualCurveAtOne
import ImbalancedChen.Part3ActualCriticalScatteringReciprocity

/-! The original finite Young channel and character sums carry the
computed ordinary residues into the same physical native cusp family. -/
namespace ImbalancedChen.Part3.ActualNativeResidualChannel20261110

noncomputable section
open Set Filter Topology Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualResidualCurveAtOne20261110 ActualCompletedCurveMeans20261110
open ActualCriticalScatteringReciprocity20261110 ActualCriticalScatteringEntry20261110
open ActualCharacterCuspExpansion20261110 ActualCuspDenominatorClasses20261110
open ActualYoungFormalClass20261110 ActualYoungCriticalCusps20261110
open ActualYoungCriticalD20261110 ActualYoungDilationInverse20261110
open ActualYoungCuspCoefficients20261110 ActualYoungCriticalProjection20261110
open Gamma0GeneralCuspUnitPeriod20261025a Gamma0DegeneracyMapSourceOnly
open PrincipalRealPositiveC20261202 (horizontalPoint)
open private band_pos slot from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private Slot.L Slot.pos Slot.j from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private ordinary_spatial finite_mean dilate_cont from ImbalancedChen.Part3ActualNativeHorocycleParameter

local instance (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(band_pos f).ne'⟩
local instance {N : ℕ} [NeZero N] (i : CharacterSlots N) : NeZero i.2.conductor :=
  ⟨i.2.conductor_ne_zero⟩

private theorem coefficient_cont {q L : ℕ} (χ : DirichletCharacter ℂ q) (hL : 0 < L)
    (j b : Div L) : ContinuousAt (fun w : ℂ => dilationCoefficient χ w j b) 1 := by
  let A := fun w : ℂ => kernelMatrix χ w L
  have ht (n : ℕ) : Continuous (fun w : ℂ => twist χ w n) :=
    continuous_const.mul ((continuous_id.neg.mul continuous_const).cexp)
  have hA (i k : Div L) : Continuous (fun w => A w i k) := (ht _).mul (ht _)
  have hc : Continuous A := continuous_pi (fun i => continuous_pi (hA i))
  let row := Pi.single (M := fun _ : Div L => ℂ) j 1
  have hu : Continuous (fun w => (A w).updateRow b row) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    by_cases e : i = b
    · subst i
      simpa only [Matrix.updateRow_self] using (continuous_const : Continuous (fun _ : ℂ => row k))
    · simpa only [Matrix.updateRow_ne e] using hA i k
  have hl : Continuous (levelFactor (q^2*L) (q*j.1)) :=
    (continuous_id.mul continuous_const).cexp
  have hn : (A 1).det * levelFactor (q^2*L) (q*j.1) 1 ≠ 0 :=
    mul_ne_zero (kernel_det_ne_zero χ (by norm_num : 0 < (1 : ℂ).re) L hL) (Complex.exp_ne_zero _)
  have H : ContinuousAt (fun w => ((A w).updateRow b row).det /
      ((A w).det * levelFactor (q^2*L) (q*j.1) w)) 1 :=
    hu.matrix_det.continuousAt.div (hc.matrix_det.mul hl).continuousAt hn
  simpa only [dilationCoefficient, Matrix.adjugate_apply, A, row] using H

private theorem finite_curve {ι : Type*} [Fintype ι] (c : ι → ℂ → ℂ) (F : ι → ℂ → ℍ → ℂ)
    (Z : ℝ → ℍ) (hZ : Continuous Z) (hF : ∀ i s, Continuous (F i s)) (r : ι → ℂ)
    (hc : ∀ i, ContinuousAt (c i) 1) (hf : ∀ i, Tendsto (fun s : ℂ => (s-1)*curveMean Z (F i) s)
      (𝓝[≠] 1) (𝓝 (r i))) : Tendsto (fun s : ℂ =>
      (s-1)*curveMean Z (fun w z => ∑ i, c i w*F i w z) s) (𝓝[≠] 1) (𝓝 (∑ i, c i 1*r i)) := by
  rw [finite_mean c Z hZ hF]
  have HL := tendsto_finsetSum Finset.univ (fun i _ =>
    ((hc i).tendsto.mono_left nhdsWithin_le_nhds).mul (hf i))
  apply HL.congr'
  exact Eventually.of_forall (fun s => by
    change (∑ i, c i s * ((s-1) * curveMean Z (F i) s)) =
      (s-1) * ∑ i, c i s * curveMean Z (F i) s
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring)

private def physicalSlot {N : ℕ} [NeZero N] (i : CharacterSlots N) :=
  slot (NeZero.pos i.2.conductor) i.1 i.2.conductor_dvd_level

def channelResidue {N : ℕ} [NeZero N] (i : CharacterSlots N) : ℂ :=
  ∑ b : Div (Slot.L (physicalSlot i)),
    dilationCoefficient i.2.primitiveCharacter 1 (Slot.j (physicalSlot i)) b *
      dilationResidue i.2.conductor

private theorem channel_rep {N : ℕ} [NeZero N] (i : CharacterSlots N) :
    channelFunction i.1 i.2 = fun w z => ∑ b : Div (Slot.L (physicalSlot i)),
      dilationCoefficient i.2.primitiveCharacter w (Slot.j (physicalSlot i)) b *
        dilationFunction i.2.primitiveCharacter (Slot.pos (physicalSlot i)) b w z := by
  funext w z
  exact D_as_dilations i.2.primitiveCharacter (Slot.pos (physicalSlot i)) (Slot.j (physicalSlot i)) w z

private theorem channel_spatial {N : ℕ} [NeZero N] (i : CharacterSlots N) (s : ℂ) :
    Continuous (channelFunction i.1 i.2 s) := by
  rw [channel_rep i]
  exact continuous_finsetSum _ (fun b _ =>
    ((ordinary_spatial i.2.primitiveCharacter s).comp
      (dilate_cont (dilation (Slot.pos (physicalSlot i)) b))).const_mul _)

theorem channel_curve_residue {N : ℕ} [NeZero N] (i : CharacterSlots N)
    (Z : ℝ → ℍ) (hZ : Continuous Z) :
    Tendsto (fun s : ℂ => (s-1)*curveMean Z (channelFunction i.1 i.2) s)
      (𝓝[≠] 1) (𝓝 (channelResidue i)) := by
  rw [channel_rep i]
  apply finite_curve _ _ Z hZ
    (fun b s => (ordinary_spatial i.2.primitiveCharacter s).comp
      (dilate_cont (dilation (Slot.pos (physicalSlot i)) b)))
    (fun _ => dilationResidue i.2.conductor)
    (fun b => coefficient_cont _ (Slot.pos (physicalSlot i)) _ b)
  intro b
  exact ordinary_curve_residue i.2.primitiveCharacter _
    ((dilate_cont (dilation (Slot.pos (physicalSlot i)) b)).comp hZ)

private def originalInverseWeight {N : ℕ} [NeZero N] (f : Div N)
    (u : (ZMod (band N f.1))ˣ) (ξ : DirichletCharacter ℂ (band N f.1)) : ℂ :=
  ((band N f.1).totient : ℂ)⁻¹ * star (ξ (-(u : ZMod (band N f.1))))

private theorem inverse_value {H : ℕ} [NeZero H] (ξ : DirichletCharacter ℂ H) (a : ZMod H)
    (ha : IsUnit a) : ξ a⁻¹ = star (ξ a) := by
  have h : ξ a⁻¹ * ξ a = 1 := by rw [← map_mul,ZMod.inv_mul_of_unit a ha,map_one]
  have hξ : ξ a ≠ 0 := (ha.map ξ).ne_zero
  rw [MulChar.star_apply',MulChar.inv_apply_eq_inv']
  field_simp [hξ]
  exact h

def nativeResidue (N : ℕ) [NeZero N] (p : NativeCusps N) : ℂ :=
  let a := (youngCuspEquiv N).symm p
  ∑ ξ : DirichletCharacter ℂ (band N a.1.1), originalInverseWeight a.1 a.2 ξ *
    channelResidue (⟨a.1,ξ⟩ : CharacterSlots N)

/-- The same residue is obtained on every continuous compact observation
path, including the original observing horocycle and any constant path. -/
theorem native_curve_residue (N : ℕ) [NeZero N] (a : NativeCusps N) (Z : ℝ → ℍ)
    (hZ : Continuous Z) :
    Tendsto (fun s : ℂ => (s-1)*curveMean Z (cuspFamily N a) s)
      (𝓝[≠] 1) (𝓝 (nativeResidue N a)) := by
  classical
  unfold nativeResidue cuspFamily
  generalize (youngCuspEquiv N).symm a = p
  rcases p with ⟨f,u⟩
  have H : parameterFamily (⟨f,u⟩ : Parameters N) = fun s z =>
      ∑ ξ : DirichletCharacter ℂ (band N f.1),
        originalInverseWeight f u ξ * channelFunction f ξ s z := by
    funext s z
    unfold parameterFamily
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [originalInverseWeight, inverse_value ξ _ u.isUnit.neg, mul_assoc]
    rfl
  rw [H]
  exact finite_curve (fun ξ _ => originalInverseWeight f u ξ) (fun ξ => channelFunction f ξ)
    Z hZ (fun ξ s => channel_spatial (⟨f,ξ⟩ : CharacterSlots N) s)
    (fun ξ => channelResidue (⟨f,ξ⟩ : CharacterSlots N)) (fun _ => continuousAt_const)
    (fun ξ => channel_curve_residue (⟨f,ξ⟩ : CharacterSlots N) Z hZ)

theorem native_point_residue (N : ℕ) [NeZero N] (a : NativeCusps N) (z : ℍ) :
    Tendsto (fun s : ℂ => (s-1)*cuspFamily N a s z) (𝓝[≠] 1) (𝓝 (nativeResidue N a)) := by
  simpa [curveMean] using native_curve_residue N a (fun _ => z) continuous_const

theorem scattering_entry_residue (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) :
    Tendsto (fun s : ℂ => (s-1)*continuedEntry N (NeZero.pos N) g h s) (𝓝[≠] 1)
      (𝓝 (nativeResidue N (nativeFrameOrbit N g))) := by
  classical
  let Z := fun x : ℝ => normalizedScaling N (NeZero.pos N) h • horizontalPoint 1 zero_lt_one x
  have hZ : Continuous Z := by
    change Continuous (fun x : ℝ => SpecialLinearGroup.mapGL ℝ (normalizedScaling N (NeZero.pos N) h) •
      horizontalPoint 1 zero_lt_one x)
    apply (continuous_const_smul _).comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x,1⟩ : ℂ))
    have hxy : (fun x : ℝ => (⟨x,1⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + Complex.I := by
      funext x
      apply Complex.ext <;> simp
    rw [hxy]
    exact Complex.continuous_ofReal.add_const _
  have hx : Tendsto (fun s : ℂ => s-1) (𝓝[≠] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ => s-1) (1 : ℂ) := by fun_prop
    simpa only [sub_self] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℂ) ≤ 𝓝 1)
  have hI (s : ℂ) : ActualParabolicScatteringRows20261110.incoming N g h s 1 =
      if nativeFrameOrbit N h = nativeFrameOrbit N g then 1 else 0 := by
    simp [ActualParabolicScatteringRows20261110.incoming]
  simpa only [continuedEntry,horocycleMean,mul_sub,hI,zero_mul,sub_zero,Z] using
    (native_curve_residue N (nativeFrameOrbit N g) Z hZ).sub (hx.mul
      (tendsto_const_nhds (x := (if nativeFrameOrbit N h = nativeFrameOrbit N g then (1 : ℂ) else 0))))

/-- Reciprocity makes the computed residues of all actual cusps equal. -/
theorem equal_cusp_residues (N : ℕ) [NeZero N] (a b : NativeCusps N) :
    nativeResidue N a = nativeResidue N b := by
  obtain ⟨i,rfl⟩ := (nativeCuspEquiv N).surjective a
  obtain ⟨j,rfl⟩ := (nativeCuspEquiv N).surjective b
  have hnear : {s : ℂ | (1/2 : ℝ) < s.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  apply tendsto_nhds_unique_of_eventuallyEq (scattering_entry_residue N (classFrame i) (classFrame j))
    (scattering_entry_residue N (classFrame j) (classFrame i))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,self_mem_nhdsWithin] with s hs (h₁ : s ≠ 1)
  rw [entries_symmetric N (NeZero.pos N) (classFrame i) (classFrame j) s hs.le h₁]

end
end ImbalancedChen.Part3.ActualNativeResidualChannel20261110
