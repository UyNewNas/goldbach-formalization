import ImbalancedChen.Part3NativeAllCuspFrameCovariance
import Mathlib.NumberTheory.ModularForms.Cusps

/-! The exact original signed primitive-row quotient for Young's cusp
family and its identification with the actual projective Γ₀ cusp orbit. -/
namespace ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110

noncomputable section
open Complex Matrix Matrix.SpecialLinearGroup EisensteinSeries UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators OnePoint
open PrimitiveEisensteinParameterAnalytic PrimitiveRealEisensteinAutomorphy
open PrimitiveEisensteinParameterAutomorphy
open Gamma0ParabolicBottomRow20261025a Gamma0GeneralCuspWidth20261025a
open Gamma0FiniteMeasureCarrier20261024z
open NativeAllCuspEisenstein20261026b NativeAllCuspFrameCovariance20261026b

private theorem pair_comp (g h : SL(2,ℤ)) (v : PrimitivePair) :
    primitivePairEquiv h (primitivePairEquiv g v) = primitivePairEquiv (g*h) v := by
  apply Subtype.ext
  simp only [primitivePairEquiv_value,Matrix.vecMul_vecMul,coe_mul]

private theorem pair_one (v : PrimitivePair) : primitivePairEquiv (1 : SL(2,ℤ)) v = v := by
  apply Subtype.ext
  simp [primitivePairEquiv_value]

/-- Literal right action on signed primitive rows. Since the central
negative identity lies in the group, the quotient counts each cusp once. -/
def rightRowSetoid (N : ℕ) : Setoid PrimitivePair where
  r v w := ∃ γ : CongruenceSubgroup.Gamma0 N, primitivePairEquiv (γ : SL(2,ℤ)) v = w
  iseqv := {
    refl := fun v => ⟨1,pair_one v⟩
    symm := by
      rintro v w ⟨γ,rfl⟩
      exact ⟨γ⁻¹,by simp only [Subgroup.coe_inv,pair_comp,mul_inv_cancel,pair_one]⟩
    trans := by
      rintro v w u ⟨γ,rfl⟩ ⟨δ,rfl⟩
      exact ⟨γ*δ,by simp only [Subgroup.coe_mul,pair_comp]⟩ }

abbrev CuspRowClass (N : ℕ) := Quotient (rightRowSetoid N)

def rowClass (N : ℕ) (v : PrimitivePair) : CuspRowClass N := Quotient.mk _ v

def matrixRow (g : SL(2,ℤ)) : PrimitivePair :=
  ⟨bottomRow g,(mem_gammaSet_one _).mpr (bottomRow_bezout g)⟩

theorem matrixRow_mul (g h : SL(2,ℤ)) :
    matrixRow (g*h) = primitivePairEquiv h (matrixRow g) := by
  apply Subtype.ext
  rw [primitivePairEquiv_value]
  rfl

private theorem exists_rowFrame (v : PrimitivePair) :
    ∃ g : SL(2,ℤ), matrixRow g⁻¹ = v := by
  obtain ⟨h,hC,hD⟩ := ((mem_gammaSet_one v.1).mp v.property).exists_SL2_row 1
  refine ⟨h⁻¹,?_⟩
  rw [inv_inv]
  apply Subtype.ext
  funext j
  fin_cases j
  · exact hC
  · exact hD

/-- Every integral cusp frame belongs to its own bottom-row orbit;
the original allowed-row predicate is precisely this quotient fiber. -/
theorem allowed_iff_same_class (N : ℕ) (g : SL(2,ℤ)) (v : PrimitivePair) :
    allowedRow N g v ↔ rowClass N v = rowClass N (matrixRow g⁻¹) := by
  constructor
  · rintro ⟨γ,hγ⟩
    apply Eq.symm
    apply Quotient.sound
    refine ⟨γ,?_⟩
    rw [← matrixRow_mul]
    exact Subtype.ext hγ
  · intro h
    obtain ⟨γ,hγ⟩ := Quotient.exact h.symm
    refine ⟨γ,?_⟩
    change primitivePairEquiv (γ : SL(2, ℤ)) (matrixRow g⁻¹) = v at hγ
    rw [← matrixRow_mul] at hγ
    exact congrArg Subtype.val hγ

/-- Equality of indices is exactly equivalence of the actual cusp frames
under the original subgroup on the left and an integral translation on the
right. The subgroup absorbs the central sign. -/
theorem frames_same_class_iff (N : ℕ) (g h : SL(2,ℤ)) :
    rowClass N (matrixRow g⁻¹) = rowClass N (matrixRow h⁻¹) ↔
      ∃ γ : CongruenceSubgroup.Gamma0 N, ∃ k : ℤ,
        h = (γ : SL(2,ℤ))*g*ModularGroup.T^k := by
  constructor
  · intro he
    obtain ⟨δ,hδ⟩ := (allowed_iff_same_class N g (matrixRow h⁻¹)).mpr he.symm
    obtain ⟨j,hj⟩ := (bottomRow_eq_iff_left_translation (g⁻¹*(δ : SL(2,ℤ))) h⁻¹).mp hδ.symm
    refine ⟨δ⁻¹,-j,?_⟩
    simpa only [inv_inv,_root_.mul_inv_rev,Subgroup.coe_inv,_root_.zpow_neg,mul_assoc] using
      congrArg Inv.inv hj
  · rintro ⟨γ,k,rfl⟩
    apply Eq.symm
    apply (allowed_iff_same_class N g _).mp
    refine ⟨γ⁻¹,?_⟩
    change bottomRow (g⁻¹*((γ⁻¹ : CongruenceSubgroup.Gamma0 N) : SL(2,ℤ))) =
      bottomRow (((γ : SL(2,ℤ))*g*ModularGroup.T^k)⁻¹)
    rw [Subgroup.coe_inv,_root_.mul_inv_rev,_root_.mul_inv_rev,← _root_.zpow_neg,bottomRow_left_translation]

private def classFromCoset (N : ℕ) [NeZero N] (x : gamma0Classes N) : CuspRowClass N :=
  rowClass N (matrixRow (Quotient.out x))

private theorem classFromCoset_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (classFromCoset N) := by
  intro x
  obtain ⟨g,hg⟩ := exists_rowFrame x.out
  let r := g⁻¹
  let a : gamma0Classes N := QuotientGroup.mk r
  have hq : (QuotientGroup.mk r : gamma0Classes N) = QuotientGroup.mk a.out :=
    (Quotient.out_eq' a).symm
  let γ : CongruenceSubgroup.Gamma0 N := ⟨r⁻¹*a.out,QuotientGroup.eq.mp hq⟩
  have H : r*(γ : SL(2,ℤ)) = a.out := by dsimp [γ]; group
  have hrow : rowClass N (matrixRow r) = classFromCoset N a := by
    apply Quotient.sound
    exact ⟨γ,by rw [← matrixRow_mul,H]⟩
  refine ⟨a,hrow.symm.trans ?_⟩
  change rowClass N (matrixRow g⁻¹) = x
  rw [hg]
  exact Quotient.out_eq x

private instance (N : ℕ) [NeZero N] : Fintype (gamma0Classes N) :=
  (CongruenceSubgroup.Gamma0 N).fintypeQuotientOfFiniteIndex

noncomputable instance (N : ℕ) [NeZero N] : Fintype (CuspRowClass N) := by
  letI : Finite (CuspRowClass N) := Finite.of_surjective _ (classFromCoset_surjective N)
  exact Fintype.ofFinite _

def classFrame {N : ℕ} (x : CuspRowClass N) : SL(2,ℤ) :=
  Classical.choose (exists_rowFrame x.out)

theorem classFrame_row {N : ℕ} (x : CuspRowClass N) : matrixRow (classFrame x)⁻¹ = x.out :=
  Classical.choose_spec (exists_rowFrame x.out)

theorem classFrame_fiber {N : ℕ} (x : CuspRowClass N) (v : PrimitivePair) :
    allowedRow N (classFrame x) v ↔ rowClass N v = x := by
  rw [allowed_iff_same_class,classFrame_row,show rowClass N x.out = x from Quotient.out_eq x]

abbrev NativeCusps (N : ℕ) :=
  CuspOrbits (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))

def nativeFrameOrbit (N : ℕ) [NeZero N] (g : SL(2,ℤ)) : NativeCusps N :=
  Quotient.mk'' (⟨mapGL ℝ g • (OnePoint.infty : OnePoint ℝ),
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr (isCusp_SL2Z_iff'.mpr ⟨g,rfl⟩)⟩ :
      cuspsSubMulAction (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)))

private theorem translates_infty (k : ℤ) : mapGL ℝ (ModularGroup.T^k) • (OnePoint.infty : OnePoint ℝ) = (OnePoint.infty : OnePoint ℝ) := by
  rw [OnePoint.smul_infty_eq_self_iff, mapGL_coe_matrix]
  change (((ModularGroup.T ^ k : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
  norm_num [ModularGroup.coe_T_zpow]

/-- The signed primitive-row quotient is identified with Mathlib's
original projective cusp orbit, for arbitrary composite positive level. -/
theorem nativeFrameOrbit_eq_iff (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) :
    nativeFrameOrbit N g = nativeFrameOrbit N h ↔
      rowClass N (matrixRow g⁻¹) = rowClass N (matrixRow h⁻¹) := by
  rw [frames_same_class_iff]
  constructor
  · intro he
    obtain ⟨δ,hδ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he.symm)
    obtain ⟨a,ha,ham⟩ := δ.property
    let γ : CongruenceSubgroup.Gamma0 N := ⟨a,ha⟩
    have hc : mapGL ℝ a • (mapGL ℝ g • (OnePoint.infty : OnePoint ℝ)) = mapGL ℝ h • (OnePoint.infty : OnePoint ℝ) := by
      have H := congrArg (fun x : cuspsSubMulAction
        (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) => (x : OnePoint ℝ)) hδ
      simp only [SubMulAction.val_smul, Subgroup.smul_def] at H
      change (δ : GL (Fin 2) ℝ) • (mapGL ℝ g • (OnePoint.infty : OnePoint ℝ)) = mapGL ℝ h • (OnePoint.infty : OnePoint ℝ) at H
      simpa only [ham] using H
    let A : SL(2,ℤ) := (a*g)⁻¹*h
    have hc' : mapGL ℝ (a*g) • (OnePoint.infty : OnePoint ℝ) = mapGL ℝ h • (OnePoint.infty : OnePoint ℝ) := by
      simpa only [map_mul,mul_smul] using hc
    have hfix : mapGL ℝ A • (OnePoint.infty : OnePoint ℝ) = (OnePoint.infty : OnePoint ℝ) := by
      change mapGL ℝ ((a*g)⁻¹*h) • (OnePoint.infty : OnePoint ℝ) = (OnePoint.infty : OnePoint ℝ)
      rw [map_mul,map_inv,mul_smul,← hc',inv_smul_smul]
    have hzero : A 1 0 = 0 := by
      simpa [OnePoint.smul_infty_eq_self_iff,mapGL_coe_matrix] using hfix
    obtain ⟨k,hk|hk⟩ := (lowerLeft_zero_iff_signed_translation A).mp hzero
    · refine ⟨γ,k,?_⟩
      change h = a*g*ModularGroup.T^k
      rw [← hk]
      dsimp [A]
      group
    · let δ' : CongruenceSubgroup.Gamma0 N := ⟨-a,
        (Gamma0ActualCuspsSourceOnly.gamma0_mem_iff_level_dvd_c N _).mpr
          (by simpa using dvd_neg.mpr ((Gamma0ActualCuspsSourceOnly.gamma0_mem_iff_level_dvd_c N _).mp ha))⟩
      refine ⟨δ',k,?_⟩
      have H : h = (a*g)*A := by dsimp [A]; group
      change h = (-a)*g*ModularGroup.T^k
      simpa only [hk,mul_neg,neg_mul] using H
  · rintro ⟨γ,k,rfl⟩
    apply Eq.symm
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    refine ⟨⟨mapGL ℝ (γ : SL(2,ℤ)),⟨(γ : SL(2,ℤ)),γ.property,rfl⟩⟩,?_⟩
    apply Subtype.ext
    simp only [SubMulAction.val_smul, Subgroup.smul_def]
    change mapGL ℝ (γ : SL(2,ℤ)) • (mapGL ℝ g • (OnePoint.infty : OnePoint ℝ)) =
      mapGL ℝ ((γ : SL(2,ℤ))*g*ModularGroup.T^k) • (OnePoint.infty : OnePoint ℝ)
    simp only [map_mul,mul_smul,translates_infty]

def nativeCuspEquiv (N : ℕ) [NeZero N] : CuspRowClass N ≃ NativeCusps N := by
  apply Equiv.ofBijective (fun x => nativeFrameOrbit N (classFrame x))
  constructor
  · intro x y h
    have H := (nativeFrameOrbit_eq_iff N _ _).mp h
    simpa only [classFrame_row,rowClass,Quotient.out_eq] using H
  · intro x
    refine Quotient.inductionOn x ?_
    intro c
    obtain ⟨g,hg⟩ := isCusp_SL2Z_iff'.mp
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp c.property)
    refine ⟨rowClass N (matrixRow g⁻¹),?_⟩
    have hc : Quotient.mk'' c = nativeFrameOrbit N g := by
      apply congrArg (fun z : cuspsSubMulAction
        (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) => Quotient.mk'' z)
      exact Subtype.ext hg
    change nativeFrameOrbit N (classFrame _) = Quotient.mk'' c
    rw [hc,nativeFrameOrbit_eq_iff,classFrame_row]
    exact Quotient.out_eq _

/-- The original width-normalized series is independent of the integral
frame on each actual native cusp, on its initial half-plane. -/
theorem cuspEisenstein_eq_of_nativeFrameOrbit_eq (N : ℕ) [NeZero N] {g h : SL(2, ℤ)}
    (he : nativeFrameOrbit N g = nativeFrameOrbit N h) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    cuspEisenstein N g s z = cuspEisenstein N h s z := by
  obtain ⟨γ, k, rfl⟩ := (frames_same_class_iff N g h).mp ((nativeFrameOrbit_eq_iff N g h).mp he)
  rw [cuspEisenstein_frame_right_translation N (NeZero.pos N) _ k s hs,
    cuspEisenstein_frame_left_Gamma0 N (NeZero.pos N) γ g s hs]

end
end ImbalancedChen.Part3.ActualCharacterCuspExpansion20261110
