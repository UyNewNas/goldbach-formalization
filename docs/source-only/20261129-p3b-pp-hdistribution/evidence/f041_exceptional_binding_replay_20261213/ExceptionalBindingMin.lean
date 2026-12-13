import ActualExceptionalOldspaceApplicationCandidate
import ImbalancedChen.Part3ActualQuotientMaassPeriod

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
set_option linter.unusedVariables false
open Classical Finset MeasureTheory
open scoped BigOperators ENNReal NNReal MatrixGroups
open ExceptionalWeightExtension
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b
open ActualMaassFourierODE20261026a Gamma0GeneralCuspUnitPeriod20261025a
open ActualCuspFourierSectionSourceOnly NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz CanonicalTensorHyperbolicLaplacianForm20261024z
open NormalizedCuspCompactFourierFubini20261026b
open OriginalContinuousPoincarePackets20261110 ActualContinuousPoincarePairing20261110
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
open private dephase from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
local instance minExceptionalPositiveLevelNeZero (z : ℕ+) : NeZero z.val := ⟨z.property.ne'⟩

/- Verification candidate: derive both packet inequalities from one oldspace family. -/
set_option maxHeartbeats 240000 in
private theorem checked_f041_exceptional_binding_min
    {JMaass : ℕ+ → Type} [∀ z, Countable (JMaass z)]
    [∀ z, MeasurableSpace (JMaass z)] [∀ z, MeasurableSingletonClass (JMaass z)]
    (eigenvalue : ∀ z, JMaass z → ℝ)
    [∀ z, Fintype {r : JMaass z // ¬ (1/4 : ℝ) ≤ eigenvalue z r}]
    (U : ∀ z : ℕ+, JMaass z → Gamma0OrbitSpace z.val → ℂ)
    (hU : ∀ z r, MemLp (U z r) 2 (carrierPushforward z.val))
    (hZero : ∀ z r (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      frameFourier z.val (NeZero.pos z.val) g (U z r) 0 y = 0)
    (hMaassOrth : ∀ z, Orthonormal ℂ (fun r => (hU z r).toLp (U z r)))
    (hComplete : ∀ z, allFrameCuspSubspace z.val (NeZero.pos z.val) ≤
      (Submodule.span ℂ (Set.range (fun r => (hU z r).toLp (U z r)))).topologicalClosure)
    (hu : ∀ z r one, ContDiffOn ℝ 2
      (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one))) upperDomain)
    (hPDE : ∀ z r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p +
          partialY (partialY (chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p) =
        (eigenvalue z r : ℂ) *
          chartPullback (U z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)) p)
    {OB : ℕ+ → Type} [∀ z, Countable (OB z)]
    {OI OD : ∀ z, OB z → Type}
    [∀ z a, Fintype (OI z a)] [∀ z a, Fintype (OD z a)]
    (obNonempty : ∀ z a, Nonempty (OI z a))
    (obIdx : ∀ z, (Σ a, OI z a) ≃ JMaass z)
    (obEll : ∀ z, OB z → ℝ)
    (obEigen : ∀ z a i, eigenvalue z (obIdx z ⟨a,i⟩) = obEll z a)
    (obS : ∀ z, OB z → Submodule ℂ (QuotientL2 z.val))
    (obE : ∀ z a, OrthonormalBasis (OI z a) ℂ (obS z a))
    (obF : ∀ z a, OD z a → obS z a)
    (obUnit : ∀ z a d, ‖obF z a d‖ = 1)
    (obXi : ∀ z a, OI z a → OD z a → ℂ)
    (obExpand : ∀ z a i, obE z a i = ∑ d, obXi z a i d • obF z a d)
    (obBasisRep : ∀ z a i, (obE z a i : QuotientL2 z.val) =
      (hU z (obIdx z ⟨a,i⟩)).toLp (U z (obIdx z ⟨a,i⟩)))
    (D : ∀ z : ℕ+, (Σ a, OD z a) → Gamma0OrbitSpace z.val → ℂ)
    (hDLP : ∀ z r, MemLp (D z r) 2 (carrierPushforward z.val))
    (obDilationRep : ∀ z a d, (obF z a d : QuotientL2 z.val) =
      (hDLP z ⟨a,d⟩).toLp (D z ⟨a,d⟩))
    (hDu : ∀ z r one, ContDiffOn ℝ 2
      (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one))) upperDomain)
    (hDPDE : ∀ z r one p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p +
          partialY (partialY (chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)))) p) =
        (obEll z r.1 : ℂ) *
          chartPullback (D z r ∘ normalizedCuspQuotientMap z.val (NeZero.pos z.val) (originalFrame one)) p)
    (obLam : ∀ z, ℤ → ℕ → ∀ a, OD z a → ℂ)
    (XiM : ℝ≥0) :
    let R : ∀ z, Bool → JMaass z → ℤ → ℂ := fun z =>
      Classical.choose (actual_maass_basis_fourier_rows_of_quotient z.val
        (eigenvalue z) (U z) (hU z) (hu z) (hPDE z))
    let M : ℕ+ → Type := fun z => {r : JMaass z // (1/4 : ℝ) ≤ eigenvalue z r}
    let E : ℕ+ → Type := fun z => {r : JMaass z // ¬ (1/4 : ℝ) ≤ eigenvalue z r}
    let t : ∀ z, M z → ℝ := fun z r => Real.sqrt (eigenvalue z r.val - 1/4)
    let RM : ∀ z, Bool → M z → ℤ → ℂ := fun z one r m => R z one r.val m
    let lambda : ∀ z, E z → ℝ := fun z r => eigenvalue z r.val
    let RE : ∀ z, Bool → E z → ℤ → ℂ := fun z one r m => R z one r.val m
    let RD : ∀ z, Bool → (Σ a, OD z a) → ℤ → ℂ := fun z =>
      Classical.choose (actual_maass_basis_fourier_rows_of_quotient z.val
        (fun r => obEll z r.1) (D z) (hDLP z) (hDu z) (hDPDE z))
    ∀
    (_obCoeff : ∀ z a i d, ‖obXi z a i d‖ ≤ (XiM : ℝ))
    (_obCardBasis : ∀ z a, Fintype.card (OI z a) ≤ z.val.divisors.card)
    (_obCardDilation : ∀ z a, Fintype.card (OD z a) ≤ z.val.divisors.card)
    (_obLamBound : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 → ∀ A : ℕ,
      0 < A → A.Coprime z.val →
      ∀ a d, ‖obLam z s A a d‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (_obABL : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 → ∀ A : ℕ,
      0 < A → A.Coprime z.val → ∀ a d (n : ℕ), 0 < n → n.Coprime A →
      RD z true ⟨a,d⟩ (s * (A : ℤ) * (n : ℤ)) =
        obLam z s A a d * P3Period64NativeReconstructionSourceOnly.e
          ((s : ℝ) * ((A : ℝ)-1) * n / z.val) * RD z true ⟨a,d⟩ (s * (n : ℤ))),
    (∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s A z n * RE z true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      ((XiM : ℝ)^2 * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s 1 z n * RE z true v (s * (n : ℤ))‖ ^ 2)) := by
  intro R M E t RM lambda RE RD obCoeff obCardBasis obCardDilation obLamBound obABL
  classical
  have hRow (z : ℕ+) := Classical.choose_spec (actual_maass_basis_fourier_rows_of_quotient z.val
      (eigenvalue z) (U z) (hU z) (hu z) (hPDE z))
  have hDRow (z : ℕ+) := Classical.choose_spec (actual_maass_basis_fourier_rows_of_quotient z.val
      (fun r => obEll z r.1) (D z) (hDLP z) (hDu z) (hDPDE z))
  let split (z : ℕ+) (p : ℝ → Prop) :
      (Σ a : {a : OB z // p (obEll z a)}, OI z a.val) ≃
        {r : JMaass z // p (eigenvalue z r)} := by
    let map (q : Σ a : {a : OB z // p (obEll z a)}, OI z a.val) :
        {r : JMaass z // p (eigenvalue z r)} :=
      ⟨obIdx z ⟨q.1.val,q.2⟩, by rw [obEigen]; exact q.1.property⟩
    apply Equiv.ofBijective map
    constructor
    · rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ h
      have hh : (⟨a,i⟩ : Σ a, OI z a) = ⟨b,j⟩ :=
        (obIdx z).injective (congrArg Subtype.val h)
      cases hh
      rfl
    · intro r
      obtain ⟨⟨a,i⟩,hi⟩ := (obIdx z).surjective r.val
      have ha : p (obEll z a) := by rw [← obEigen z a i,hi]; exact r.property
      exact ⟨⟨⟨a,ha⟩,i⟩, Subtype.ext hi⟩
  let BE (z : ℕ+) := {a : OB z // ¬ (1/4 : ℝ) ≤ obEll z a}
  let idxE (z : ℕ+) : (Σ a : BE z, OI z a.val) ≃ E z :=
    split z (fun x => ¬ (1/4 : ℝ) ≤ x)
  let (z : ℕ+) : Fintype (BE z) := Fintype.ofInjective
    (fun a => idxE z ⟨a, Classical.choice (obNonempty z a.val)⟩)
    (fun _ _ h => congrArg Sigma.fst ((idxE z).injective h))
  have hExceptionalPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s A z n * RE z true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      ((XiM : ℝ)^2 * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v : E z, W ^ tau (lambda z v) *
        ‖∑ n ∈ J, b n * dephase s 1 z n * RE z true v (s * (n : ℤ))‖ ^ 2) := by
    intro z s hs A hA hAN W hW J b hJ
    exact actual_exceptional_packet_of_oldspace_partition z.val (idxE z)
      (lambda z) (fun a => obEll z a.val)
      (fun a i => obEigen z a.val i)
      (fun r => U z r.val) (fun r => hU z r.val) (RE z)
      (fun r m hm y hy => hRow z r.val true m hm y hy)
      (fun a => obS z a.val) (fun a => obE z a.val) (fun a => obF z a.val)
      (fun a => obUnit z a.val) (fun a => obXi z a.val) (fun a => obExpand z a.val)
      (fun a => obBasisRep z a.val)
      (fun a d => D z ⟨a.val,d⟩) (fun a d => hDLP z ⟨a.val,d⟩)
      (fun a => obDilationRep z a.val)
      (fun a d => RD z true ⟨a.val,d⟩)
      (fun a d m hm y hy => hDRow z ⟨a.val,d⟩ true m hm y hy)
      (XiM : ℝ) XiM.coe_nonneg
      (fun a => obCoeff z a.val) (fun a => obCardBasis z a.val)
      (fun a => obCardDilation z a.val)
      s hs A hA hAN (fun a => obLam z s A a.val)
      (fun a => obLamBound z s hs A hA hAN a.val)
      (fun a => obABL z s hs A hA hAN a.val) W hW J b hJ
  exact hExceptionalPacket

#print axioms checked_f041_exceptional_binding_min

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
