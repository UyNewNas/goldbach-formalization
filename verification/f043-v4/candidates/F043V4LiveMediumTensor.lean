import ImbalancedChen.F043V4LiveMediumAtom

/-!
F043.11.rev1 / F043.word.rev1. SOURCE CANDIDATE.
Literal signed ALL16 modulus tensor; preserve all three computed
coefficients and the original complete-level HB discrepancy.
Right-closed ownership gives disjoint reconstruction including one
and powers of two. No absolute value replacement, no analytic PP claim.
-/
namespace ImbalancedChen.P5Z.F043V4LiveMediumTensor
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen
open Part3 (MediumAtom factorCarrier)
open HBRightClosedDyadicRoles (Block Owns owner owner_owns owns_unique)
open ActualHBDyadicProductWindow (lower)
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment ActualInnerPerLabelGamma SameWholeAssignmentPerLabel
open F043V4MediumGammaOwners F043V4ActualHBMediumFibre
open F043V4AllGroupLiveWindow
open ActualRoughHeathBrownWords (Role)
open ActualHBPostModulusLogCutoff (completeProduct hbSlots)
open ActualAllRankOccurrenceFourierBridge (occurrenceMode)
open P4BUpperPairOrderedRowGeometry (blockScales)
open P4BOriginalHighRankComplementBlocks (fibre)

/-- Exact owner sum, adapted from the original
P4BOriginalMediumSignedFibre.owner_sum with the ALL16 ownerCut. -/
theorem owner_sum (S : Finset ℕ) (f : ℕ → ℝ)
    (hp : ∀ q∈S,0<q) (H : ℕ → ℂ) :
    (∑ D∈S.image owner,∑ q∈factorCarrier (lower D:ℝ),
      ownerCut S f D q * H q) = ∑ q∈S,(f q:ℂ)*H q := by
  rw [←Finset.sum_fiberwise_of_maps_to (s:=S) (t:=S.image owner) (g:=owner)
    (fun q hq => Finset.mem_image_of_mem owner hq) (fun q => (f q:ℂ)*H q)]
  apply Finset.sum_congr rfl
  intro D _
  let T := S.filter (fun q => owner q=D)
  have hsub : T⊆factorCarrier (lower D:ℝ) := by
    intro q hq
    obtain ⟨hqS,hqD⟩ := Finset.mem_filter.mp hq
    exact block_subset_factorCarrier D
      ((OrderedFactorTupleRectangleReindex.mem_blockIntegers D q).mpr
        (hqD ▸ owner_owns (hp q hqS)))
  calc
    _ = ∑ q∈T,ownerCut S f D q*H q := by
      symm
      apply Finset.sum_subset hsub
      intro q _ hq
      have hn : ¬(q∈S ∧ Owns D q) := fun h => hq (Finset.mem_filter.mpr
        ⟨h.1,(owns_unique (hp q h.1) h.2).symm⟩)
      simp [ownerCut,hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hq
      rw [ownerCut,if_pos ⟨hs,he ▸ owner_owns (hp q hs)⟩]

/-- Apply owner reconstruction to three independent factor axes.
The actual test H sees only the original integers, not their owner
indices. This is an exact signed identity, also for complex modes. -/
theorem owner_triple_sum (S T W : Finset ℕ) (f g h : ℕ → ℝ)
    (hS : ∀ q∈S,0<q) (hT : ∀ q∈T,0<q) (hW : ∀ q∈W,0<q)
    (H : ℕ → ℕ → ℕ → ℂ) :
    (∑ D∈S.image owner, ∑ E∈T.image owner, ∑ G∈W.image owner,
      ∑ a∈factorCarrier (lower D:ℝ), ∑ b∈factorCarrier (lower E:ℝ),
      ∑ c∈factorCarrier (lower G:ℝ),
      ownerCut S f D a * ownerCut T g E b * ownerCut W h G c * H a b c) =
    ∑ a∈S, ∑ b∈T, ∑ c∈W, (f a:ℂ)*(g b:ℂ)*(h c:ℂ)*H a b c := by
  -- The carrier of one owner does not depend on either of the other two.
  let SD := fun D : Block => factorCarrier (lower D:ℝ)
  let U := S.image owner
  let V := T.image owner
  let Z := W.image owner
  let P := fun D E G a b c =>
    ownerCut S f D a * ownerCut T g E b * ownerCut W h G c * H a b c
  have hc (D E : Block) (a b : ℕ) :
      (∑ G∈Z,∑ c∈SD G,P D E G a b c) =
      ∑ c∈W,ownerCut S f D a*ownerCut T g E b*(h c:ℂ)*H a b c := by
    dsimp [P,Z,SD]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      owner_sum W h hW (fun c => ownerCut S f D a*ownerCut T g E b*H a b c)
  have hb (D : Block) (a : ℕ) :
      (∑ E∈V,∑ b∈SD E,∑ c∈W,
        ownerCut S f D a*ownerCut T g E b*(h c:ℂ)*H a b c) =
      ∑ b∈T,∑ c∈W,ownerCut S f D a*(g b:ℂ)*(h c:ℂ)*H a b c := by
    calc
      _ = ∑ c∈W,∑ E∈V,∑ b∈SD E,
          ownerCut S f D a*ownerCut T g E b*(h c:ℂ)*H a b c := by
        simp_rw [Finset.sum_comm (s:=SD _) (t:=W)]
        rw [Finset.sum_comm (s:=V) (t:=W)]
      _ = ∑ c∈W,∑ b∈T,ownerCut S f D a*(g b:ℂ)*(h c:ℂ)*H a b c := by
        apply Finset.sum_congr rfl
        intro c _
        simpa only [V,SD,mul_assoc,mul_left_comm,mul_comm] using
          owner_sum T g hT (fun b => ownerCut S f D a*(h c:ℂ)*H a b c)
      _ = _ := Finset.sum_comm
  change (∑ D∈U,∑ E∈V,∑ G∈Z,∑ a∈SD D,∑ b∈SD E,∑ c∈SD G,P D E G a b c) = _
  calc
    _ = ∑ D∈U,∑ a∈SD D,∑ E∈V,∑ b∈SD E,∑ G∈Z,∑ c∈SD G,P D E G a b c := by
      apply Finset.sum_congr rfl
      intro D _
      simp_rw [Finset.sum_comm (s:=Z) (t:=SD D)]
      rw [Finset.sum_comm (s:=V) (t:=SD D)]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro E _
      rw [Finset.sum_comm (s:=Z) (t:=SD E)]
    _ = ∑ D∈U,∑ a∈SD D,∑ b∈T,∑ c∈W,
        ownerCut S f D a*(g b:ℂ)*(h c:ℂ)*H a b c := by
      simp_rw [hc,hb]
    _ = ∑ b∈T,∑ c∈W,∑ D∈U,∑ a∈SD D,
        ownerCut S f D a*(g b:ℂ)*(h c:ℂ)*H a b c := by
      simp_rw [Finset.sum_comm (s:=SD _) (t:=T)]
      rw [Finset.sum_comm (s:=U) (t:=T)]
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [Finset.sum_comm (s:=SD _) (t:=W)]
      rw [Finset.sum_comm (s:=U) (t:=W)]
    _ = ∑ b∈T,∑ c∈W,∑ a∈S,(f a:ℂ)*(g b:ℂ)*(h c:ℂ)*H a b c := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      simpa only [U,SD,mul_assoc,mul_left_comm,mul_comm] using
        owner_sum S f hS (fun a => (g b:ℂ)*(h c:ℂ)*H a b c)
    _ = _ := by
      simp_rw [Finset.sum_comm (s:=W) (t:=S)]
      rw [Finset.sum_comm (s:=T) (t:=S)]

/-- Complex linear extension of the literal historical ALL16 tensor,
using the same three supports and the same real signed coefficients. -/
def tensorMode (n N m r : ℕ) (eta : ℚ) (rho B A : ℝ) (key : Key n m r)
    (H : ℕ → ℂ) : ℂ :=
  let out := labelGroups n N m r eta A key
  ∑ a∈support (commonAlphabet N m) out.1,
    ∑ b∈support (commonAlphabet N m) out.2.1,
    ∑ c∈attachedSupport (commonAlphabet N m) out.2.2 N
      (cellCap n N eta key.1) ((N:ℝ)^rho),
      (gamma (commonAlphabet N m) out.1 a:ℂ) *
      (gamma (commonAlphabet N m) out.2.1 b:ℂ) *
      (attachedGamma (commonAlphabet N m) out.2.2 N
        (cellCap n N eta key.1) r ((N:ℝ)^rho) B c:ℂ) * H (a*b*c)

theorem tensorMode_real (n N m r : ℕ) (eta : ℚ) (rho B A : ℝ)
    (key : Key n m r) (H : ℕ → ℝ) :
    tensorMode n N m r eta rho B A key (fun q => (H q:ℂ)) =
      (All16ComputedMarkedTensorBudget.tensor n N m r eta rho B A key H:ℂ) := by
  unfold tensorMode All16ComputedMarkedTensorBudget.tensor
  push_cast <;> rfl

/-- For one original ordered HB complementary fibre, the exact
computed modulus tensor is the signed sum of native MediumAtom errors
times the original log restoration scalar. No estimate is used here. -/
theorem tensorMode_eq_signed_atoms {t n N m r : ℕ}
    (eta : ℚ) (rho B A : ℝ) (key : Key n m r)
    (bs : Fin t → Block) (i : Fin t) (C : Block) (Z : ℝ)
    (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ)
    (hu : 1<lower (bs i)) :
    let out := labelGroups n N m r eta A key
    let S := support (commonAlphabet N m) out.1
    let T := support (commonAlphabet N m) out.2.1
    let W := attachedSupport (commonAlphabet N m) out.2.2 N
      (cellCap n N eta key.1) ((N:ℝ)^rho)
    tensorMode n N m r eta rho B A key (fun q =>
      ∑ y∈fibre bs i C,hbSlots Z ys rs y * occurrenceMode (blockScales bs) y xi *
        residueTest N q (completeProduct y)) =
    ((∏ j,P4BOriginalMediumHBHead.scalar (bs j) (rs j):ℝ):ℂ) *
      ∑ D∈S.image owner,∑ E∈T.image owner,∑ G∈W.image owner,
        (atom (N := N) eta rho B A key bs i C Z ys rs xi D E G).signedError := by
  dsimp only
  let out := labelGroups n N m r eta A key
  let S := support (commonAlphabet N m) out.1
  let T := support (commonAlphabet N m) out.2.1
  let W := attachedSupport (commonAlphabet N m) out.2.2 N
    (cellCap n N eta key.1) ((N:ℝ)^rho)
  let f := gamma (commonAlphabet N m) out.1
  let g := gamma (commonAlphabet N m) out.2.1
  let h := attachedGamma (commonAlphabet N m) out.2.2 N
    (cellCap n N eta key.1) r ((N:ℝ)^rho) B
  let H := fun q : ℕ => ∑ y∈fibre bs i C,
    hbSlots Z ys rs y * occurrenceMode (blockScales bs) y xi *
      residueTest N q (completeProduct y)
  let s : ℂ := ((∏ j,P4BOriginalMediumHBHead.scalar (bs j) (rs j):ℝ):ℂ)
  have hS : ∀ q∈S,0<q := fun q hq => (common_product_coprime N m out.1 hq).1
  have hT : ∀ q∈T,0<q := fun q hq => (common_product_coprime N m out.2.1 hq).1
  have hW : ∀ q∈W,0<q := fun q hq =>
    (common_attached_product_coprime N (cellCap n N eta key.1) m out.2.2 ((N:ℝ)^rho) hq).1
  change (∑ a∈S,∑ b∈T,∑ c∈W,(f a:ℂ)*(g b:ℂ)*(h c:ℂ)*H (a*b*c)) = _
  rw [←owner_triple_sum S T W f g h hS hT hW (fun a b c => H (a*b*c))]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro G _
  let d := atom (N := N) eta rho B A key bs i C Z ys rs xi D E G
  change _ = s*d.signedError
  unfold MediumAtom.signedError
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  have heq : H (a*b*c) = s*d.discrepancy (a*b*c) :=
    actual_fibre_eq_medium_discrepancy eta rho B A key bs i C Z ys rs xi D E G hu _
  rw [heq]
  change d.gamma1 a*d.gamma2 b*d.gamma3 c*(s*d.discrepancy (a*b*c)) = _
  ring

/-- Occupancy refers to the arithmetic coefficient, not to one
frequency value of the independent geometric test. -/
def occupied (S : Finset ℕ) (f : ℕ → ℝ) (D : Block) : Prop :=
  ∃ q, ownerCut S f D q ≠ 0

theorem unoccupied_cut_zero {S : Finset ℕ} {f : ℕ → ℝ} {D : Block}
    (h : ¬ occupied S f D) (q : ℕ) : ownerCut S f D q = 0 := by
  by_contra hn
  exact h ⟨q,hn⟩

theorem signedError_zero_gamma1 (d : MediumAtom) (h : ∀ q,d.gamma1 q=0) :
    d.signedError = 0 := by simp [MediumAtom.signedError,h]

theorem signedError_zero_gamma2 (d : MediumAtom) (h : ∀ q,d.gamma2 q=0) :
    d.signedError = 0 := by simp [MediumAtom.signedError,h]

theorem signedError_zero_gamma3 (d : MediumAtom) (h : ∀ q,d.gamma3 q=0) :
    d.signedError = 0 := by simp [MediumAtom.signedError,h]

/-- The actual triple-owner sum may delete empty arithmetic owners
only because their entire signed error is exactly zero.  In particular
this does not permit modewise deletion of geometrically dead fibres. -/
theorem signed_atoms_occupied_only {t n N m r : ℕ}
    (eta : ℚ) (rho B A : ℝ) (key : Key n m r)
    (bs : Fin t → Block) (i : Fin t) (C : Block) (Z : ℝ)
    (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ) :
    let out := labelGroups n N m r eta A key
    let S := support (commonAlphabet N m) out.1
    let T := support (commonAlphabet N m) out.2.1
    let W := attachedSupport (commonAlphabet N m) out.2.2 N
      (cellCap n N eta key.1) ((N:ℝ)^rho)
    let f := gamma (commonAlphabet N m) out.1
    let g := gamma (commonAlphabet N m) out.2.1
    let h := attachedGamma (commonAlphabet N m) out.2.2 N
      (cellCap n N eta key.1) r ((N:ℝ)^rho) B
    let d := atom (N := N) eta rho B A key bs i C Z ys rs xi
    (∑ D∈S.image owner,∑ E∈T.image owner,∑ G∈W.image owner,(d D E G).signedError) =
    ∑ D∈(S.image owner).filter (occupied S f),
      ∑ E∈(T.image owner).filter (occupied T g),
        ∑ G∈(W.image owner).filter (occupied W h),(d D E G).signedError := by
  dsimp only
  let out := labelGroups n N m r eta A key
  let S := support (commonAlphabet N m) out.1
  let T := support (commonAlphabet N m) out.2.1
  let W := attachedSupport (commonAlphabet N m) out.2.2 N
    (cellCap n N eta key.1) ((N:ℝ)^rho)
  let f := gamma (commonAlphabet N m) out.1
  let g := gamma (commonAlphabet N m) out.2.1
  let h := attachedGamma (commonAlphabet N m) out.2.2 N
    (cellCap n N eta key.1) r ((N:ℝ)^rho) B
  let d := atom (N := N) eta rho B A key bs i C Z ys rs xi
  change (∑ D∈S.image owner,∑ E∈T.image owner,∑ G∈W.image owner,(d D E G).signedError) = _
  symm
  apply Eq.trans (Finset.sum_congr rfl (fun D _ => ?_))
  · apply Eq.trans (Finset.sum_congr rfl (fun E _ => ?_))
    · apply Finset.sum_subset (Finset.filter_subset _ _)
      intro G hG hnot
      have hn : ¬ occupied W h G := fun ho => hnot (Finset.mem_filter.mpr ⟨hG,ho⟩)
      exact signedError_zero_gamma3 (d D E G) (fun q => unoccupied_cut_zero hn q)
    · apply Finset.sum_subset (Finset.filter_subset _ _)
      intro E hE hnot
      have hn : ¬ occupied T g E := fun ho => hnot (Finset.mem_filter.mpr ⟨hE,ho⟩)
      apply Finset.sum_eq_zero
      intro G _
      exact signedError_zero_gamma2 (d D E G) (fun q => unoccupied_cut_zero hn q)
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro D hD hnot
    have hn : ¬ occupied S f D := fun ho => hnot (Finset.mem_filter.mpr ⟨hD,ho⟩)
    apply Finset.sum_eq_zero
    intro E _
    apply Finset.sum_eq_zero
    intro G _
    exact signedError_zero_gamma1 (d D E G) (fun q => unoccupied_cut_zero hn q)

#print axioms signed_atoms_occupied_only

#print axioms owner_sum
#print axioms owner_triple_sum
#print axioms tensorMode_real
#print axioms tensorMode_eq_signed_atoms
end
end ImbalancedChen.P5Z.F043V4LiveMediumTensor
