import ImbalancedChen.P3BActualMediumSlot
import ImbalancedChen.P3BActualMediumModulusMargins
import ImbalancedChen.P3BActualNormalizedOccurrences

/-! Actual medium family before any modulus is summed. The chosen index
is the first original medium occurrence. Its complementary owner is
witnessed by the original remaining slots; each group keeps its own
Mellin frequency. Only the modulus fields of the seed atom survive. -/
namespace ImbalancedChen.P3BActualMediumFamily
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators ArithmeticFunction Topology
open P3BActualMediumScale P3BActualMediumSlot P3BActualMediumAuxiliarySW
open P3BActualMediumComplement P3BActualNormalizedOccurrences
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualSmoothRoughCutoff P3BActualSmoothNoMediumGeometry
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition

structure Row (K : ℕ) (b kappa width zeta : ℝ) where
  N : ℕ
  j : Fin 2 → ℕ
  order : Fin 2 → Fin 3
  pair : List Block × List Block
  bank : pair ∈ blockPairBank N order
  witness : Fin 2 → Fin (N+1)
  occupied : blockPairWeight K b kappa width N j order pair witness ≠ 0
  i : Fin (pair.1++pair.2).length
  first : firstMedium (originalLower (completeChartScale j) zeta)
    (originalUpper (completeChartScale j) zeta) (pair.1++pair.2) = some i.val
  k : ℕ
  dyadic : (pair.1++pair.2)[i.val]'i.isLt = .dyadic k
  owner : Block
  ps : List ℕ
  owns : List.Forall₂ Owns ((pair.1++pair.2).eraseIdx i.val) ps
  owner_owns : Owns owner ps.prod
  xi : EuclideanSpace ℝ (Fin 2)
  retained : ‖xi‖ ≤ 1+Real.log (N:ℝ)
  seed : MediumAtom

variable {K : ℕ} {b kappa width zeta : ℝ}

private theorem Row.left_length (s : Row K b kappa width zeta) :
    (roles (s.order 0).val).length=s.pair.1.length := by
  rw [roles_length]
  exact (blockWords_spec s.N _ s.pair.1 (mem_product.mp s.bank).1).1.symm

private theorem Row.right_length (s : Row K b kappa width zeta) :
    (roles (s.order 1).val).length=s.pair.2.length := by
  rw [roles_length]
  exact (blockWords_spec s.N _ s.pair.2 (mem_product.mp s.bank).2).1.symm

def Row.group (s : Row K b kappa width zeta) : Fin 2 :=
  if s.i.val<s.pair.1.length then 0 else 1

def Row.role (s : Row K b kappa width zeta) : Role :=
  (roles (s.order 0).val ++ roles (s.order 1).val)[s.i.val]'(by
    have he : (roles (s.order 0).val ++ roles (s.order 1).val).length = (s.pair.1++s.pair.2).length := by
      simp only [List.length_append,s.left_length,s.right_length]
    exact s.i.isLt.trans_le he.ge)

def Row.leftBlocks (s : Row K b kappa width zeta) : List Block :=
  s.pair.1.eraseIdx s.i.val

def Row.leftRoles (s : Row K b kappa width zeta) : List Role :=
  (roles (s.order 0).val).eraseIdx s.i.val

def Row.rightBlocks (s : Row K b kappa width zeta) : List Block :=
  if s.i.val<s.pair.1.length then s.pair.2
  else s.pair.2.eraseIdx (s.i.val-s.pair.1.length)

def Row.rightRoles (s : Row K b kappa width zeta) : List Role :=
  if s.i.val<s.pair.1.length then roles (s.order 1).val
  else (roles (s.order 1).val).eraseIdx (s.i.val-s.pair.1.length)

theorem Row.complement_blocks_eq (s : Row K b kappa width zeta) :
    s.leftBlocks++s.rightBlocks=(s.pair.1++s.pair.2).eraseIdx s.i.val := by
  rw [List.eraseIdx_append]
  unfold Row.leftBlocks Row.rightBlocks
  split_ifs with h
  · rfl
  · rw [List.eraseIdx_of_length_le (Nat.le_of_not_gt h)]

theorem Row.complement_roles_eq (s : Row K b kappa width zeta) :
    s.leftRoles++s.rightRoles=(roles (s.order 0).val++roles (s.order 1).val).eraseIdx s.i.val := by
  rw [List.eraseIdx_append,s.left_length]
  unfold Row.leftRoles Row.rightRoles
  split_ifs with h
  · rfl
  · rw [List.eraseIdx_of_length_le (s.left_length.symm ▸ Nat.le_of_not_gt h)]

private theorem Row.left_complement_length (s : Row K b kappa width zeta) :
    s.leftRoles.length=s.leftBlocks.length := by
  simp only [Row.leftRoles,Row.leftBlocks,List.length_eraseIdx,s.left_length]

private theorem Row.right_complement_length (s : Row K b kappa width zeta) :
    s.rightRoles.length=s.rightBlocks.length := by
  unfold Row.rightRoles Row.rightBlocks
  split_ifs <;> simp only [List.length_eraseIdx,s.right_length]

def Row.y (s : Row K b kappa width zeta) (g : Fin 2) : ℝ :=
  (2*(2:ℝ)^s.j g)^(1/3:ℝ)

def Row.eta (s : Row K b kappa width zeta) (g : Fin 2) : ℝ :=
  modeFrequency s.xi g

def Row.leftFactors (s : Row K b kappa width zeta) : List (ArithmeticFunction ℂ) :=
  normalizedOccurrenceFactors (chartRoughness K s.j) (s.y 0) s.leftRoles s.leftBlocks

def Row.rightFactors (s : Row K b kappa width zeta) : List (ArithmeticFunction ℂ) :=
  normalizedOccurrenceFactors (chartRoughness K s.j) (s.y 1) s.rightRoles s.rightBlocks

def Row.base (s : Row K b kappa width zeta) : MediumAtom :=
  attachMediumOwner s.seed s.N s.owner (s.eta 0) (s.eta 1)
    s.leftFactors.prod s.rightFactors.prod

def Row.atom (s : Row K b kappa width zeta) : MediumAtom :=
  attachRole s.base K s.k s.j (s.y s.group) (s.eta s.group) s.role

theorem Row.atom_scale (s : Row K b kappa width zeta) :
    s.atom.scale =
      (lower ((s.pair.1++s.pair.2)[s.i.val]'s.i.isLt):ℝ)*(lower s.owner:ℝ) := by
  rw [s.dyadic]
  rfl

theorem Row.atom_residue (s : Row K b kappa width zeta) :
    s.atom.residue=(s.N:ℤ) := rfl

private theorem Row.medium (s : Row K b kappa width zeta) :
    Medium (originalLower (completeChartScale s.j) zeta)
      (originalUpper (completeChartScale s.j) zeta)
      ((s.pair.1++s.pair.2)[s.i.val]'s.i.isLt) := (firstMedium_some s.first).choose_spec.1

theorem Row.complement_factor_count (s : Row K b kappa width zeta) :
    s.leftFactors.length+s.rightFactors.length≤11 := by
  have hL : s.leftFactors.length=s.leftBlocks.length := by
    simp [Row.leftFactors,normalizedOccurrenceFactors,List.length_zipWith,s.left_complement_length]
  have hR : s.rightFactors.length=s.rightBlocks.length := by
    simp [Row.rightFactors,normalizedOccurrenceFactors,List.length_zipWith,s.right_complement_length]
  have ht := congrArg List.length s.complement_blocks_eq
  rw [List.length_append,List.length_eraseIdx_of_lt s.i.isLt,List.length_append] at ht
  have h₀ := (blockWords_spec s.N _ s.pair.1 (mem_product.mp s.bank).1).1
  have h₁ := (blockWords_spec s.N _ s.pair.2 (mem_product.mp s.bank).2).1
  have ho₀ := (s.order 0).isLt
  have ho₁ := (s.order 1).isLt
  omega

theorem Row.atom_beta_bound (s : Row K b kappa width zeta) (m : ℕ) :
    ‖s.atom.beta m‖≤(m.divisors.card:ℝ)^11 := by
  change ‖s.base.beta m‖≤_
  exact attachMediumOwner_beta_norm_le s.seed s.N s.owner (s.eta 0) (s.eta 1)
    s.leftFactors s.rightFactors
    (fun _ hf n => norm_le_one_of_mem_normalizedOccurrenceFactors _ _ _ _ hf n)
    (fun _ hf n => norm_le_one_of_mem_normalizedOccurrenceFactors _ _ _ _ hf n)
    s.complement_factor_count

/-- One threshold precedes every occupied row, its owner, its original
selected role, both retained frequencies, and all seed modulus fields.
The auxiliary SW theorem and all non-modulus admissibility gates hold
for this actual family, not independently for each atom. -/
theorem exists_actual_medium_family_nonmodulus_licences
    (K : ℕ) (hK : 2≤K) {b kappa width kap zeta : ℝ}
    (hwidth : 0<width) (hkap : 0<kap) (hzeta : 0<zeta)
    (hgap : 1/(1+kap)<1-kappa-width) :
    ∃ N₀ : ℕ,
      let I := {s : Row K b kappa width zeta // N₀ ≤ s.N}
      UniformAuxiliarySW (fun s : I => s.val.atom) 1 ∧
        ∀ s : I,
          let d := s.val.atom
          1≤d.U ∧ 1≤d.V ∧ Real.exp (Real.exp 1)<d.scale ∧
          (1/(2048*Real.exp width))*d.scale≤(d.residue.natAbs:ℝ) ∧
          (d.residue.natAbs:ℝ)≤d.scale^(1+kap) ∧
          d.scale^(2*zeta)≤d.U ∧ d.U≤d.scale^(1/3+zeta/2) ∧
          (∀ n∈d.alphaCarrier, ‖d.alpha n‖≤1) ∧
          (∀ n∈d.alphaCarrier, d.alpha n≠0 → ∀ p:ℕ, p.Prime → p∣n →
            d.scale^(1/(Real.log (Real.log d.scale))^3)<(p:ℝ)) ∧
          (∀ m∈d.betaCarrier, ‖d.beta m‖≤(m.divisors.card:ℝ)^11) := by
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp
    (eventually_actual_medium_owner_local_window K hK (b:=b) hwidth hkap hzeta hgap)
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp
    (eventually_actual_medium_moving_residue K (b:=b) hwidth hkap hgap)
  let N₀ := max N₁ N₂
  let I := {s : Row K b kappa width zeta // N₀ ≤ s.N}
  have hw (s : I) :
      1<s.val.atom.U ∧ 1≤ s.val.atom.V ∧ Real.exp (Real.exp 3)≤ s.val.atom.scale ∧
      s.val.atom.scale^(2*zeta)≤ s.val.atom.U ∧
      s.val.atom.U≤ s.val.atom.scale^(1/3+zeta/2) ∧
      s.val.atom.scale≤(2:ℝ)^(6*K+2)*chartXplus s.val.j ∧
      (∀ g:Fin 2, |s.val.eta g|≤Real.log s.val.atom.scale^(2:ℕ)) := by
    let r := s.val
    have hh := h₁ r.N ((le_max_left _ _).trans s.property)
      r.j r.order r.pair r.witness r.occupied r.i r.owner r.ps r.owns r.owner_owns r.medium r.xi r.retained
    dsimp only at hh
    rw [r.dyadic] at hh
    exact hh
  refine ⟨N₀,?_,?_⟩
  · change UniformAuxiliarySW (fun s : I => s.val.atom) 1
    apply uniformAuxiliarySW_of_attached_roles
      (fun s : I => s.val.base) K (fun s => s.val.k) (fun s => s.val.j)
      (fun s => s.val.y s.val.group) (fun s => s.val.eta s.val.group) (fun s => s.val.role)
      2 1 (by norm_num)
    · intro s
      exact (hw s).1
    · intro s
      exact (hw s).2.1
    · intro s _
      exact (hw s).2.2.2.2.2.1
    · intro s _
      have h := (hw s).2.2.2.2.2.2 s.val.group
      rw [Real.rpow_ofNat]
      exact h
  · intro s
    let r := s.val
    let d := r.atom
    have hW := hw s
    have hmove := h₂ r.N ((le_max_right _ _).trans s.property)
      r.j r.order r.pair r.witness r.occupied r.i r.owner r.ps r.owns r.owner_owns
    dsimp only at hmove
    rw [←r.atom_scale] at hmove
    have hres : (d.residue.natAbs:ℝ)=(r.N:ℝ) := by
      change (r.atom.residue.natAbs:ℝ)=(r.N:ℝ)
      rw [r.atom_residue,Int.natAbs_natCast]
    obtain ⟨ha,hrough⟩ := attachRole_actual_alpha_gates r.base K r.k r.j
      (r.y r.group) (r.eta r.group) r.role hW.1 hW.2.2.1 hW.2.2.2.2.2.1
    exact ⟨hW.1.le,hW.2.1,hmove.1,by rw [hres]; exact hmove.2.1,
      by rw [hres]; exact hmove.2.2,hW.2.2.2.1,hW.2.2.2.2.1,
      ha,hrough,fun m _ => r.atom_beta_bound m⟩

end
end ImbalancedChen.P3BActualMediumFamily

