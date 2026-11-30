import ImbalancedChen.P3BActualMediumFamily
import ImbalancedChen.P3BActualMediumKernel
import ImbalancedChen.P3BActualHBSelectedOccurrence
import ImbalancedChen.P3BActualFirstMediumPosition
import ImbalancedChen.P3BActualSmoothNoMediumReserves
import Batteries.Tactic.OpenPrivate

/-! F040: the actual occupied Fourier mode is the finite sum of the
native medium discrepancies on the same Q and rho. No spectral return
or tensor factorization is an input to this identity. -/
namespace ImbalancedChen.P3BActualMediumFamily
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators ArithmeticFunction Topology
open P3BActualMediumScale P3BActualMediumComplement P3BActualMediumKernel
open P3BActualComplementaryBlockBank P3BActualMediumAuxiliarySW P3BActualMediumRoleProfile
open P3BActualNormalizedOccurrences P3BActualMellinConvolution
open P3BActualHBSelectedOccurrence P3BActualSmoothBlockOrders
open P3BActualSmoothFourierInsertion P3BActualSmoothRoughCutoff
open P3BActualSmoothCarrierWidening P3BActualSmoothNoMediumReserves P3BActualSmoothNoMediumGeometry
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition
open private Row.left_length Row.right_length Row.left_complement_length Row.right_complement_length from ImbalancedChen.P3BActualMediumFamily
open private weighted_nonzero_parts arithmetic_nonzero_rows chartRoughness_nonneg chartWeight_ne_zero_geometry from ImbalancedChen.P3BActualSmoothCarrierWidening
open private rawProduct_append_eq lower_mul_rawProduct_erase from ImbalancedChen.P3BActualMediumScale
open private medium_is_nontrivial_dyadic from ImbalancedChen.P3BActualFirstMediumPosition

variable {K : ℕ} {b kappa width zeta : ℝ}

def Row.fullLeft (s : Row K b kappa width zeta) : ArithmeticFunction ℂ :=
  mellinTwist (s.eta 0) (normalizedOccurrenceFactors (chartRoughness K s.j)
    (s.y 0) (roles (s.order 0).val) s.pair.1).prod

def Row.fullRight (s : Row K b kappa width zeta) : ArithmeticFunction ℂ :=
  mellinTwist (s.eta 1) (normalizedOccurrenceFactors (chartRoughness K s.j)
    (s.y 1) (roles (s.order 1).val) s.pair.2).prod

def Row.selected (s : Row K b kappa width zeta) : ArithmeticFunction ℂ :=
  mellinTwist (s.eta s.group) (normalizedOccurrenceFactor (chartRoughness K s.j)
    (s.y s.group) s.role (.dyadic s.k))

def Row.complement (s : Row K b kappa width zeta) : ArithmeticFunction ℂ :=
  mellinTwist (s.eta 0) s.leftFactors.prod * mellinTwist (s.eta 1) s.rightFactors.prod

def Row.modeScalar (s : Row K b kappa width zeta) : ℂ :=
  centerPhase s.j s.xi * (orderScalar (s.order 0) * orderScalar (s.order 1)) *
    ((occurrenceScalarProduct (roles (s.order 0).val) s.pair.1 : ℂ) *
      (occurrenceScalarProduct (roles (s.order 1).val) s.pair.2 : ℂ))

private theorem normalized_split (z y : ℝ) (rs : List Role) (bs : List Block)
    (hlen : rs.length=bs.length) (i : ℕ) (hi : i<bs.length) :
    (normalizedOccurrenceFactors z y rs bs).prod =
      normalizedOccurrenceFactor z y (rs[i]'(by simpa only [hlen] using hi)) (bs[i]'hi) *
        (normalizedOccurrenceFactors z y (rs.eraseIdx i) (bs.eraseIdx i)).prod := by
  let fs := normalizedOccurrenceFactors z y rs bs
  have hf : i<fs.length := by simpa [fs,normalizedOccurrenceFactors,hlen] using hi
  have hget : fs[i]'hf = normalizedOccurrenceFactor z y
      (rs[i]'(by simpa only [hlen] using hi)) (bs[i]'hi) := by
    simp only [fs,normalizedOccurrenceFactors,List.getElem_zipWith]
  rw [← List.CommMonoid.mul_prod_eraseIdx hf,hget]
  congr 1
  exact congrArg List.prod (normalizedOccurrenceFactors_eraseIdx z y rs bs i)

theorem Row.full_product_eq_selected_complement (s : Row K b kappa width zeta) :
    s.fullLeft*s.fullRight=s.selected*s.complement := by
  by_cases hl : s.i.val < s.pair.1.length
  · have hg : s.group=0 := if_pos hl
    have hr : s.role=(roles (s.order 0).val)[s.i.val]'(by
      simpa only [(Row.left_length s)] using hl) := by
      unfold Row.role
      exact List.getElem_append_left (by simpa only [(Row.left_length s)] using hl)
    have hb : s.pair.1[s.i.val]'hl=.dyadic s.k := by
      have h := s.dyadic
      rwa [List.getElem_append_left hl] at h
    unfold Row.fullLeft Row.fullRight Row.selected Row.complement Row.leftFactors Row.rightFactors
    rw [hg,hr,normalized_split _ _ _ _ (Row.left_length s) _ hl,hb,mellinTwist_mul]
    simp only [Row.leftRoles,Row.leftBlocks,Row.rightRoles,Row.rightBlocks,if_pos hl]
    ring
  · have hl' := Nat.le_of_not_gt hl
    have hi : s.i.val-s.pair.1.length<s.pair.2.length := by
      have h : s.i.val < s.pair.1.length+s.pair.2.length := by
        simpa only [List.length_append] using s.i.isLt
      omega
    have hg : s.group=1 := if_neg hl
    have hr : s.role=(roles (s.order 1).val)[s.i.val-s.pair.1.length]'(by
      simpa only [(Row.right_length s)] using hi) := by
      unfold Row.role
      have h : (roles (s.order 0).val).length ≤ s.i.val := by
        simpa only [(Row.left_length s)] using hl'
      simpa only [(Row.left_length s)] using
        (List.getElem_append_right (as:=roles (s.order 0).val)
          (bs:=roles (s.order 1).val) h (h₂:=by
            have he : (roles (s.order 0).val ++ roles (s.order 1).val).length =
                (s.pair.1++s.pair.2).length := by simp only [List.length_append,(Row.left_length s),(Row.right_length s)]
            exact s.i.isLt.trans_le he.ge))
    have hb : s.pair.2[s.i.val-s.pair.1.length]'hi=.dyadic s.k := by
      have h := s.dyadic
      rwa [List.getElem_append_right hl'] at h
    unfold Row.fullLeft Row.fullRight Row.selected Row.complement Row.leftFactors Row.rightFactors
    rw [hg,hr,normalized_split _ _ _ _ (Row.right_length s) _ hi,hb,mellinTwist_mul]
    simp only [Row.leftRoles,Row.leftBlocks,Row.rightRoles,Row.rightBlocks,if_neg hl,
      List.eraseIdx_of_length_le hl',List.eraseIdx_of_length_le ((Row.left_length s).symm ▸ hl')]
    ring

/-- Only owners with an original-slot assignment are retained; this is
not a choice based on the signed discrepancy or on any modulus. -/
def Row.ownerBank (s : Row K b kappa width zeta) : Finset Block :=
  (complementaryBlockBank ((((s.pair.1++s.pair.2).eraseIdx s.i.val).map lower).prod)
    ((s.pair.1++s.pair.2).eraseIdx s.i.val).length).filter
      (fun C => ∃ ps : List ℕ,
        List.Forall₂ Owns ((s.pair.1++s.pair.2).eraseIdx s.i.val) ps ∧ Owns C ps.prod)

theorem Row.ownerBank_card (s : Row K b kappa width zeta) : s.ownerBank.card≤13 := by
  have h₀ := (blockWords_spec s.N _ s.pair.1 (mem_product.mp s.bank).1).1
  have h₁ := (blockWords_spec s.N _ s.pair.2 (mem_product.mp s.bank).2).1
  have ho₀ := (s.order 0).isLt
  have ho₁ := (s.order 1).isLt
  have hlen : ((s.pair.1++s.pair.2).eraseIdx s.i.val).length≤11 := by
    rw [List.length_eraseIdx_of_lt s.i.isLt,List.length_append]
    omega
  exact (card_filter_le _ _).trans ((complementaryBlockBank_card_le _ _).trans (by omega))

private theorem Row.complement_witness (s : Row K b kappa width zeta) (m : ℕ)
    (hm : s.complement m≠0) :
    ∃ ps : List ℕ, List.Forall₂ Owns ((s.pair.1++s.pair.2).eraseIdx s.i.val) ps ∧ ps.prod=m := by
  obtain ⟨ps,hps,hprod⟩ := mixedComplement_nonzero_owned_word
    (chartRoughness K s.j) (s.y 0) (s.y 1) (s.eta 0) (s.eta 1)
    s.leftRoles s.rightRoles s.leftBlocks s.rightBlocks
    (Row.left_complement_length s) (Row.right_complement_length s) m hm
  exact ⟨ps,s.complement_blocks_eq ▸ hps,hprod⟩

theorem Row.complement_owner_mem (s : Row K b kappa width zeta) (m : ℕ)
    (hm : s.complement m≠0) : P5Z.HBRightClosedDyadicRoles.owner m∈s.ownerBank := by
  obtain ⟨ps,hps,hprod⟩ := s.complement_witness m hm
  have hpos : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by simp [h]))
  apply mem_filter.mpr
  refine ⟨?_,ps,hps,?_⟩
  · rw [←hprod]
    exact owner_mem_complementaryBlockBank_of_owns hps
  · rw [hprod]
    exact P5Z.HBRightClosedDyadicRoles.owner_owns hpos

def Row.ownerAtom (s : Row K b kappa width zeta) (C : Block) : MediumAtom :=
  attachRole (attachMediumOwner s.seed s.N C (s.eta 0) (s.eta 1)
    s.leftFactors.prod s.rightFactors.prod)
    K s.k s.j (s.y s.group) (s.eta s.group) s.role

theorem Row.ownerAtom_in_family (s : Row K b kappa width zeta) {C : Block}
    (hC : C∈s.ownerBank) :
    ∃ t : Row K b kappa width zeta, t.N=s.N ∧ t.atom=s.ownerAtom C := by
  obtain ⟨ps,hps,hown⟩ := (mem_filter.mp hC).2
  let t : Row K b kappa width zeta :=
    {s with owner := C, ps := ps, owns := hps, owner_owns := hown}
  exact ⟨t,rfl,rfl⟩

private theorem Row.selected_gate (s : Row K b kappa width zeta) (C : Block) (n : ℕ)
    (hU : (1:ℝ)<((2^s.k:ℕ):ℝ)) :
    s.selected n=if n∈(s.ownerAtom C).alphaCarrier then (s.ownerAtom C).alpha n else 0 :=
  normalizedOccurrenceFactor_mul_mellin_eq_attachRole_alpha _ K s.k n s.j
    (s.y s.group) (s.eta s.group) s.role hU

private theorem Row.ownerAtom_beta_eq (s : Row K b kappa width zeta) (C : Block) (m : ℕ) :
    (s.ownerAtom C).beta m=ownedCoefficient C s.complement m := rfl

private theorem Row.mediumMass_eq_divisorSum (s : Row K b kappa width zeta) (C : Block) (m : ℕ)
    (hU : (1:ℝ)<((2^s.k:ℕ):ℝ)) :
    mediumProductMass (s.ownerAtom C) m =
      ∑ d∈m.divisorsAntidiagonal, s.selected d.1 * ownedCoefficient C s.complement d.2 := by
  let D := s.ownerAtom C
  let S := (D.alphaCarrier ×ˢ D.betaCarrier).filter (fun p => p.1*p.2=m)
  have hD : S⊆m.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hp,hprod⟩ := mem_filter.mp hp
    obtain ⟨hn,hm⟩ := mem_product.mp hp
    have hn' : 0 < p.1 := by
      change p.1∈(s.ownerAtom C).alphaCarrier at hn
      rw [Row.ownerAtom,attachRole_alphaCarrier] at hn
      exact (Nat.zero_le _).trans_lt (mem_roleCarrier.mp hn).1.1
    have hm' : 0 < p.2 := by
      have hV : (D.V:ℝ)=(lower C:ℝ) := rfl
      have h := (mem_Icc.mp hm).1
      change Nat.ceil D.V≤p.2 at h
      rw [hV,Nat.ceil_natCast] at h
      exact (lower_pos C).trans_le h
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hprod,by rw [←hprod]; exact (Nat.mul_pos hn' hm').ne'⟩
  have hTerm (p : ℕ×ℕ) (hp : p∈S) :
      D.alpha p.1*D.beta p.2=s.selected p.1*ownedCoefficient C s.complement p.2 := by
    have hn := (mem_product.mp (mem_filter.mp hp).1).1
    rw [s.selected_gate C p.1 hU,if_pos hn,s.ownerAtom_beta_eq]
  change finiteProductMass (D.alphaCarrier×ˢD.betaCarrier) (fun p => p.1*p.2)
    (fun p => D.alpha p.1*D.beta p.2) m=_
  unfold finiteProductMass
  rw [←sum_filter]
  calc
    _ = ∑ p∈S, s.selected p.1*ownedCoefficient C s.complement p.2 := sum_congr rfl hTerm
    _ = _ := by
      apply sum_subset hD
      intro p hp hnot
      by_contra hn
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
      have hα : p.1∈D.alphaCarrier := by
        by_contra h
        exact ha (by rw [s.selected_gate C p.1 hU,if_neg h])
      have hOwn : Owns C p.2 := by
        by_contra h
        exact hb (if_neg h)
      have hβ : p.2∈D.betaCarrier :=
        owns_mem_attachMediumOwner_betaCarrier s.seed s.N C (s.eta 0) (s.eta 1)
          s.leftFactors.prod s.rightFactors.prod hOwn
      exact hnot (mem_filter.mpr ⟨mem_product.mpr ⟨hα,hβ⟩,(Nat.mem_divisorsAntidiagonal.mp hp).1⟩)

/-- Exact finite sum of the selected medium atom masses. -/
theorem Row.sum_ownerAtom_mass (s : Row K b kappa width zeta) (m : ℕ)
    (hU : (1:ℝ)<((2^s.k:ℕ):ℝ)) :
    (s.fullLeft*s.fullRight) m=∑ C∈s.ownerBank, mediumProductMass (s.ownerAtom C) m := by
  rw [s.full_product_eq_selected_complement,ArithmeticFunction.mul_apply]
  simp_rw [s.mediumMass_eq_divisorSum _ _ hU]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [←mul_sum,sum_ownedCoefficient_eq _ _ _ (s.complement_owner_mem p.2)]

private theorem Row.groupProduct_support (s : Row K b kappa width zeta)
    (hCaps : ∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod≤ s.N ∧ p₁.prod≤ s.N)
    (u v : ℕ) (h : s.fullLeft u*s.fullRight v≠0) :
    u≤ s.N ∧ v≤ s.N := by
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
  obtain ⟨p₀,hp₀,he₀⟩ := normalizedOccurrenceFactors_nonzero_owned_word
    (chartRoughness K s.j) (s.y 0) (roles (s.order 0).val) s.pair.1 (Row.left_length s) u (mul_ne_zero_iff.mp hu).1
  obtain ⟨p₁,hp₁,he₁⟩ := normalizedOccurrenceFactors_nonzero_owned_word
    (chartRoughness K s.j) (s.y 1) (roles (s.order 1).val) s.pair.2 (Row.right_length s) v (mul_ne_zero_iff.mp hv).1
  simpa only [he₀,he₁] using hCaps p₀ p₁ hp₀ hp₁

private theorem Row.weight_eq_full (s : Row K b kappa width zeta) (t : Fin 2 → Fin (s.N+1))
    (ht : ∀ i, 0 < (t i).val) :
    blockPairArithmeticWeight K s.N s.j s.order s.pair t * modePhase s.j t s.xi =
      s.modeScalar*(s.fullLeft (t 0).val*s.fullRight (t 1).val) := by
  unfold blockPairArithmeticWeight Row.modeScalar Row.fullLeft Row.fullRight
  dsimp only
  rw [blockCoefficient_eq_occurrenceProduct _ _ _ _ _ ((Row.left_length s).symm.trans (roles_length _)),
    blockCoefficient_eq_occurrenceProduct _ _ _ _ _ ((Row.right_length s).symm.trans (roles_length _))]
  -- roles_length is definitional at the two original words
  rw [occurrenceFactors_prod_apply_eq_scalar_mul,occurrenceFactors_prod_apply_eq_scalar_mul,
    modePhase_eq_center_mul_mellin _ _ ht]
  simp only [mellinTwist_apply,Row.eta,Row.y]
  ring

private theorem Row.weight_zero_of_zero_product (s : Row K b kappa width zeta)
    (t : Fin 2 → Fin (s.N+1)) (ht : labelledProduct t=0) :
    blockPairArithmeticWeight K s.N s.j s.order s.pair t=0 := by
  rw [labelledProduct,Fin.prod_univ_two,mul_eq_zero] at ht
  unfold blockPairArithmeticWeight
  dsimp only
  rcases ht with h|h
  · rw [blockCoefficient_eq_occurrenceProduct _ _ _ _ _ ((Row.left_length s).symm.trans (roles_length _)),h]
    simp
  · rw [blockCoefficient_eq_occurrenceProduct _ _ _ _ _ ((Row.right_length s).symm.trans (roles_length _)),h]
    simp

/-- The original bounded labelled product fibre is exactly the full
mixed normalized convolution, with the original scalar restored. -/
theorem Row.modeBlockMass_eq_full_product (s : Row K b kappa width zeta)
    (hCaps : ∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod≤ s.N ∧ p₁.prod≤ s.N)
    (m : ℕ) :
    modeBlockMass K s.N s.j s.order s.pair s.xi m =
      s.modeScalar*((s.fullLeft*s.fullRight) m) := by
  by_cases hm : m=0
  · subst m
    rw [ArithmeticFunction.map_zero,mul_zero]
    unfold modeBlockMass finiteProductMass
    apply sum_eq_zero
    intro t _
    split_ifs with h
    · change blockPairArithmeticWeight K s.N s.j s.order s.pair t * modePhase s.j t s.xi = 0
      rw [s.weight_zero_of_zero_product t h,zero_mul]
    · rfl
  let S := (univ : Finset (Fin 2 → Fin (s.N+1))).filter (fun t => labelledProduct t=m)
  let T := m.divisorsAntidiagonal.filter (fun p => p.1≤ s.N ∧ p.2≤ s.N)
  let f (p : ℕ×ℕ) := s.fullLeft p.1*s.fullRight p.2
  have hsum : (∑ t∈S, blockPairArithmeticWeight K s.N s.j s.order s.pair t*modePhase s.j t s.xi) =
      ∑ p∈T, s.modeScalar*f p := by
    apply sum_bij (fun t _ => ((t 0).val,(t 1).val))
    · intro t ht
      have hp := (mem_filter.mp ht).2
      rw [labelledProduct,Fin.prod_univ_two] at hp
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hp,hm⟩,
        Nat.le_of_lt_succ (t 0).isLt,Nat.le_of_lt_succ (t 1).isLt⟩
    · intro t ht u hu he
      funext i
      fin_cases i
      · exact Fin.ext (congrArg Prod.fst he)
      · exact Fin.ext (congrArg Prod.snd he)
    · intro p hp
      obtain ⟨hprod,hcap⟩ := mem_filter.mp hp
      let t : Fin 2 → Fin (s.N+1) := ![⟨p.1,Nat.lt_succ_of_le hcap.1⟩,⟨p.2,Nat.lt_succ_of_le hcap.2⟩]
      refine ⟨t,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      rw [labelledProduct,Fin.prod_univ_two]
      exact (Nat.mem_divisorsAntidiagonal.mp hprod).1
    · intro t ht
      have hprod := (mem_filter.mp ht).2
      rw [labelledProduct,Fin.prod_univ_two] at hprod
      apply s.weight_eq_full
      have h0 : 0 < (t 0).val := Nat.pos_of_ne_zero (fun hz => hm (by rw [←hprod,hz,zero_mul]))
      have h1 : 0 < (t 1).val := Nat.pos_of_ne_zero (fun hz => hm (by rw [←hprod,hz,mul_zero]))
      intro i
      fin_cases i
      · exact h0
      · exact h1
  have hT : ∑ p∈T, f p=∑ p∈m.divisorsAntidiagonal,f p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hnot
    by_contra hn
    exact hnot (mem_filter.mpr ⟨hp,s.groupProduct_support hCaps _ _ hn⟩)
  unfold modeBlockMass finiteProductMass
  rw [←sum_filter]
  change (∑ t∈S, _) = _
  rw [hsum,←mul_sum,hT,ArithmeticFunction.mul_apply]

/-- The original complete widened product cap also holds for the
selected/owned medium atom. -/
private theorem Row.atom_product_mem_widened (s : Row K b kappa width zeta)
    (hN : 2≤ s.N) (hwidth : 0<width) (C : Block)
    (n m : ℕ) (hn : n∈(s.ownerAtom C).alphaCarrier)
    (_hm : m∈(s.ownerAtom C).betaCarrier)
    (hne : (s.ownerAtom C).alpha n*(s.ownerAtom C).beta m≠0) :
    n*m∈widenedCarrier width s.N := by
  have hβ := (mul_ne_zero_iff.mp hne).2
  rw [s.ownerAtom_beta_eq] at hβ
  have hc : s.complement m≠0 := by
    intro hz
    exact hβ (by simp [ownedCoefficient,hz])
  obtain ⟨ps,hps,hprod⟩ := s.complement_witness m hc
  have hOwn : Owns ((s.pair.1++s.pair.2)[s.i.val]'s.i.isLt) n := by
    rw [s.dyadic]
    rw [Row.ownerAtom,attachRole_alphaCarrier] at hn
    exact (mem_roleCarrier.mp hn).1
  obtain ⟨hnlo,hnhi⟩ := owns_bounds hOwn
  obtain ⟨hmlo,hmhi⟩ := owns_product_window hps
  let D := rawProduct (s.pair.1++s.pair.2)
  let E := rawProduct ((s.pair.1++s.pair.2).eraseIdx s.i.val)
  let U : ℝ := lower ((s.pair.1++s.pair.2)[s.i.val]'s.i.isLt)
  have hlen : ((s.pair.1++s.pair.2).eraseIdx s.i.val).length≤11 := by
    have h₀ := (blockWords_spec s.N _ s.pair.1 (mem_product.mp s.bank).1).1
    have h₁ := (blockWords_spec s.N _ s.pair.2 (mem_product.mp s.bank).2).1
    have ho₀ := (s.order 0).isLt
    have ho₁ := (s.order 1).isLt
    rw [List.length_eraseIdx_of_lt s.i.isLt,List.length_append]
    omega
  have hmb : (m:ℝ)≤2048*E := by
    have hp : (2:ℕ)^((s.pair.1++s.pair.2).eraseIdx s.i.val).length ≤ 2048 :=
      (Nat.pow_le_pow_right (by norm_num) hlen).trans (by norm_num)
    have hh := hmhi.trans (Nat.mul_le_mul_right _ hp)
    rw [hprod] at hh
    dsimp [E,rawProduct]
    exact_mod_cast hh
  have hnb : (n:ℝ)≤2*U := by dsimp [U]; exact_mod_cast hnhi
  have hUE : U*E=D := lower_mul_rawProduct_erase _ s.i
  obtain ⟨hChart,hArith⟩ := weighted_nonzero_parts s.occupied
  obtain ⟨hr₀,hr₁⟩ := arithmetic_nonzero_rows hArith
  have hz := chartRoughness_nonneg K s.j
  have hD0 := (actual_block_product_window hz hr₀).2.1
  have hD1 := (actual_block_product_window hz hr₁).2.1
  have hD : D≤((s.witness 0).val:ℝ)*((s.witness 1).val:ℝ) := by
    change rawProduct (s.pair.1++s.pair.2)≤_
    rw [rawProduct_append_eq]
    unfold rawProduct
    gcongr
  have hCap := (chartWeight_ne_zero_geometry hN hwidth hChart).2.2.le
  change ((s.witness 0).val:ℝ)*((s.witness 1).val:ℝ)≤Real.exp width*(s.N:ℝ) at hCap
  have hprodBound : ((n*m:ℕ):ℝ)≤4096*(Real.exp width*(s.N:ℝ)) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (2*U)*(2048*E) := mul_le_mul hnb hmb (Nat.cast_nonneg _) (by positivity)
      _ = 4096*D := by rw [←hUE]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD.trans hCap) (by norm_num)
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h => hc (by simp [h]))
  unfold widenedCarrier
  exact mem_Icc.mpr ⟨Nat.mul_pos ((lower_pos _).trans_le hnlo) hmpos,
    by exact_mod_cast hprodBound.trans (Nat.le_ceil _)⟩

/-- Exact F040 consumer identity on the original signed modulus sum.
Only the arithmetic carrier is decomposed; Q and rho are unchanged. -/
theorem Row.mode_error_eq_sum_medium_discrepancies
    (s : Row K b kappa width zeta) (hN : 2≤ s.N) (hwidth : 0<width)
    (hU : (1:ℝ)<((2^s.k:ℕ):ℝ))
    (hCaps : ∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod≤ s.N ∧ p₁.prod≤ s.N)
    (Q : Finset ℕ) (rho : ℕ→ℂ) :
    finiteProductSignedError (widenedCarrier width s.N) Q s.N rho
      (modeBlockMass K s.N s.j s.order s.pair s.xi) =
        s.modeScalar * ∑ C∈s.ownerBank, ∑ q∈Q, rho q*(s.ownerAtom C).discrepancy q := by
  let B := widenedCarrier width s.N
  have hMass (m : ℕ) : modeBlockMass K s.N s.j s.order s.pair s.xi m =
      s.modeScalar * ∑ C∈s.ownerBank, mediumProductMass (s.ownerAtom C) m := by
    rw [s.modeBlockMass_eq_full_product hCaps,s.sum_ownerAtom_mass _ hU]
  have hAtom (C : Block) : finiteProductSignedError B Q s.N rho (mediumProductMass (s.ownerAtom C)) =
      ∑ q∈Q, rho q*(s.ownerAtom C).discrepancy q :=
    finiteProductSignedError_mediumProductMass _ _ _ _ _ rfl
      (fun n hn m hm hne => s.atom_product_mem_widened hN hwidth C n m hn hm hne)
  simp_rw [←hAtom]
  let W (q m : ℕ) (C : Block) := s.modeScalar *
    (rho q*(mediumProductMass (s.ownerAtom C) m*finiteProductKernel q s.N m))
  change (∑ q∈Q, rho q*∑ m∈B,
    modeBlockMass K s.N s.j s.order s.pair s.xi m * finiteProductKernel q s.N m) =
      s.modeScalar*∑ C∈s.ownerBank, ∑ q∈Q, rho q*∑ m∈B,
        mediumProductMass (s.ownerAtom C) m * finiteProductKernel q s.N m
  calc
    _ = ∑ q∈Q, ∑ m∈B, ∑ C∈s.ownerBank, W q m C := by
      simp only [hMass,mul_sum,sum_mul,W]
      refine sum_congr rfl fun q _ => sum_congr rfl fun m _ => sum_congr rfl fun C _ => ?_
      ring
    _ = ∑ q∈Q, ∑ C∈s.ownerBank, ∑ m∈B, W q m C :=
      sum_congr rfl fun q _ => sum_comm
    _ = ∑ C∈s.ownerBank, ∑ q∈Q, ∑ m∈B, W q m C := sum_comm
    _ = _ := by simp only [W,mul_sum]

/-- Erasing the selected original occurrence preserves its owned
assignment, including repeated equal block labels. -/
private theorem erase_owned_assignment {bs : List Block} {ps : List ℕ}
    (h : List.Forall₂ Owns bs ps) (i : ℕ) :
    List.Forall₂ Owns (bs.eraseIdx i) (ps.eraseIdx i) := by
  induction h generalizing i with
  | nil => simp
  | cons hhead htail ih =>
    cases i with
    | zero => exact htail
    | succ i => exact List.Forall₂.cons hhead (ih i)

/-- F040 for every occupied actual medium row, with no supplied row,
group cap, medium coefficient, or choice of a complementary owner.
The output atom family is covered by the existing uniform SW theorem. -/
theorem eventually_occupied_medium_mode_error_eq_atom_sum
    (K : ℕ) {b kappa width alpha a zeta : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hzeta : 0 < zeta)
    (hshort : 18*zeta < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-alpha) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N+1)),
      pair∈blockPairBank N order →
      blockPairWeight K b kappa width N j order pair t≠0 →
      ∀ n : ℕ, firstMedium (originalLower (completeChartScale j) zeta)
        (originalUpper (completeChartScale j) zeta) (pair.1++pair.2)=some n →
      ∀ (xi : EuclideanSpace ℝ (Fin 2)), ‖xi‖≤1+Real.log (N:ℝ) →
      ∀ seed : MediumAtom,
      ∃ s : Row K b kappa width zeta,
        s.N=N ∧ s.j=j ∧ s.order=order ∧ s.pair=pair ∧ s.xi=xi ∧
        s.seed=seed ∧ s.i.val=n ∧ s.ownerBank.card≤13 ∧
        ∀ (Q : Finset ℕ) (rho : ℕ→ℂ),
          finiteProductSignedError (widenedCarrier width N) Q N rho
            (modeBlockMass K N j order pair xi) =
            s.modeScalar * ∑ C∈s.ownerBank, ∑ q∈Q, rho q*(s.ownerAtom C).discrepancy q := by
  have ha : 0<a := by linarith only [hzeta,hshort]
  have hgapA : 2*width ≤ P4BOuterRampRoughness.baseline b kappa-a := by
    linarith only [hgap,hgapExponent]
  filter_upwards [eventually_owned_group_products_le_target K hb hwidth ha hgapA,
    eventually_actual_smooth_chart_noMedium_reserves hb hwidth hzeta hshort hgapExponent hgap,
    eventually_ge_atTop (2:ℕ)] with N hCap hRes hN
  intro j order pair t hBank hOcc n hFirst xi hXi seed
  obtain ⟨hChart,hArith⟩ := weighted_nonzero_parts hOcc
  obtain ⟨hR₀,hR₁⟩ := arithmetic_nonzero_rows hArith
  have hz := chartRoughness_nonneg K j
  have hX0 : 0≤completeChartScale j := by unfold completeChartScale; positivity
  have hX1 : 1<completeChartScale j := by
    have hGrowth := (hRes j t hChart).2.2
    by_contra! hX
    have h := Real.rpow_le_rpow hX0 hX (by positivity : 0≤3*zeta/4)
    rw [Real.one_rpow] at h
    linarith only [hGrowth,h]
  have hA : 1<originalLower (completeChartScale j) zeta :=
    Real.one_lt_rpow hX1 (by positivity)
  obtain ⟨hi,hMed,_⟩ := firstMedium_some hFirst
  let i : Fin (pair.1++pair.2).length := ⟨n,hi⟩
  obtain ⟨k,hk,hU⟩ := medium_is_nontrivial_dyadic hA hMed
  obtain ⟨p₀,_,_,hp₀,_,_⟩ := active_coefficient_tuple hz hR₀
  obtain ⟨p₁,_,_,hp₁,_,_⟩ := active_coefficient_tuple hz hR₁
  let ps := (p₀++p₁).eraseIdx n
  have hOwn : List.Forall₂ Owns ((pair.1++pair.2).eraseIdx i.val) ps :=
    erase_owned_assignment (List.rel_append hp₀ hp₁) n
  have hp : 0<ps.prod := by
    have hRaw : 0<(((pair.1++pair.2).eraseIdx i.val).map lower).prod := by
      apply List.prod_pos
      intro d hd
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
      exact lower_pos c
    exact hRaw.trans_le (owns_product_window hOwn).1
  let s : Row K b kappa width zeta :=
    { N := N, j := j, order := order, pair := pair, bank := hBank,
      witness := t, occupied := hOcc, i := i, first := hFirst, k := k, dyadic := hk,
      owner := P5Z.HBRightClosedDyadicRoles.owner ps.prod, ps := ps, owns := hOwn,
      owner_owns := P5Z.HBRightClosedDyadicRoles.owner_owns hp, xi := xi, retained := hXi, seed := seed }
  refine ⟨s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,s.ownerBank_card,?_⟩
  intro Q rho
  exact s.mode_error_eq_sum_medium_discrepancies hN hwidth hU
    (hCap j order pair t hOcc) Q rho

end
end ImbalancedChen.P3BActualMediumFamily
