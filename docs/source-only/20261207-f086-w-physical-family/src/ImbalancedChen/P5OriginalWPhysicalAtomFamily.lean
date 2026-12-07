import ImbalancedChen.P5OriginalWPhysicalAtomNormalization
import ImbalancedChen.P5PresievedRoughGateMeshReserve

/-!
F086: exact original rough mesh ownership at one fixed rank. The original
retained rough integers are partitioned by their literal half-open label
words, using the same product images as the accepted fixed-atom consumer.
Crossing outer cells remain present and their original retained selector
is kept. This does not assert a rank-uniform W trace or a PP estimate.
-/

namespace ImbalancedChen.P5Z.OriginalWPhysicalAtomFamily

noncomputable section
open Classical
open scoped BigOperators
open OriginalOrdinaryCommonBetaModel OriginalPresievedRoughPrimeSlots
open PresievedFineLabelPrimeBoxes PresievedRoughGateMeshReserve
open JointPresievedSlotAffineRealization

/-- The actual rough product image of one original half-open mesh word. -/
def meshRoughProducts (N cap r mesh : ℕ) (rho zeta : ℝ)
    (J : Fin r → Fin (mesh + 1)) : Finset ℕ :=
  (actualPrimeSlotBox
    (fun k : ℕ => finePrimeSet N cap ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta)
      (logPrimeMeshPoint rho zeta mesh k)
      (logPrimeMeshPoint rho zeta mesh (k + 1)))
    (List.ofFn (fun i => (J i).val))).image List.prod

private theorem meshRoughProducts_rank {N cap r mesh d : ℕ} {rho zeta : ℝ}
    (J : Fin r → Fin (mesh + 1))
    (hd : d ∈ meshRoughProducts N cap r mesh rho zeta J)
    (hsf : Squarefree d) : d.primeFactors.card = r := by
  unfold meshRoughProducts at hd
  obtain ⟨ps, hps, hprod⟩ := Finset.mem_image.mp hd
  have hp := actualPrimeSlotBox_prime
    (fun k : ℕ => finePrimeSet N cap ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta)
      (logPrimeMeshPoint rho zeta mesh k)
      (logPrimeMeshPoint rho zeta mesh (k + 1)))
    (List.ofFn (fun i => (J i).val))
    (fun _ _ _ h => finePrimeSet_prime h) ps hps
  have hperm := Nat.primeFactorsList_unique hprod hp
  calc
    d.primeFactors.card = d.primeFactorsList.length := by
      rw [← Nat.toFinset_factors]
      exact List.toFinset_card_of_nodup hsf.nodup_primeFactorsList
    _ = ps.length := hperm.length_eq.symm
    _ = r := by simpa using actualPrimeSlotBox_length _ _ ps hps

/-- Distinct original outer-cell words cannot contain the same complete
rough product. The proof uses only a local label lookup and prime-factor
permutation; no new Cartesian-fibre counting identity is introduced. -/
private theorem meshRoughProducts_unique {N cap r mesh d : ℕ}
    {rho zeta ell : ℝ} (hN : 1 < N) (hcut : rho ≤ zeta)
    {J K : Fin r → Fin (mesh + 1)}
    (hJ : J ∈ outerCells r rho zeta ell mesh)
    (hK : K ∈ outerCells r rho zeta ell mesh)
    (hdJ : d ∈ meshRoughProducts N cap r mesh rho zeta J)
    (hdK : d ∈ meshRoughProducts N cap r mesh rho zeta K) : J = K := by
  let B := fun k : ℕ => finePrimeSet N cap ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta)
    (logPrimeMeshPoint rho zeta mesh k)
    (logPrimeMeshPoint rho zeta mesh (k + 1))
  have hdis (i j : Fin (mesh + 1)) (hij : i ≠ j) :
      Disjoint (B i.val) (B j.val) := by
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hval with h | h
    · exact finePrimeSet_disjoint hN _ _ _ _ _ _
        (logPrimeMeshPoint_mono hcut mesh (Nat.succ_le_of_lt h))
    · exact (finePrimeSet_disjoint hN _ _ _ _ _ _
        (logPrimeMeshPoint_mono hcut mesh (Nat.succ_le_of_lt h))).symm
  let owner (p : ℕ) : Fin (mesh + 1) :=
    if h : ∃ i : Fin (mesh + 1), p ∈ B i.val then Classical.choose h else 0
  have howner {p : ℕ} {i : Fin (mesh + 1)} (hp : p ∈ B i.val) : owner p = i := by
    have hex : ∃ j : Fin (mesh + 1), p ∈ B j.val := ⟨i, hp⟩
    have hc : p ∈ B (Classical.choose hex).val := Classical.choose_spec hex
    dsimp only [owner]
    rw [dif_pos hex]
    by_contra hne
    exact (Finset.disjoint_left.mp (hdis _ _ hne)) hc hp
  have hmap (T : Fin r → Fin (mesh + 1)) (qs : List ℕ)
      (hqs : qs ∈ actualPrimeSlotBox B (List.ofFn (fun i => (T i).val))) :
      qs.map owner = List.ofFn T := by
    revert hqs
    induction qs using List.ofFnRec with
    | h k q =>
      intro hqs
      have hk : k = r := by simpa using actualPrimeSlotBox_length _ _ (List.ofFn q) hqs
      subst k
      have hmem := (mem_primeSlotBox_ofFn B (fun i => (T i).val) q).mp hqs
      rw [List.map_ofFn]
      congr 1
      funext i
      exact howner (hmem i)
  have hanti (T : Fin r → Fin (mesh + 1))
      (hT : T ∈ outerCells r rho zeta ell mesh) : Antitone T := by
    obtain ⟨v, hv, hvr⟩ := (Finset.mem_filter.mp hT).2
    have hvanti := ((roughRegion_dictionary ell v).mp hvr).2
    intro i j hij
    rcases lt_or_eq_of_le hij with hij | rfl
    · apply le_of_not_gt
      intro hbad
      have hsep : logPrimeMeshHi rho zeta mesh T i ≤
          logPrimeMeshLo rho zeta mesh T j :=
        logPrimeMeshPoint_mono hcut mesh
          (show (T i).val + 1 ≤ (T j).val from hbad)
      have hvi := mem_logPrimeMeshCell.mp hv i
      have hvj := mem_logPrimeMeshCell.mp hv j
      have hlt : v i < v j := hvi.2.trans_le (hsep.trans hvj.1)
      exact (not_lt_of_ge (hvanti hij).le) hlt
    · exact le_rfl
  change d ∈ (actualPrimeSlotBox B (List.ofFn (fun i => (J i).val))).image List.prod at hdJ
  change d ∈ (actualPrimeSlotBox B (List.ofFn (fun i => (K i).val))).image List.prod at hdK
  obtain ⟨ps, hps, hp⟩ := Finset.mem_image.mp hdJ
  obtain ⟨qs, hqs, hq⟩ := Finset.mem_image.mp hdK
  have hpprime := actualPrimeSlotBox_prime B _
    (fun _ _ _ h => finePrimeSet_prime h) ps hps
  have hqprime := actualPrimeSlotBox_prime B _
    (fun _ _ _ h => finePrimeSet_prime h) qs hqs
  have hprod : ps.prod = qs.prod := hp.trans hq.symm
  have hperm := (Nat.primeFactorsList_unique hprod hpprime).trans
    (Nat.primeFactorsList_unique (rfl : qs.prod = qs.prod) hqprime).symm
  have hlabels : (List.ofFn J).Perm (List.ofFn K) := by
    simpa only [hmap J ps hps, hmap K qs hqs] using hperm.map owner
  have hJsorted : (List.ofFn J).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr (fun _ _ hij => hanti J hJ hij.le)
  have hKsorted : (List.ofFn K).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr (fun _ _ hij => hanti K hK hij.le)
  have heq : List.ofFn J = List.ofFn K :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hba hab)
      hJsorted hKsorted hlabels
  funext i
  have hi := congrArg (fun xs : List (Fin (mesh + 1)) => xs[i.val]?) heq
  simpa using hi

/-- Every retained rough integer of this rank belongs to exactly one
original outer mesh cell's actual fine-prime product image. The canonical
prime vector supplies the original region and literal half-open box. -/
theorem retained_mesh_ownership {N cap r d : ℕ} (mesh : ℕ)
    (rho zeta ell : ℝ) (hN : 1 < N) (hcut : rho ≤ zeta)
    (hL : 1 < (N : ℝ) ^ ell)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd ((N : ℝ) ^ ell)) N cap
      ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta))
    (hr : d.primeFactors.card = r) :
    ∃! J : Fin r → Fin (mesh + 1),
      J ∈ outerCells r rho zeta ell mesh ∧
        d ∈ meshRoughProducts N cap r mesh rho zeta J := by
  let w := (N : ℝ) ^ rho
  let Z := (N : ℝ) ^ zeta
  let ps := canonicalSlots N cap w Z d
  have hlen : ps.length = r := (canonicalSlots_length hd).trans hr
  suffices ∃! J : Fin ps.length → Fin (mesh + 1),
      J ∈ outerCells ps.length rho zeta ell mesh ∧
        d ∈ meshRoughProducts N cap ps.length mesh rho zeta J by
    cases hlen
    exact this
  have hdata (i : Fin ps.length) :
      Nat.Prime (slotVector ps i) ∧ ¬slotVector ps i ∣ N ∧
        w ≤ (slotVector ps i : ℝ) ∧ (slotVector ps i : ℝ) < Z :=
    canonicalSlots_prime_data (N := N) (cap := cap) (d := d) (w := w) (Z := Z)
      (show slotVector ps i ∈ canonicalSlots N cap w Z d from List.getElem_mem i.isLt)
  have hpos : ∀ i, 0 < slotVector ps i := fun i => (hdata i).1.pos
  have hrough (i : Fin ps.length) : slotVector ps i ∈ roughPrimeFinset N cap w Z := by
    have hu : slotVector ps i ∈ roughPrimeUniverse N cap w Z :=
      (List.mem_filter.mp
        (show slotVector ps i ∈ canonicalSlots N cap w Z d from List.getElem_mem i.isLt)).1
    simpa only [← roughPrimeUniverse_toFinset N cap w Z, List.mem_toFinset] using hu
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hbox : actualPrimeTupleLog N (slotVector ps) ∈
      logPrimeBox (fun _ => rho) (fun _ => zeta) := by
    apply mem_logPrimeBox.mpr
    intro i
    have hpow := actualPrimeTupleLog_rpow hN (slotVector ps) hpos i
    constructor
    · apply (Real.rpow_le_rpow_left_iff hn).mp
      simpa only [hpow] using (hdata i).2.2.1
    · apply (Real.rpow_lt_rpow_left_iff hn).mp
      simpa only [hpow] using (hdata i).2.2.2
  have hregion : actualPrimeTupleLog N (slotVector ps) ∈ roughRegion ps.length ell := by
    apply (roughRegion_dictionary ell _).mpr
    refine ⟨retained_slots_log_region hN hL hd, ?_⟩
    apply (actualPrimeTupleLog_strictAnti_iff hN (slotVector ps) hpos).mpr
    have hsorted : (List.ofFn (slotVector ps)).Pairwise (· > ·) := by
      rw [ofFn_slotVector]
      exact canonicalSlots_descending N cap w Z d
    intro i j hij
    exact List.pairwise_ofFn.mp hsorted hij
  obtain ⟨J, hJcell⟩ := exists_logPrimeMeshCell rho zeta mesh hbox
  have hJouter : J ∈ outerCells ps.length rho zeta ell mesh :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hJcell, hregion⟩
  have hJbox : List.ofFn (slotVector ps) ∈ actualPrimeSlotBox
      (fun k : ℕ => finePrimeSet N cap w Z
        (logPrimeMeshPoint rho zeta mesh k)
        (logPrimeMeshPoint rho zeta mesh (k + 1)))
      (List.ofFn (fun i => (J i).val)) := by
    apply (fine_box_log_dictionary hN cap w Z
      (fun k : ℕ => logPrimeMeshPoint rho zeta mesh k)
      (fun k : ℕ => logPrimeMeshPoint rho zeta mesh (k + 1))
      (fun i => (J i).val) (slotVector ps)).mpr
    exact ⟨hrough, hJcell⟩
  have hdJ : d ∈ meshRoughProducts N cap ps.length mesh rho zeta J := by
    unfold meshRoughProducts
    apply Finset.mem_image.mpr
    refine ⟨ps, ?_, canonicalSlots_prod hd⟩
    simpa only [ofFn_slotVector] using hJbox
  refine ⟨J, ⟨hJouter, hdJ⟩, ?_⟩
  intro K hK
  exact meshRoughProducts_unique hN hcut hK.1 hJouter hK.2 hdJ

/-- Exact fixed-rank physical family partition. Each retained rough d is
counted once; no new factorial, sign, beta choice, or support is inserted. -/
theorem retained_fixed_rank_mesh_sum (N cap r mesh : ℕ)
    (rho zeta ell : ℝ) (hN : 1 < N) (hcut : rho ≤ zeta)
    (hL : 1 < (N : ℝ) ^ ell) (F : ℕ → ℝ) :
    let rough := fixedRoughSupport (ordinaryRetainOdd ((N : ℝ) ^ ell)) N cap
      ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta)
    (∑ d ∈ rough.filter (fun d => d.primeFactors.card = r), F d) =
      ∑ J ∈ outerCells r rho zeta ell mesh,
        ∑ d ∈ rough.filter (fun d => d ∈ meshRoughProducts N cap r mesh rho zeta J), F d := by
  dsimp only
  let rough := fixedRoughSupport (ordinaryRetainOdd ((N : ℝ) ^ ell)) N cap
    ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta)
  let cells := outerCells r rho zeta ell mesh
  change (∑ d ∈ rough.filter (fun d => d.primeFactors.card = r), F d) =
    ∑ J ∈ cells,
      ∑ d ∈ rough.filter (fun d => d ∈ meshRoughProducts N cap r mesh rho zeta J), F d
  calc
    _ = ∑ d ∈ rough, if d.primeFactors.card = r then F d else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ d ∈ rough, ∑ J ∈ cells,
        if d ∈ meshRoughProducts N cap r mesh rho zeta J then F d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hr : d.primeFactors.card = r
      · rw [if_pos hr]
        obtain ⟨J, hJ, hunique⟩ :=
          retained_mesh_ownership mesh rho zeta ell hN hcut hL hd hr
        rw [Finset.sum_eq_single J]
        · rw [if_pos hJ.2]
        · intro K hK hKJ
          have hnot : d ∉ meshRoughProducts N cap r mesh rho zeta K := by
            intro hdK
            exact hKJ (hunique K ⟨hK, hdK⟩)
          exact if_neg hnot
        · intro hnot
          exact (hnot hJ.1).elim
      · rw [if_neg hr]
        symm
        apply Finset.sum_eq_zero
        intro J _
        have hnot : d ∉ meshRoughProducts N cap r mesh rho zeta J := by
          intro hdJ
          exact hr (meshRoughProducts_rank J hdJ
            (fixedRoughSupport_squarefree (ordinaryRetainOdd ((N : ℝ) ^ ell)) N cap
              ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta) hd))
        exact if_neg hnot
    _ = ∑ J ∈ cells, ∑ d ∈ rough,
        if d ∈ meshRoughProducts N cap r mesh rho zeta J then F d else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      rw [Finset.sum_filter]

end
end ImbalancedChen.P5Z.OriginalWPhysicalAtomFamily

namespace ImbalancedChen.P5Z.OriginalWPhysicalAtomFamily
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters OriginalOrdinaryCommonBetaModel
open OriginalPresievedOuterAtomCoefficient OriginalWActualSmoothWeight
open OriginalWWholeAtomCoefficientRegroup PresievedFineLabelPrimeBoxes

/-- The original selected-row outerSigma sum at one fixed physical rough
rank is exactly the sum of its original half-open rough-label atoms.
Each right-hand term has the literal physical left-hand side of C4's
actual_outerSigma_fixed_atom_W, including the complete-modulus squarefree
test and unchanged prefix/small/retained-rough carriers.  This is an exact
finite decomposition; it neither assumes a W trace for every cell nor
asserts a rank-uniform family or a wall/analytic error estimate. -/
theorem actual_outerSigma_fixed_rank_mesh_decomposition
    {n N r : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n)
    (aP bP : Fin 4 → ℝ) (mesh : ℕ)
    (inner : Bool) (delta : ℝ) (fine : ℕ)
    (cell : U1011OriginalFifteenNativeGridCells.Grid fine) (H : ℕ → ℝ) :
    let p := boxPolicy (gridBox n j)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
    let cap := Nat.ceil Z
    let rho := nu * epsilon ^ 2
    let zeta := (cutoffExponent p (gridBox n j) eta : ℝ)
    let ell := (physicalResidual p (gridBox n j) eta : ℝ)
    let w := (N : ℝ) ^ rho
    let aR := logPrimeMeshPoint rho zeta mesh
    let bR := fun k : ℕ => aR (k + 1)
    let TP := actualPrimeSlotBox (prefixPrimeSet N aP bP) [0, 1, 2, 3]
    let small := actualSmallRosserSupport N cap w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
    let F := fun q : ℕ => if Squarefree q then H q else 0
    (∑ e ∈ small, ∑ ts ∈ TP,
      ∑ d ∈ rough.filter (fun d => d.primeFactors.card = r),
        outerSigma n eta j N w (nu * epsilon) aP bP inner delta fine cell
          (ts.prod * (e * d)) * F (ts.prod * (e * d))) =
      ∑ J ∈ PresievedRoughGateMeshReserve.outerCells r rho zeta ell mesh,
        let labels := fun i : Fin r => (J i).val
        let P := atomSlotSets N cap w Z aP bP aR bR labels
        let TPJ := actualPrimeSlotBox P
          [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3]
        let DR := (actualPrimeSlotBox
          (fun k => finePrimeSet N cap w Z (aR k) (bR k))
          (List.ofFn labels)).image List.prod
        ∑ e ∈ small, ∑ ts ∈ TPJ, ∑ d ∈ rough.filter (fun d => d ∈ DR),
          outerSigma n eta j N w (nu * epsilon) aP bP inner delta fine cell
            (ts.prod * (e * d)) * F (ts.prod * (e * d)) := by
  dsimp only
  let p := boxPolicy (gridBox n j)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
  let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
  let cap := Nat.ceil Z
  let rho := nu * epsilon ^ 2
  let zeta := (cutoffExponent p (gridBox n j) eta : ℝ)
  let ell := (physicalResidual p (gridBox n j) eta : ℝ)
  let w := (N : ℝ) ^ rho
  let TP := actualPrimeSlotBox (prefixPrimeSet N aP bP) [0, 1, 2, 3]
  let small := actualSmallRosserSupport N cap w
  let rough := fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
  let atoms := PresievedRoughGateMeshReserve.outerCells r rho zeta ell mesh
  let K := fun (e : ℕ) (ts : List ℕ) (d : ℕ) =>
    outerSigma n eta j N w (nu * epsilon) aP bP inner delta fine cell
      (ts.prod * (e * d)) *
        (if Squarefree (ts.prod * (e * d)) then H (ts.prod * (e * d)) else 0)
  have hZ : Z = (N : ℝ) ^ zeta := rfl
  have hLeq : L = (N : ℝ) ^ ell := rfl
  have hcert :=
    (boxPolicy_certificate (gridBox n j) ((mem_selectedCells j).mp hj)).2
  have hpars := rational_parameters p (gridBox n j) eta
    (gridBox_valid n j) (gridBox_lower_positive n j 3) hcert heta
  have hL : 1 < (N : ℝ) ^ ell := by
    apply Real.one_lt_rpow (by exact_mod_cast hN)
    change (0 : ℝ) < (physicalResidual p (gridBox n j) eta : ℝ)
    exact_mod_cast hpars.2.2.2.2.2.1
  have hwZ : w ≤ Z :=
    (OriginalPresievedOuterAtomArithmetic.common_parameters_on_selected_cell
      hN hnu heps heBudget j hj).1
  have hcut : rho ≤ zeta := by
    have hn : (1 : ℝ) < N := by exact_mod_cast hN
    change (N : ℝ) ^ rho ≤ Z at hwZ
    rw [hZ] at hwZ
    exact (Real.rpow_le_rpow_left_iff hn).mp hwZ
  -- Every TPJ is definitionally the same four literal prefix slots TP;
  -- every DR is the same meshRoughProducts used in the family theorem.
  change
    (∑ e ∈ small, ∑ ts ∈ TP,
      ∑ d ∈ rough.filter (fun d => d.primeFactors.card = r), K e ts d) =
      ∑ J ∈ atoms, ∑ e ∈ small, ∑ ts ∈ TP,
        ∑ d ∈ rough.filter
          (fun d => d ∈ meshRoughProducts N cap r mesh rho zeta J), K e ts d
  have hsplit (e : ℕ) (ts : List ℕ) :
      (∑ d ∈ rough.filter (fun d => d.primeFactors.card = r), K e ts d) =
        ∑ J ∈ atoms, ∑ d ∈ rough.filter
          (fun d => d ∈ meshRoughProducts N cap r mesh rho zeta J), K e ts d := by
    simpa only [rough, atoms, w, hZ, hLeq] using
      retained_fixed_rank_mesh_sum N cap r mesh rho zeta ell hN hcut hL (K e ts)
  calc
    _ = ∑ e ∈ small, ∑ ts ∈ TP, ∑ J ∈ atoms,
        ∑ d ∈ rough.filter
          (fun d => d ∈ meshRoughProducts N cap r mesh rho zeta J), K e ts d := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro ts _
      exact hsplit e ts
    _ = ∑ e ∈ small, ∑ J ∈ atoms, ∑ ts ∈ TP,
        ∑ d ∈ rough.filter
          (fun d => d ∈ meshRoughProducts N cap r mesh rho zeta J), K e ts d := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

end
end ImbalancedChen.P5Z.OriginalWPhysicalAtomFamily
