import ImbalancedChen.P1HistoricalFifthChangedParentSharpMass
import ImbalancedChen.Part3ActualSmallAttachmentSupport

/-! Actual old/common P1.5 coefficient support for the manuscript's
full-square allocator. The vector is extracted from the literal retained
selection, not inferred just from its product bound. -/
namespace ImbalancedChen.P1HistoricalFifthChangedParentFullSquares
noncomputable section
open scoped Classical BigOperators List
open P1HistoricalFifthChangedParentSharpMass
open P1HistoricalFifthChangedParentSignedPP
open P1HistoricalFifthChangedParentPhysicalRange
open P1HistoricalFifthCommonSourceData
open P2OriginalFourthCapProducerInterface
open P5Z.ActualCommonRefinedRange
open P5Z.OriginalFifthPhysicalRange
open Part3.ActualCompactAllRankSupport
open Part3.ActualSmallAttachmentSupport
open MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

variable (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
  (e : ℚ) (q : ℕ) (chi omega : ℝ)

abbrev policyAt (common : Bool) (N : ℕ) : Bool → List ℕ → Bool :=
  if common then commonPolicy rows4 licensed4 e q chi omega N
  else oldPolicy rows4 licensed4 e q chi omega N

theorem policyAt_even (common : Bool) (N : ℕ) (pre : List ℕ) :
    policyAt rows4 licensed4 e q chi omega common N true pre = true := by
  cases common
  · exact oldPolicy_even rows4 licensed4 e q chi omega N pre
  · exact P5OriginalCommonRefinedConstructor.policy5_even
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ) pre

theorem policyAt_implies_root (common : Bool) (N : ℕ) (he : 0 ≤ e)
    (hN : 2 ≤ N) (positive : Bool) (pre : List ℕ)
    (hp : policyAt rows4 licensed4 e q chi omega common N positive pre = true) :
    ordinaryParityRosserPolicy false ((N : ℝ)^(299/500 : ℝ)) positive pre = true := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  apply actualPolicy5_implies_root (sourceData rows4 licensed4 e q chi omega) he
    (N : ℝ) hNr positive pre
  cases common
  · exact oldParent_approval_implies_common rows4 licensed4 e q chi omega
      (N : ℝ) hNr positive pre hp
  · exact hp

/-- The rough modulus is extracted as its actual ordered valid selection.
All full squares follow from the inherited ordinary root tests.  This
uses neither a fabricated vector nor an arbitrary selected-mask claim. -/
theorem actual_rough_selection_fullSquares (common : Bool) (N cap : ℕ)
    (w z : ℝ) (he : 0 ≤ e) (hN : 2 ≤ N) {d : ℕ}
    (hd : d ∈ fixedRoughSupport (retainAt rows4 licensed4 e q chi omega common N)
      N cap w z) :
    ∃ ps : List ℕ,
      ps <+ roughPrimeUniverse N cap w z ∧ ps.prod = d ∧
      FirstExitValidSelection (policyAt rows4 licensed4 e q chi omega common N)
        [] true ps ∧
      actualDwellSupport ((N:ℝ)^(299/500:ℝ)) ps ∧
      ps.Pairwise (· > ·) ∧ (∀ p ∈ ps, Nat.Prime p) := by
  let P := policyAt rows4 licensed4 e q chi omega common N
  let U := roughPrimeUniverse N cap w z
  let R := (N:ℝ)^(299/500:ℝ)
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hR : 1 < R := Real.one_lt_rpow hNr (by norm_num)
  have hrho : retainAt rows4 licensed4 e q chi omega common N = P false := by
    cases common <;> rfl
  rw [hrho, UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    P (policyAt_even rows4 licensed4 e q chi omega common N) N cap w z] at hd
  obtain ⟨ps,hsub,hvalid,hprod⟩ :=
    (mem_firstExitRetainedModuli_iff_validSelection P U d).mp hd
  have hp : ∀ p ∈ ps, Nat.Prime p :=
    fun p hp => mem_roughPrimeUniverse_prime (hsub.subset hp)
  have hs := (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
  have hv := validSelection_mono P (ordinaryParityRosserPolicy false R)
    (policyAt_implies_root rows4 licensed4 e q chi omega common N he hN)
    [] ps true hvalid
  have hroot : d ∈ firstExitRetainedModuli (ordinaryParityRosserPolicy false R) U :=
    (mem_firstExitRetainedModuli_iff_validSelection _ _ d).mpr ⟨ps,hsub,hv,hprod⟩
  rw [ordinaryParityRosserRetainedModuli_eq false R hR U
    (roughPrimeUniverse_pairwise_gt N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) (by simp [U])] at hroot
  have ha := ((mem_ordinaryRosserRetainedModuli_iff false R hR U
    (roughPrimeUniverse_pairwise_gt N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) d).mp hroot).2.2
  have hpf : d.primeFactors = ps.toFinset := by
    have hprod' : (∏ p ∈ ps.toFinset, p) = ps.prod := by
      simpa using List.prod_toFinset (fun p : ℕ => p) hs.nodup
    rw [← hprod, ← hprod']
    exact Nat.primeFactors_prod (fun p hp' => hp p (List.mem_toFinset.mp hp'))
  have hadm : UpperAdmissibleSet R ps.toFinset := by
    simpa only [Bool.false_eq_true, if_false, hpf] using ha
  exact ⟨ps,hsub,hprod,hvalid,upper_set_dwell_support ps hp hs hadm,hs,hp⟩

/-- Every nonzero physical coefficient in either actual policy has its
distinguished small block and actual descending rough slots. The
attachment adds epsilon to the full-square exponent; the physical rho
is unchanged. -/
theorem actual_nonzero_fullSquares (common : Bool) (N cap : ℕ)
    (w z L eps : ℝ) (he : 0 ≤ e) (hN : 2 ≤ N)
    (heps : eps ≤ 1/1000) (hL : L ≤ (N:ℝ)^eps) {d : ℕ}
    (hd : actualSmallRoughRho (retainAt rows4 licensed4 e q chi omega common N)
      N cap w z L d ≠ 0) :
    ∃ (a : ℕ) (ps : List ℕ),
      a ∈ actualSmallRosserSupport N cap w ∧ (a:ℝ) < L ∧
      ps <+ roughPrimeUniverse N cap w z ∧
      FirstExitValidSelection (policyAt rows4 licensed4 e q chi omega common N)
        [] true ps ∧
      (a :: ps).prod = d ∧
      actualDwellSupport ((N:ℝ)^(299/500:ℝ)) ps ∧
      actualDwellSupport ((N:ℝ)^(599/1000:ℝ)) (a :: ps) := by
  obtain ⟨a,ha,c,hc,hprod,haL,_⟩ := actualSmallRoughRho_ne_zero_factors
    (retainAt rows4 licensed4 e q chi omega common N) N cap w z L hd
  obtain ⟨ps,hsub,hps,hvalid,hfull,_,_⟩ :=
    actual_rough_selection_fullSquares rows4 licensed4 e q chi omega common N cap w z he hN hc
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hattach := dwell_prepend_small_power hNr a ps (haL.le.trans hL)
    (heps.trans (by norm_num : (1/1000:ℝ) ≤ 299/500)) hfull
  have hcover : actualDwellSupport ((N:ℝ)^(599/1000:ℝ)) (a :: ps) := by
    intro i hi
    exact (hattach i hi).trans (Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith))
  exact ⟨a,ps,ha,haL,hsub,hvalid,by simp only [List.prod_cons,hps,← hprod],hfull,hcover⟩

open Part3.ActualCompactInitialSupport

/-- Fixed positive rough cutoff gives a uniform number of original slots.
The complete local scale is x, not the quotient after selecting a factor.
The endpoint error pays each slot, including the distinguished small
block. The returned two-capacity allocation is fixed by upper endpoints,
not by a progression error or by an individual tuple in the box. -/
theorem actual_nonzero_frozen_endpoint_allocation
    (common : Bool) (N cap : ℕ) (w z L eps rho : ℝ)
    (he : 0 ≤ e) (hN : 2 ≤ N)
    (heps : eps ≤ 1/1000) (hL : L ≤ (N:ℝ)^eps)
    (hrho : 0 < rho) (hw : (N:ℝ)^rho ≤ w) {d : ℕ}
    (hd : actualSmallRoughRho (retainAt rows4 licensed4 e q chi omega common N)
      N cap w z L d ≠ 0) :
    ∃ (a : ℕ) (ps : List ℕ),
      a ∈ actualSmallRosserSupport N cap w ∧ (a:ℝ) < L ∧
      ps <+ roughPrimeUniverse N cap w z ∧
      FirstExitValidSelection (policyAt rows4 licensed4 e q chi omega common N)
        [] true ps ∧ (a :: ps).prod = d ∧
      ps.length ≤ actualRoughVectorRankBound rho ∧
      ∀ (x tau theta : ℝ), 1 < x → 0 ≤ tau →
        ∀ upper : Fin (a :: ps).length → ℕ,
        (∀ i, (a :: ps)[i.val] ≤ upper i) →
        (∀ i, (upper i:ℝ) ≤ x^tau * ((a :: ps)[i.val]:ℝ)) →
        (Real.log (N:ℝ) / Real.log x) * (599/1000:ℝ) +
          tau * ((actualRoughVectorRankBound rho:ℝ)+2) ≤ theta →
        actualDwellSupport (x^theta) (List.ofFn upper) ∧
        ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → A*B = x^theta →
          ∀ actual : Fin (a :: ps).length → ℕ, (∀ i, actual i ≤ upper i) →
            (actualFrozenCapacityFactors A upper actual (List.finRange (a :: ps).length)).1 *
              (actualFrozenCapacityFactors A upper actual (List.finRange (a :: ps).length)).2 =
                (List.ofFn actual).prod ∧
            ((actualFrozenCapacityFactors A upper actual (List.finRange (a :: ps).length)).1:ℝ) ≤ A ∧
            ((actualFrozenCapacityFactors A upper actual (List.finRange (a :: ps).length)).2:ℝ) ≤ B := by
  obtain ⟨a,ps,ha,haL,hsub,hvalid,hprod,hrough,hfull⟩ :=
    actual_nonzero_fullSquares rows4 licensed4 e q chi omega common N cap w z L eps
      he hN heps hL hd
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlen : ps.length ≤ actualRoughVectorRankBound rho := by
    by_cases hnil : ps = []
    · simp [hnil]
    · apply actualRoughPrimeVector_length_le hNr hrho (by norm_num : (299/500:ℝ) ≤ 5/8)
        ps hnil
      · exact fun p hp => (mem_roughPrimeUniverse_prime (hsub.subset hp)).pos
      · intro p hp
        exact hw.trans ((mem_roughPrimeUniverse.mp (hsub.subset hp)).2.2.2.1)
      · exact hrough
  refine ⟨a,ps,ha,haL,hsub,hvalid,hprod,hlen,?_⟩
  intro x tau theta hx htau upper _hupper hsize hbudget
  let input := a :: ps
  let value : Fin input.length → ℕ := fun i => input[i.val]
  let slots := List.finRange input.length
  have hv : slots.map value = input := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have hslots : slots.length ≤ actualRoughVectorRankBound rho + 1 := by
    simpa [slots,input] using Nat.succ_le_succ hlen
  have hh : actualDwellSupport (x^theta) (slots.map upper) := by
    apply physical_support_upper_local (R := actualRoughVectorRankBound rho + 1)
      (lam := (599/1000:ℝ)) (theta := theta) (zero_lt_one.trans hNr) hx htau
      value upper slots hslots
    · intro i _hi
      exact hsize i
    · rw [hv]
      exact hfull
    · simpa [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hbudget
  have hbox : actualDwellSupport (x^theta) (List.ofFn upper) := by
    rw [List.ofFn_eq_map]
    exact hh
  refine ⟨hbox,?_⟩
  intro A B hA hB hAB actual hactual
  have hABbox : actualDwellSupport (A*B) (List.ofFn upper) := by
    rw [hAB]
    exact hbox
  exact actualFrozenCapacityFactors_on_box hA hB upper hABbox actual hactual

end
end ImbalancedChen.P1HistoricalFifthChangedParentFullSquares
