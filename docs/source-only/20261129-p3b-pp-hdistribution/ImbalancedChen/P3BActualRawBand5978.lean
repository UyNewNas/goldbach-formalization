import ImbalancedChen.P3BActualTwoLongBand5978
import ImbalancedChen.P3BActualTaggedRemainderCeiling
import ImbalancedChen.P3BActualTaggedHighConductorAbove

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Filter Finset Part3 Part3.M001 P4B
open scoped BigOperators Topology List
open P3BActualMediumFamily P3BActualMediumSlot P3BActualSmoothBlockOrders
open P3BActualSmoothFourierInsertion P3BActualSmoothCarrierWidening
open P3BActualSmoothNoMediumGeometry P3BActualTwoLongBand5978
open P3BActualTaggedRankTwo P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P3BActualTaggedRemainderCeiling
open P4AUpperTaggedParityCompiler
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBMediumBranchPartition
open private label_length coefficient_eq_rank_sign from ImbalancedChen.P3BActualTaggedHighRank
open private discrepancy_eq_nonprincipal_characters from ImbalancedChen.P3BActualTaggedConductorSplit
open private Row.medium from ImbalancedChen.P3BActualMediumFamily

/-- Literal restriction of the original high physical mode to a finite
set of complete moduli. No owner or tag mask is replaced. -/
def modeHighRawBandSlice {K : ℕ} {b trim width ζ : ℝ} (D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (Q : Finset ℕ) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      ∑ a ∈ actualSmallRosserSupport s.N cap w,
        ∑ q ∈ «universe» s.N cap w z with label tag s.N tau q = key,
          signedSmall s.N cap w L (word key).length a *
            (if (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
              then (if D < a*q ∧ a*q ∈ Q then highDiscrepancy 0 s.N d (a*q) else 0) else 0)

set_option maxHeartbeats 1600000 in
/-- The known even raw fallback band, with a common physical carrier
for every owner, is paid by the original occupied two-long mode bound. -/
theorem eventually_modeHighRawBandSlice_logAccuracy
    (K A : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hmove : 1/(1+κ) < 1-trim-width)
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim-alpha) :
    ∀ᶠ N : ℕ in atTop, ∀ (s : Row K b trim width ζ), s.N = N →
      band5978Eligible N s.order s.pair →
      ∀ (D cap : ℕ) (w tau L : ℝ), 0 < tau → 1 < L →
      ∀ (keep : List ℕ → Bool) (tag : ℕ → List Bool) (Q : Finset ℕ),
        (∀ q ∈ Q, D < q ∧ (N:ℝ)^(5977/10000:ℝ) < (q:ℝ) ∧
          q ≤ ⌊(N:ℝ)^(5978/10000:ℝ)⌋₊ ∧
          q ∈ rawSupport keep N cap w ((N:ℝ)^(19/96:ℝ)) ∧
          ∃ xs : List ℕ, xs <+ roughPrimeUniverse N cap w ((N:ℝ)^(19/96:ℝ)) ∧
            Even xs.length ∧ 3 ≤ xs.length ∧ xs.prod = q) →
        ‖modeHighRawBandSlice D s cap w ((N:ℝ)^(19/96:ℝ)) tau L keep tag Q‖ ≤
          (N:ℝ)/Real.log (N:ℝ)^A := by
  have ha : 0 < a := by linarith
  have hgapA : 2*width ≤ P4BOuterRampRoughness.baseline b trim-a := by linarith
  obtain ⟨Ns,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hmove
  filter_upwards [eventually_large_raw_word_in_owner_complement K hK (b := b) hwidth hζ hκ hmove,
    eventually_occupied_band5978_retainedMode_logAccuracy K A hb hwidth hζ hshort hgapExponent hgap,
    eventually_owned_group_products_le_target K hb hwidth ha hgapA,
    eventually_ge_atTop Ns, eventually_ge_atTop (2:ℕ)] with N hLarge hBand hCap hNs hN
  intro s hs hEligible D cap w tau L ht hL keep tag Q hQ
  subst N
  let N := s.N
  let z := (N:ℝ)^(19/96:ℝ)
  let U := «universe» N cap w z
  let S := actualSmallRosserSupport N cap w
  let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
  have hOne : 1 ∈ S := Nat.mem_divisors.mpr ⟨one_dvd _,actualSmallPrimeProduct_ne_zero N cap w⟩
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < s.N by omega)
  have hFacts (q : ℕ) (hq : q ∈ Q) :
      q ∈ U ∧ 0 < q ∧ N.Coprime q ∧ ρ q = 1 ∧
      (∀ owner ∈ s.ownerBank, (∀ j, ¬unitSlotLegal N ζ (s.ownerAtom owner) j q) ∧
        label tag N tau q ∈ highCells keep tag N cap w z tau \
          physicalEligibleCells N cap w z tau L ζ (s.ownerAtom owner) keep tag) := by
    obtain ⟨hD,hsize,hupper,hraw,xs,hsub,heven,hrank,rfl⟩ := hQ q hq
    obtain ⟨hsupp,hval,howners⟩ := hLarge s rfl cap w tau L ht hL keep tag xs hsub heven hrank hraw hsize
    have hU := rawSupport_subset_universe keep N cap w z hraw
    refine ⟨hU,Nat.pos_of_ne_zero (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ (mem_sdiff.mp hsupp).1).ne_zero,
      (P4AUpperTaggedBetaAttachment.support_coprime_target _ _ _ _ (mem_sdiff.mp hsupp).1).symm,hval,?_⟩
    intro owner ho
    obtain ⟨hnot,hkey⟩ := howners owner ho
    exact ⟨fun j hj => hnot (mem_filter.mpr ⟨hsupp,⟨j,hj⟩⟩),hkey⟩
  have hCut (q : ℕ) (hq : q ∈ Q) : (N:ℝ)^(21/100:ℝ) < (q:ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)).trans (hQ q hq).2.1
  have hOwner (owner) (ho : owner ∈ s.ownerBank) :
      (∑ key ∈ highCells keep tag N cap w z tau \
        physicalEligibleCells N cap w z tau L ζ (s.ownerAtom owner) keep tag,
        ∑ a ∈ S, ∑ q ∈ U with label tag N tau q = key,
          signedSmall N cap w L (word key).length a *
            (if (N:ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ (s.ownerAtom owner) j (a*q)
              then (if D < a*q ∧ a*q ∈ Q then highDiscrepancy 0 N (s.ownerAtom owner) (a*q) else 0) else 0)) =
        ∑ q ∈ Q, (ρ q : ℂ)*(s.ownerAtom owner).discrepancy q := by
    let d := s.ownerAtom owner
    let C := highCells keep tag N cap w z tau \ physicalEligibleCells N cap w z tau L ζ d keep tag
    let F (q : ℕ) := (ρ q : ℂ)*d.discrepancy q
    have hTerm (key : Key) (hk : key ∈ C) :
        (∑ a ∈ S, ∑ q ∈ U with label tag N tau q = key,
          signedSmall N cap w L (word key).length a *
            (if (N:ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
              then (if D < a*q ∧ a*q ∈ Q then highDiscrepancy 0 N d (a*q) else 0) else 0)) =
        ∑ q ∈ Q with label tag N tau q = key, F q := by
      rw [sum_eq_single 1]
      · simp only [one_mul]
        symm
        calc
          (∑ q ∈ Q with label tag N tau q = key, F q) =
              ∑ q ∈ Q.filter (fun q => label tag N tau q = key),
                signedSmall N cap w L (word key).length 1 *
                  (if (N:ℝ)^(21/100:ℝ) < (q:ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j q
                    then (if D < q ∧ q ∈ Q then highDiscrepancy 0 N d q else 0) else 0) := by
            apply sum_congr rfl
            intro q hq
            obtain ⟨hq,hkey⟩ := mem_filter.mp hq
            obtain ⟨hu,hpos,hcop,hval,how⟩ := hFacts q hq
            have hlen := label_length tag N tau q
            rw [hkey] at hlen
            have hρ := P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L hOne hu
            rw [one_mul] at hρ
            have hcoef : coefficient keep tag N cap w z tau q ≠ 0 := by
              intro h0
              rw [h0,zero_mul] at hρ
              exact one_ne_zero (hval.symm.trans hρ)
            rw [coefficient_eq_rank_sign hu hcoef, ← hlen] at hρ
            have he : signedSmall N cap w L (word key).length 1 = (ρ q:ℂ) := by
              simp only [signedSmall,word,List.length_map,ρ,hρ,signAttachedCoefficient]
            have hh : highDiscrepancy 0 N d q = d.discrepancy q := by
              let _ : NeZero q := ⟨hpos.ne'⟩
              rw [discrepancy_eq_nonprincipal_characters N d q hpos hcop (by rfl)]
              unfold highDiscrepancy
              congr 1
              apply congrArg (fun T : Finset (DirichletCharacter ℂ q) => ∑ chi ∈ T, chi (N : ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q chi * bdhAmplitude d.betaCarrier d.beta 1 q chi)
              ext chi
              simp only [mem_filter]
              exact ⟨And.left, fun h => ⟨h,Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero chi)⟩⟩
            rw [if_pos ⟨hCut q hq,(how owner ho).1⟩,if_pos ⟨(hQ q hq).1,hq⟩,he,hh]
          _ = _ := by
            apply sum_subset
              (show Q.filter (fun q => label tag N tau q = key) ⊆
                U.filter (fun q => label tag N tau q = key) by
                  intro q hq
                  exact mem_filter.mpr ⟨(hFacts q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩)
            intro q hq hn
            have hnQ : q ∉ Q := fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hq).2⟩)
            simp [hnQ]
      · intro a ha' ha1
        apply sum_eq_zero
        intro q hq
        have hn : a*q ∉ Q := by
          intro hmem
          have hu := (hFacts (a*q) hmem).1
          exact ha1 (P4AUpperTaggedBetaAttachment.product_unique N cap w z ha' (mem_filter.mp hq).1 hOne hu (by simp)).1
        simp [hn]
      · exact fun h => (h hOne).elim
    change (∑ key ∈ C, _) = ∑ q ∈ Q, F q
    rw [show (∑ key ∈ C, _) = ∑ key ∈ C, ∑ q ∈ Q with label tag N tau q = key, F q from sum_congr rfl hTerm]
    exact sum_fiberwise_of_maps_to (fun q hq => ((hFacts q hq).2.2.2.2 owner ho).2) F
  have hD := hSrc ⟨s,hNs⟩
  have hscale : 1 < s.atom.scale := by
    exact (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hD.2.2.1
  have hU : (1:ℝ) < ((2^s.k:ℕ):ℝ) := by
    change 1 < s.atom.U
    exact (Real.one_lt_rpow hscale (by positivity : 0 < 2*ζ)).trans_le hD.2.2.2.2.2.1
  have hEq := s.mode_error_eq_sum_medium_discrepancies hN hwidth hU
    (hCap s.j s.order s.pair s.witness s.occupied) Q (fun q => (ρ q:ℂ))
  have hSlice : modeHighRawBandSlice D s cap w z tau L keep tag Q =
      finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q:ℂ))
        (modeBlockMass K N s.j s.order s.pair s.xi) := by
    rw [hEq]
    unfold modeHighRawBandSlice
    congr 1
    exact sum_congr rfl hOwner
  rw [hSlice]
  exact hBand Q (fun q => (ρ q:ℂ))
    (fun q hq => mem_Ioc.mpr ⟨(hFacts q hq).2.1,(hQ q hq).2.2.1⟩)
    (fun q hq => (hFacts q hq).2.2.1)
    (fun q hq => by rw [(hFacts q hq).2.2.2.1]; simp)
    s.j s.order s.pair s.bank ⟨s.witness,s.occupied⟩ hEligible s.xi s.retained

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_modeHighRawBandSlice_logAccuracy
