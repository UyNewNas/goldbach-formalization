import ImbalancedChen.P3BActualTaggedRemainderCeiling
import Batteries.Tactic.OpenPrivate

/-! Evidence-only candidate. Exact original raw geometry without parity restriction.
No new analytic estimate, no change to frozen F041/F043. -/
namespace ImbalancedChen.P3BActualTaggedRemainderCeiling

noncomputable section
open Classical Filter Finset Part3
open scoped BigOperators Topology List
open P3BActualMediumFamily P3BActualTaggedRankTwo P3BActualTaggedUnitSlots
open P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedSmoothRemainder
open P4AUpperTaggedParityCompiler
open P5Z.U1011OriginalFifteenMediumNumericGates
open private endAt endAt_prod from ImbalancedChen.P3BActualTaggedUnitSlots
open private activeHighRough from ImbalancedChen.P3BActualTaggedHighRank

open private large_modulus_excludes_endpoints from ImbalancedChen.P3BActualTaggedRemainderCeiling
open private moebius_eq_rank_sign from ImbalancedChen.P3BActualTaggedHighRank

theorem eventually_large_raw_word_anyParity_in_owner_complement
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hgap : 1/(1+κ) < 1-trim-width) :
    ∀ᶠ N : ℕ in atTop, ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (cap : ℕ) (w tau L : ℝ), 0 < tau → 1 < L →
      ∀ (keep : List ℕ → Bool) (tag : ℕ → List Bool) (xs : List ℕ),
        let z := (N:ℝ)^(19/96:ℝ)
        let q := xs.prod
        let key := label tag N tau q
        xs <+ roughPrimeUniverse N cap w z →
        3 ≤ xs.length →
        q ∈ rawSupport keep N cap w z →
        (N:ℝ)^(5977/10000:ℝ) < q →
        q ∈ P4AUpperTaggedBetaAttachment.support N cap w z \ paidModuli N cap w z ∧
        coefficient keep tag N cap w z tau q ≠ 0 ∧
        ∀ owner ∈ s.ownerBank,
          q ∉ unitSlotModuli N cap w z ζ (s.ownerAtom owner) ∧
          key ∈ highCells keep tag N cap w z tau \
            physicalEligibleCells N cap w z tau L ζ (s.ownerAtom owner) keep tag := by
  obtain ⟨Ns,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK (b := b)
    hwidth hκ hζ hgap
  let C : ℝ := 2048*Real.exp width
  have hC : 0 < C := by dsimp [C]; positivity
  let r : ℝ := 8*(5977/10000:ℝ)-(5-7/32)
  have hr : 0 < r := by norm_num [r]
  have hFar : ∀ᶠ N : ℕ in atTop, 5*Real.log C < r*Real.log (N:ℝ) := by
    have hL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine (hL.eventually (eventually_gt_atTop (5*Real.log C/r))).mono ?_
    intro N h
    have h' : 5*Real.log C/r < Real.log (N:ℝ) := h
    simpa only [mul_comm (Real.log (N:ℝ)) r] using (div_lt_iff₀ hr).mp h'
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop Ns,hFar] with N hN hNs hFar
  intro s hs cap w tau L ht hL keep tag xs z q key hSub hRank hRaw hq
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := zero_lt_one.trans hN1
  have hq' : 1 ≤ q := by
    have h := (Real.one_lt_rpow hN1 (by norm_num : (0:ℝ) < 5977/10000)).trans hq
    exact (by exact_mod_cast h.le)
  have hU := rawSupport_subset_universe keep N cap w z hRaw
  have hOne : 1 ∈ actualSmallRosserSupport N cap w :=
    Nat.mem_divisors.mpr ⟨one_dvd _,actualSmallPrimeProduct_ne_zero N cap w⟩
  have hP (p : ℕ) (hp : p ∈ xs) : p.Prime :=
    mem_roughPrimeUniverse_prime (hSub.subset hp)
  have hLen := (Nat.primeFactorsList_unique rfl hP).length_eq.symm
  have hSupp : q ∈ P4AUpperTaggedBetaAttachment.support N cap w z :=
    mem_image.mpr ⟨(1,q),mem_product.mpr ⟨hOne,hU⟩,one_mul _⟩
  have hOut := outer_of_raw keep tag N cap w z tau hRaw
  have hCoeff : coefficient keep tag N cap w z tau q =
      (ArithmeticFunction.moebius q : ℝ) := by
    simp [coefficient,hU,hOut]
  have hCoef : coefficient keep tag N cap w z tau q ≠ 0 := by
    rw [hCoeff,moebius_eq_rank_sign hU]
    exact pow_ne_zero _ (by norm_num)
  have hKey : key ∈ highCells keep tag N cap w z tau :=
    mem_image.mpr ⟨q,mem_filter.mpr ⟨hU,hLen.symm ▸ hRank,hCoef⟩,rfl⟩
  have hUnpaid : q ∉ paidModuli N cap w z := by
    intro hPaid
    rcases mem_union.mp hPaid with hTwo | hShort
    · obtain ⟨⟨a,d⟩,had,hEq⟩ := mem_image.mp hTwo
      obtain ⟨ha,hd'⟩ := mem_product.mp had
      obtain ⟨hd,hdRank⟩ := mem_filter.mp hd'
      have hprod : 1*q = a*d := by simpa only [one_mul] using hEq.symm
      have hUnique := P4AUpperTaggedBetaAttachment.product_unique N cap w z hOne hU ha hd hprod
      rw [← hUnique.2,hLen] at hdRank
      omega
    · have hShortSize := (mem_filter.mp (mem_sdiff.mp hShort).1).2
      exact (not_lt_of_ge hShortSize)
        ((Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)).trans hq)
  refine ⟨mem_sdiff.mpr ⟨hSupp,hUnpaid⟩,hCoef,?_⟩
  intro owner ho
  let d := s.ownerAtom owner
  obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
  have huN' := huN.trans hs
  obtain ⟨hU₁,hV₁,_,hScale,_,_,_,_⟩ := hSrc ⟨u,huN'.symm ▸ hNs⟩
  rw [hu] at hU₁ hV₁ hScale
  have hRes : d.residue.natAbs = N := by
    change (s.ownerAtom owner).residue.natAbs = N
    rw [← hu,u.atom_residue,Int.natAbs_natCast,huN']
  change (1/C)*d.scale ≤ (d.residue.natAbs:ℝ) at hScale
  rw [hRes] at hScale
  have hquot : d.scale/C ≤ N := by simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hScale
  have hTop : d.scale ≤ C*N := by simpa only [mul_comm] using (div_le_iff₀ hC).mp hquot
  have hx : 1 ≤ d.scale := by
    unfold MediumAtom.scale d
    exact one_le_mul_of_one_le_of_one_le hU₁ hV₁
  have hEx {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
      (hprod : (q:ℝ) ≤ a*b*c) :
      ¬ NumericGates N d.scale d.U a b c (ζ/2000) :=
    large_modulus_excludes_endpoints (by omega) hC hx (zero_lt_one.trans_le hU₁)
      hTop ha hb hc (by positivity) hq hFar hprod
  constructor
  · intro hSlot
    obtain ⟨j,hj⟩ := (mem_filter.mp hSlot).2
    have hAt (i : Fin 3) : 1 ≤ endAt j i q := by
      unfold endAt
      split_ifs
      · exact_mod_cast hq'
      · exact le_rfl
    exact hEx (hAt 0) (hAt 1) (hAt 2) (by rw [endAt_prod]) hj
  · apply mem_sdiff.mpr ⟨hKey,?_⟩
    intro hEligible
    obtain ⟨p⟩ := (mem_filter.mp hEligible).2.2
    have hprod := raw_modulus_le_legal_partition (by omega : 1 < N) ht hL.le hRaw p
    obtain ⟨h₁,h₂,h₃,_,hNum⟩ := p.sizes
    exact hEx h₁ h₂ h₃ hprod hNum

end
end ImbalancedChen.P3BActualTaggedRemainderCeiling

#print axioms ImbalancedChen.P3BActualTaggedRemainderCeiling.eventually_large_raw_word_anyParity_in_owner_complement
