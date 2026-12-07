import ImbalancedChen.P3BActualTaggedSmoothRemainder
import ImbalancedChen.P3BM001BDHLowConductor
import Batteries.Tactic.OpenPrivate

/-! The original small-conductor step of coef:low-rank-BV, applied to
the actual Medium owner without assuming its modulus factorisation is legal. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private tauL from ImbalancedChen.P3BM001BDHLowConductor
open private card_low_conductor_le from ImbalancedChen.P3BM001BDHLowConductor

/-- Same exact primitive mean, with the nonprincipal characters of
conductor at most R. Use the conjugate orientation of the real kernel. -/
def lowDiscrepancy (R N : ℕ) (d : MediumAtom) (q : ℕ) : ℂ :=
  (∑ chi ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
      (fun chi => chi.conductor ≤ R),
    chi (N : ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q chi *
      bdhAmplitude d.betaCarrier d.beta 1 q chi) / (q.totient : ℂ)

private theorem amplitude_le_mass (S : Finset ℕ) (f : ℕ → ℂ)
    {q : ℕ} (chi : DirichletCharacter ℂ q) :
    ‖bdhAmplitude S f 1 q chi‖ ≤ ∑ n ∈ S, ‖f n‖ := by
  unfold bdhAmplitude
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [if_pos (by simp : Nat.Coprime n 1), norm_mul, norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _) (chi.norm_le_one _)

/-- A finite original-atom estimate. The modulus range need not satisfy
the three Medium length gates. The auxiliary SW deletion parameter is
the entire physical level q, not only the conductor. -/
theorem lowDiscrepancy_pool_le
    (R N D : ℕ) (d : MediumAtom) (hD : 1 ≤ D)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 D)
    {E : ℝ} (hE : 0 ≤ E)
    (hSW : ∀ k f a : ℕ, 0 < k → 0 < f → f ≤ R → a.Coprime f →
      ‖d.auxSWError k f a‖ ≤ E * (k.divisors.card : ℝ)) :
    (∑ q ∈ S, ‖lowDiscrepancy R N d q‖) ≤
      ((R : ℝ)^3 * E * (∑ m ∈ d.betaCarrier, ‖d.beta m‖)) *
        (1 + Real.log (D : ℝ))^4 := by
  let B := ∑ m ∈ d.betaCarrier, ‖d.beta m‖
  let K := (R : ℝ)^3 * E * B
  have hB : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (q : ℕ) (hq : q ∈ S) :
      ‖lowDiscrepancy R N d q‖ ≤ K * ((q.divisors.card : ℝ)^2 / q) := by
    have hq0 : 0 < q := (mem_Icc.mp (hS hq)).1
    have hqR : (0:ℝ) < q := by exact_mod_cast hq0
    have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    let C := ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
      (fun chi => chi.conductor ≤ R)
    have hcard : (C.card : ℝ) ≤ (R : ℝ)^2 := by
      have h : C.card ≤ R*R := (card_le_card (by
        intro chi hchi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hchi).2⟩)).trans
        (card_low_conductor_le hq0)
      exact_mod_cast (show C.card ≤ R^2 by simpa only [pow_two] using h)
    have hterm (chi) (hc : chi ∈ C) :
        ‖chi (N:ZMod q) * bdhAmplitude d.alphaCarrier d.alpha 1 q chi *
          bdhAmplitude d.betaCarrier d.beta 1 q chi‖ ≤
          (R:ℝ)*E*(q.divisors.card:ℝ)*B := by
      have hA := bdhAmplitude_lowConductor_le d.alphaCarrier d.alpha 1 q R 1 hq0
        (by decide) E hE
        (fun k f a hk hf hfR ha => by
          simpa only [finiteAuxSWError, MediumAtom.auxSWError, pow_one] using hSW k f a hk hf hfR ha)
        chi (mem_erase.mp (mem_filter.mp hc).1).1 (mem_filter.mp hc).2
      have hA' : ‖bdhAmplitude d.alphaCarrier d.alpha 1 q chi‖ ≤
          (R:ℝ)*E*(q.divisors.card:ℝ) := by simpa [tauL] using hA
      rw [norm_mul,norm_mul]
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (chi.norm_le_one _)).trans hA')
        (amplitude_le_mass d.betaCarrier d.beta chi) (norm_nonneg _) (by positivity)
    have hnum :
        ‖∑ chi ∈ C, chi (N : ZMod q) *
            bdhAmplitude d.alphaCarrier d.alpha 1 q chi *
            bdhAmplitude d.betaCarrier d.beta 1 q chi‖ ≤
          K * (q.divisors.card:ℝ) := by
      calc
        _ ≤ ∑ chi ∈ C, (R:ℝ)*E*(q.divisors.card:ℝ)*B :=
          (norm_sum_le _ _).trans (sum_le_sum hterm)
        _ = (C.card:ℝ)*((R:ℝ)*E*(q.divisors.card:ℝ)*B) := by simp
        _ ≤ (R:ℝ)^2*((R:ℝ)*E*(q.divisors.card:ℝ)*B) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by dsimp [K]; ring
    have ht : (q:ℝ) ≤ (q.totient:ℝ)*(q.divisors.card:ℝ) := by
      have h := le_totient_mul_fouvryTau_two q
      rw [fouvryTau_two] at h
      exact_mod_cast h
    have hrec : 1/(q.totient:ℝ) ≤ (q.divisors.card:ℝ)/q := by
      exact (div_le_div_iff₀ hphi hqR).mpr (by simpa only [one_mul,mul_one,mul_comm] using ht)
    unfold lowDiscrepancy
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ (K*(q.divisors.card:ℝ))/(q.totient:ℝ) :=
        div_le_div_of_nonneg_right hnum hphi.le
      _ = (K*(q.divisors.card:ℝ))*(1/(q.totient:ℝ)) := by ring
      _ ≤ (K*(q.divisors.card:ℝ))*((q.divisors.card:ℝ)/q) :=
        mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ S, K * ((q.divisors.card:ℝ)^2/q) := sum_le_sum hpoint
    _ = K * ∑ q ∈ S, (q.divisors.card:ℝ)^2/q := (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      have hI : Icc 1 D = Ioc 0 D := by ext n; simp only [mem_Icc,mem_Ioc]; omega
      rw [hI] at hS
      calc
        _ ≤ ∑ q ∈ Ioc 0 D, (q.divisors.card:ℝ)^2/q :=
          sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
        _ ≤ ∑ q ∈ Ioc 0 D, (fouvryTau 4 q:ℝ)/q := by
          apply sum_le_sum
          intro q hq
          have h := fouvryTau_pow_le 2 2 (mem_Ioc.mp hq).1.ne'
          rw [fouvryTau_two] at h
          exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
        _ ≤ _ := by
          simpa only [Nat.floor_natCast] using
            (sum_fouvryTau_div_le_real 4 (x := (D:ℝ)) (by exact_mod_cast hD))

/-- The original fixed-order divisor majorant pays the actual complementary
convolution mass. -/
private theorem betaMass_le (d : MediumAtom) (hV : 1 ≤ d.V)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card:ℝ)^11) :
    (∑ m ∈ d.betaCarrier, ‖d.beta m‖) ≤
      (2*d.V)*(1+Real.log (2*d.V))^2047 := by
  have hS : d.betaCarrier ⊆ Ioc 0 ⌊2*d.V⌋₊ := by
    intro m hm
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
    have hceil : 1 ≤ ⌈d.V⌉₊ := by
      have h := Nat.le_ceil d.V
      by_contra hn
      have hz : ⌈d.V⌉₊ = 0 := by omega
      rw [hz,Nat.cast_zero] at h
      linarith
    exact mem_Ioc.mpr ⟨hceil.trans hlo,hhi⟩
  calc
    _ ≤ ∑ m ∈ d.betaCarrier, (m.divisors.card:ℝ)^11 := sum_le_sum hb
    _ ≤ ∑ m ∈ Ioc 0 ⌊2*d.V⌋₊, (m.divisors.card:ℝ)^11 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ ∑ m ∈ Ioc 0 ⌊2*d.V⌋₊, (fouvryTau 2048 m:ℝ) := by
      apply sum_le_sum
      intro m hm
      have h := fouvryTau_pow_le 2 11 (mem_Ioc.mp hm).1.ne'
      rw [fouvryTau_two] at h
      exact_mod_cast h
    _ ≤ _ := sum_fouvryTau_le_real (by norm_num : 1 ≤ 2048)
      (x:=2*d.V) (by linarith)

open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private high_cell_eq coefficient_eq_rank_sign label_length activeHighRough
  from ImbalancedChen.P3BActualTaggedHighRank

/-- Literal small-conductor projection of the existing unpaid cell,
retaining the original rank sign, small attachment and both cuts. -/
def lowCellError (R N cap : ℕ) (w z tau L ζ : ℝ) (tag : ℕ → List Bool)
    (key : Key) (d : MediumAtom) : ℂ :=
  ∑ a ∈ actualSmallRosserSupport N cap w,
    ∑ q ∈ «universe» N cap w z with label tag N tau q = key,
      signedSmall N cap w L (word key).length a *
        (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
          then lowDiscrepancy R N d (a*q) else 0)

def modeLowRemainder {K : ℕ} {b trim width ζ : ℝ} (R : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      lowCellError R s.N cap w z tau L ζ tag key d

/-- Each physical modulus is charged at most once in the unpaid owner,
for any error on that same physical modulus. The original cuts and weights
are retained before taking the active-pool majorant. -/
private theorem ownerError_le_active_pool
    (N cap : ℕ) (w z tau L ζ : ℝ) (d : MediumAtom)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (F : ℕ → ℂ) :
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    ‖∑ key ∈ highCells keep tag N cap w z tau \
        physicalEligibleCells N cap w z tau L ζ d keep tag,
      ∑ a ∈ actualSmallRosserSupport N cap w,
        ∑ q ∈ «universe» N cap w z with label tag N tau q = key,
          signedSmall N cap w L (word key).length a *
            (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
                ∀ j, ¬unitSlotLegal N ζ d j (a*q)
              then F (a*q) else 0)‖ ≤
      ∑ q ∈ Q with ρ q ≠ 0, ‖F q‖ := by
  intro Q ρ
  let A := actualSmallRosserSupport N cap w
  let U := «universe» N cap w z
  let C := highCells keep tag N cap w z tau \
    physicalEligibleCells N cap w z tau L ζ d keep tag
  let H (q : ℕ) : ℝ := if ρ q ≠ 0 then ‖F q‖ else 0
  have hH (q : ℕ) : 0 ≤ H q := by dsimp [H]; split_ifs <;> positivity
  have hterm (key : Key) (hk : key ∈ C) (a : ℕ) (ha : a ∈ A)
      (q : ℕ) (hq : q ∈ U.filter (fun q => label tag N tau q = key)) :
      ‖signedSmall N cap w L (word key).length a *
        (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
          then F (a*q) else 0)‖ ≤ H (a*q) := by
    have hq' := hq
    change q ∈ («universe» N cap w z).filter _ at hq'
    rw [← high_cell_eq (mem_sdiff.mp hk).1] at hq'
    obtain ⟨hqU, _, hqc⟩ := mem_filter.mp (mem_filter.mp hq').1
    have hlen := label_length tag N tau q
    rw [(mem_filter.mp hq).2] at hlen
    have hρ := P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L ha hqU
    rw [coefficient_eq_rank_sign hqU hqc, ← hlen] at hρ
    have he : signedSmall N cap w L (word key).length a = (ρ (a*q):ℂ) := by
      simp only [signedSmall, word, List.length_map, signAttachedCoefficient, ρ, hρ]
    rw [he]
    by_cases hz : ρ (a*q) = 0
    · simp [hz,H]
    · rw [show H (a*q) = ‖F (a*q)‖ by simp [H,hz]]
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (P4AUpperTaggedBetaAttachment.rho_abs_le_one keep tag N cap w z tau L _)
      · simp
  have hC : C ⊆ U.image (label tag N tau) := by
    intro key hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_sdiff.mp hk).1
    exact mem_image_of_mem _ (mem_filter.mp hq).1
  have hmul := smallRough_mul_injOn (small := A) (rough := U)
    (fun a ha => actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
    (fun q hq => P2LowerFiniteCellRounding.universe_rough N cap w z hq)
  change ‖∑ key ∈ C, ∑ a ∈ A, ∑ q ∈ U with label tag N tau q = key,
    signedSmall N cap w L (word key).length a *
      (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
        then F (a*q) else 0)‖ ≤ _
  calc
    _ ≤ ∑ key ∈ C, ∑ a ∈ A, ∑ q ∈ U with label tag N tau q = key, H (a*q) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun key hk => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun a ha =>
        (norm_sum_le _ _).trans (sum_le_sum fun q hq => hterm key hk a ha q hq))
    _ ≤ ∑ key ∈ U.image (label tag N tau), ∑ a ∈ A,
          ∑ q ∈ U with label tag N tau q = key, H (a*q) :=
      sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => hH _)
    _ = ∑ a ∈ A, ∑ q ∈ U, H (a*q) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      exact sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem (label tag N tau) hq) (fun q => H (a*q))
    _ = _ := by
      rw [sum_filter]
      change _ = ∑ q ∈ smallRoughModuli A U, H q
      rw [smallRoughModuli, sum_image hmul, smallRoughPairs, sum_product]

/-- Each physical modulus is charged at most once in the unpaid owner,
even if the number of tags is large or the boxes are not regular. -/
private theorem lowOwner_le_active_pool
    (R N cap : ℕ) (w z tau L ζ : ℝ) (d : MediumAtom)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    ‖∑ key ∈ highCells keep tag N cap w z tau \
        physicalEligibleCells N cap w z tau L ζ d keep tag,
      lowCellError R N cap w z tau L ζ tag key d‖ ≤
      ∑ q ∈ Q with ρ q ≠ 0, ‖lowDiscrepancy R N d q‖ := by
  simpa only [lowCellError] using
    ownerError_le_active_pool N cap w z tau L ζ d keep tag (lowDiscrepancy R N d)


end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

