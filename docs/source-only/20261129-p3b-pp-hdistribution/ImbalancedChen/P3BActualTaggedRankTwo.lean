import ImbalancedChen.P3BActualTaggedShortMedium
import ImbalancedChen.P3BActualCompactRankTwoMedium
import ImbalancedChen.P3BActualCompactWordMediumReturn
import ImbalancedChen.HistoricalUnorderedThirdGeometry

/-! Exact original tagged compiler on two rough primes. The positive
ALL/ANY cell test uses the first prefix preserved by the frozen tag. -/
namespace ImbalancedChen.P3BActualTaggedRankTwo

noncomputable section
open Classical Finset
open scoped BigOperators List
open P4AUpperTaggedParityCompiler
open private orderedPairs pair_factors ordered_product_inj ordered_eq_half_squarefree
  from ImbalancedChen.P3BActualCompactRankTwo

private theorem universe_pair {N cap d : ℕ} {w z : ℝ}
    (hd : d ∈ «universe» N cap w z) (hlen : d.primeFactorsList.length = 2) :
    ∃ p q : ℕ, q < p ∧ p ∈ roughPrimeUniverse N cap w z ∧
      q ∈ roughPrimeUniverse N cap w z ∧ [p,q] <+ roughPrimeUniverse N cap w z ∧ d = p*q := by
  let U := roughPrimeUniverse N cap w z
  have hU : U.prod.primeFactors = U.toFinset := by
    have hprod : (∏ p ∈ U.toFinset, p) = U.prod := by
      simpa only [U,List.map_id_fun',id_eq] using
        List.prod_toFinset (fun p : ℕ => p) (roughPrimeUniverse_nodup N cap w z)
    rw [← hprod]
    exact Nat.primeFactors_prod (fun p hp => mem_roughPrimeUniverse_prime (List.mem_toFinset.mp hp))
  have hU0 : U.prod ≠ 0 := (P2LowerFiniteCellRounding.roughProduct_squarefree N cap w z).ne_zero
  have hd0 := (P2LowerFiniteCellRounding.universe_squarefree N cap w z hd).ne_zero
  have hsub := (hU ▸ Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hU0 :
    d.primeFactors ⊆ U.toFinset)
  obtain ⟨q,p,hpq⟩ := List.length_eq_two.mp hlen
  have hqp : q ≤ p := by
    have hsort := (Nat.primeFactorsList_sorted d).pairwise
    rwa [hpq,List.pairwise_pair] at hsort
  have hne : q ≠ p := by
    have hn := (P2LowerFiniteCellRounding.universe_squarefree N cap w z hd).nodup_primeFactorsList
    rw [hpq] at hn
    intro he
    exact (List.nodup_cons.mp hn).1 (he ▸ List.mem_singleton_self _)
  have hp : p ∈ U := List.mem_toFinset.mp (hsub (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hpq])))
  have hq : q ∈ U := List.mem_toFinset.mp (hsub (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hpq])))
  have hlt := lt_of_le_of_ne hqp hne
  refine ⟨p,q,hlt,hp,hq,?_,?_⟩
  · have hs : [p,q].Pairwise (· > ·) := List.pairwise_pair.mpr hlt
    have hpqU : ∀ r ∈ [p,q], r ∈ U := by
      intro r hr
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with rfl | rfl
      · exact hp
      · exact hq
    exact List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset hs.nodup hpqU)
      hs (roughPrimeUniverse_pairwise_gt N cap w z)
  · simpa only [hpq,List.prod_cons,List.prod_nil,mul_one,mul_comm] using
      (Nat.prod_primeFactorsList hd0).symm

private theorem pair_in_universe {N cap p q : ℕ} {w z : ℝ}
    (hp : p ∈ roughPrimeUniverse N cap w z) (hq : q ∈ roughPrimeUniverse N cap w z)
    (hlt : q < p) :
    p*q ∈ «universe» N cap w z ∧ [p,q] <+ roughPrimeUniverse N cap w z := by
  have hs : [p,q].Pairwise (· > ·) := List.pairwise_pair.mpr hlt
  have hsub := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset hs.nodup (by simpa using And.intro hp hq))
    hs (roughPrimeUniverse_pairwise_gt N cap w z)
  refine ⟨Nat.mem_divisors.mpr ⟨?_,(P2LowerFiniteCellRounding.roughProduct_squarefree _ _ _ _).ne_zero⟩,hsub⟩
  obtain ⟨k,hk⟩ := hsub.prod_dvd_prod
  exact ⟨k,by simpa only [P2LowerFiniteCellRounding.roughProduct,List.prod_cons,List.prod_nil,mul_one] using hk⟩

private theorem raw_pair_iff {N cap p q : ℕ} {w z : ℝ} (keep : List ℕ → Bool)
    (hp : p ∈ roughPrimeUniverse N cap w z) (hq : q ∈ roughPrimeUniverse N cap w z)
    (hlt : q < p) :
    p*q ∈ rawSupport keep N cap w z ↔ keep [p] = true := by
  change p*q ∈ firstExitRetainedModuli (oddFirstExitPolicy keep) (roughPrimeUniverse N cap w z) ↔ _
  rw [mem_firstExitRetainedModuli_iff_validSelection]
  constructor
  · rintro ⟨ps,hsub,hval,hprod⟩
    have hp' (r : ℕ) (hr : r ∈ ps) : r.Prime := mem_roughPrimeUniverse_prime (hsub.subset hr)
    have hperm := (Nat.primeFactorsList_unique hprod hp').trans
      (pair_factors p q (mem_roughPrimeUniverse_prime hp) (mem_roughPrimeUniverse_prime hq))
    have hs : [p,q].Pairwise (· > ·) := List.pairwise_pair.mpr hlt
    have heq := hperm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab)
      (((roughPrimeUniverse_pairwise_gt _ _ _ _).sublist hsub).imp fun h => h.le) (hs.imp fun h => h.le)
    subst ps
    simpa [FirstExitValidSelection,oddFirstExitPolicy] using hval
  · intro hk
    refine ⟨[p,q], (pair_in_universe hp hq hlt).2, ?_, by simp⟩
    simp [FirstExitValidSelection,oddFirstExitPolicy,hk]

/-- The historical tag has to retain the decision at the larger prime
of a two-prime word. This is the exact consequence needed from the
first-prefix read of the actual Full87 tag. -/
def preservesFirst (N cap : ℕ) (w z : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : Prop :=
  ∀ p q r s : ℕ, q < p → s < r →
    p ∈ roughPrimeUniverse N cap w z → q ∈ roughPrimeUniverse N cap w z →
    r ∈ roughPrimeUniverse N cap w z → s ∈ roughPrimeUniverse N cap w z →
    tag (p*q) = tag (r*s) → keep [p] = keep [r]

private theorem coefficient_pair {N cap p q : ℕ} {w z tau : ℝ}
    {keep : List ℕ → Bool} {tag : ℕ → List Bool}
    (htag : preservesFirst N cap w z keep tag)
    (hp : p ∈ roughPrimeUniverse N cap w z) (hq : q ∈ roughPrimeUniverse N cap w z)
    (hlt : q < p) :
    coefficient keep tag N cap w z tau (p*q) = if keep [p] = true then 1 else 0 := by
  have hm (r : ℕ) (hr : r ∈ [p,q]) : r.Prime := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl
    · exact mem_roughPrimeUniverse_prime hp
    · exact mem_roughPrimeUniverse_prime hq
  have hμ : ArithmeticFunction.moebius (p*q) = 1 := by
    simpa using moebius_list_prod_eq_negOnePow_length [p,q] (by simp [hlt.ne']) hm
  have hu := (pair_in_universe hp hq hlt).1
  by_cases hk : keep [p] = true
  · have hr := (raw_pair_iff keep hp hq hlt).mpr hk
    simp [coefficient,hu,hμ,outer_of_raw keep tag N cap w z tau hr,hk]
  · have ho : ¬ outer keep tag N cap w z tau (p*q) := by
      rintro ⟨d,hd⟩
      obtain ⟨hc,hr⟩ := mem_inter.mp hd
      have hlen : d.primeFactorsList.length = 2 := by
        rw [cell_rank_preserved tag N cap w z tau hc]
        exact (pair_factors p q (mem_roughPrimeUniverse_prime hp) (mem_roughPrimeUniverse_prime hq)).length_eq
      obtain ⟨r,s,hs,hrU,hsU,_,rfl⟩ := universe_pair (mem_filter.mp hc).1 hlen
      have ht := htag r s p q hs hlt hrU hsU hp hq (cell_frozen_tag tag N cap w z tau hc)
      exact hk (ht ▸ (raw_pair_iff keep hrU hsU hs).mp hr)
    simp [coefficient,hu,hμ,ho,hk]

/-- The rank-two slice of the literal upper tagged carrier. -/
def rankTwoModuli (N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  smallRoughModuli (actualSmallRosserSupport N cap w)
    ((«universe» N cap w z).filter fun d => d.primeFactorsList.length = 2)

def admitted (N cap : ℕ) (w z : ℝ) (keep : List ℕ → Bool) : Finset ℕ :=
  (roughPrimeUniverse N cap w z).toFinset.filter fun p => keep [p] = true

open VariableEnvelope (extendedFirstStop)
open private unorderedThird_singleton_admissible_iff from ImbalancedChen.HistoricalUnorderedThirdGeometry

/-- The literal two tests at the historical first prefix, before any
later finite cap is read. -/
def historicalFirstTests (e : ℝ) (m N p : ℕ) : Prop :=
  ordinaryRosserPrefixAdmissible false ((N : ℝ)^HistoricalThirdCoarse.initial e) [p] ∧
    HistoricalThirdCoarse.firstStop e m N [p]

private theorem historicalFirstTests_of_le {e : ℝ} {m N p q : ℕ}
    (he : 0 ≤ e) (hN : 1 < N) (hq : 0 < q) (hqp : q ≤ p)
    (hp : historicalFirstTests e m N p) : historicalFirstTests e m N q := by
  have hp₀ := hq.trans_le hqp
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  have hlog := (Real.log_pos hN').le
  have hcube := (unorderedThird_singleton_admissible_iff _ p hp₀).mp hp.1
  refine ⟨(unorderedThird_singleton_admissible_iff _ q hq).mpr
    ((pow_le_pow_left₀ (Nat.cast_nonneg q) (Nat.cast_le.mpr hqp) 3).trans_lt hcube),?_⟩
  let coord (r : ℕ) := Real.log (r : ℝ) / Real.log N
  have hqp' : coord q ≤ coord p := div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hq) (Nat.cast_le.mpr hqp)) hlog
  have hq₀ : 0 ≤ coord q := div_nonneg (Real.log_natCast_nonneg _) hlog
  obtain ⟨i,_,hpi,hstop⟩ := hp.2
  change coord p < logPrimeMeshPoint 0 (19/96) m (i.val+1) at hpi
  have hqz : coord q < (19/96 : ℝ) :=
    hqp'.trans_lt (hpi.trans_le (hstop.trans (by unfold extendedFirstStop; linarith)))
  obtain ⟨j,hjlo,hjhi⟩ := exists_logPrimeMeshInterval 0 (19/96 : ℝ) m ⟨hq₀,hqz⟩
  have hmono := logPrimeMeshPoint_mono (by norm_num : (0 : ℝ) ≤ 19/96) m
  have hji : j.val ≤ i.val := by
    by_contra hn
    exact hpi.not_ge ((hmono (show i.val+1 ≤ j.val by omega)).trans (hjlo.trans hqp'))
  exact ⟨j,hjlo,hjhi,(hmono (Nat.succ_le_succ hji)).trans hstop⟩

/-- In the positive rank-two branch the unchanged tagged coefficient
has the symmetric tensor of the actual admitted prime set, with the
original positive small attachment. The squarefree test is on the
complete modulus. -/
theorem signed_rankTwo_eq_tensor {N cap : ℕ} {w z tau L : ℝ}
    {keep : List ℕ → Bool} {tag : ℕ → List Bool}
    (htag : preservesFirst N cap w z keep tag)
    (hdown : ∀ p ∈ admitted N cap w z keep, ∀ q ∈ roughPrimeUniverse N cap w z,
      q ≤ p → q ∈ admitted N cap w z keep)
    (F : ℕ → ℂ) :
    let S := actualSmallRosserSupport N cap w
    let P := admitted N cap w z keep
    let β := actualSmallRosserPlus N cap w L
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    (∑ q ∈ rankTwoModuli N cap w z, (ρ q : ℂ) * F q) =
      (1/2 : ℂ) * ∑ a ∈ S, ∑ p ∈ P, ∑ q ∈ P,
        if Squarefree (p*q) then (β a : ℂ) * F (a*(p*q)) else 0 := by
  intro S P β ρ
  let R := («universe» N cap w z).filter fun d => d.primeFactorsList.length = 2
  let C := (orderedPairs P).image fun p => p.1*p.2
  have hP (p : ℕ) (hp : p ∈ P) : p ∈ roughPrimeUniverse N cap w z :=
    List.mem_toFinset.mp (mem_filter.mp hp).1
  have hPprime (p : ℕ) (hp : p ∈ P) := mem_roughPrimeUniverse_prime (hP p hp)
  have hC : C ⊆ R := by
    intro d hd
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hlt⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨(pair_in_universe (hP p hp) (hP q hq) hlt).1,
      (pair_factors p q (hPprime p hp) (hPprime q hq)).length_eq⟩
  have hcoeff (a d : ℕ) (ha : a ∈ S) (hd : d ∈ R) :
      ρ (a*d) = if d ∈ C then β a else 0 := by
    obtain ⟨hu,hlen⟩ := mem_filter.mp hd
    obtain ⟨p,q,hlt,hp,hq,_,rfl⟩ := universe_pair hu hlen
    change P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L (a*(p*q)) = _
    rw [P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L ha hu,
      coefficient_pair htag hp hq hlt]
    have htest : p*q ∈ C ↔ keep [p] = true := by
      constructor
      · intro hc
        obtain ⟨⟨r,s⟩,hrs,heq⟩ := mem_image.mp hc
        obtain ⟨hmem,hsr⟩ := mem_filter.mp hrs
        obtain ⟨hr,hs⟩ := mem_product.mp hmem
        have hpq := (pair_factors p q (mem_roughPrimeUniverse_prime hp) (mem_roughPrimeUniverse_prime hq))
        have hrs := (pair_factors r s (hPprime r hr) (hPprime s hs))
        have hprod : r*s = p*q := heq
        rw [hprod] at hrs
        have he := (hpq.symm.trans hrs).eq_of_pairwise
          (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab)
          (List.pairwise_pair.mpr hlt.le) (List.pairwise_pair.mpr hsr.le)
        have : p = r := (List.cons.inj he).1
        simpa only [this] using (mem_filter.mp hr).2
      · intro hk
        have hpP : p ∈ P := mem_filter.mpr ⟨List.mem_toFinset.mpr hp,hk⟩
        exact mem_image.mpr ⟨(p,q), mem_filter.mpr
          ⟨mem_product.mpr ⟨hpP,hdown _ hpP _ hq hlt.le⟩,hlt⟩,rfl⟩
    by_cases hk : keep [p] = true <;> simp [hk,htest,β]
  have hsupp := smallRough_mul_injOn (small := S) (rough := R)
    (fun a ha => actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
    (fun d hd => P2LowerFiniteCellRounding.universe_rough N cap w z (mem_filter.mp hd).1)
  change (∑ q ∈ smallRoughModuli S R, (ρ q : ℂ) * F q) = _
  rw [smallRoughModuli, sum_image hsupp, smallRoughPairs, sum_product]
  calc
    _ = ∑ a ∈ S, ∑ d ∈ C, (β a : ℂ) * F (a*d) := by
      refine sum_congr rfl fun a ha => ?_
      calc
        _ = ∑ d ∈ R, if d ∈ C then (β a : ℂ) * F (a*d) else 0 := by
          refine sum_congr rfl fun d hd => ?_
          rw [hcoeff a d ha hd]
          split_ifs <;> simp
        _ = _ := by
          rw [← sum_filter, show (R.filter fun d => d ∈ C) = C from by
            ext d
            simp only [mem_filter]
            exact ⟨And.right, fun hd => ⟨hC hd, hd⟩⟩]
    _ = ∑ a ∈ S, ∑ pq ∈ orderedPairs P, (β a : ℂ) * F (a*(pq.1*pq.2)) := by
      refine sum_congr rfl fun a _ => ?_
      change (∑ d ∈ (orderedPairs P).image (fun p => p.1*p.2), (β a : ℂ) * F (a*d)) = _
      rw [sum_image (ordered_product_inj hPprime)]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => ordered_eq_half_squarefree P hPprime
        (fun d => (β a : ℂ) * F (a*d))
open Filter Part3 P3BActualMediumFamily P3BActualSmoothCarrierWidening P5Z.HBRightClosedDyadicRoles
open P5Z.ActualCompactWordMediumReturn P5Z.U1011OriginalFifteenMediumNumericGates
open Part3.M001.F041Drappeau20261203 MeasureTheory
open private factorTest from ImbalancedChen.P3BActualCompactWordMediumReturn
open private numeric_rankTwo from ImbalancedChen.P3BActualCompactRankTwoMedium
open private Row.atom_product_mem_widened from ImbalancedChen.P3BActualMediumAtomSum

private def attachedWeight (N cap : ℕ) (w L : ℝ) (P : Finset ℕ) : ℕ → ℝ :=
  smallRoughRho (actualSmallRosserSupport N cap w) P (fun _ => 1)
    (actualSmallRosserMinus N cap w L) (actualSmallRosserPlus N cap w L)

private theorem prime_rough {N cap p : ℕ} {w z : ℝ}
    (hp : p ∈ roughPrimeUniverse N cap w z) : RoughPrimeSupportedAt w p := by
  have hprime := mem_roughPrimeUniverse_prime hp
  refine ⟨hprime.ne_zero,?_⟩
  intro r hr
  rw [hprime.primeFactors,mem_singleton] at hr
  exact hr.symm ▸ mem_roughPrimeUniverse_lower hp

private theorem attached_value {N cap a p : ℕ} {w z L : ℝ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p ∈ roughPrimeUniverse N cap w z)
    (ha : a ∈ actualSmallRosserSupport N cap w) (hp : p ∈ P) :
    attachedWeight N cap w L P (a*p) = actualSmallRosserPlus N cap w L a := by
  unfold attachedWeight
  rw [smallRoughRho_mul (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt N cap w h)
    (fun p h => prime_rough (hP p h)) _ _ _ ha hp]
  norm_num [smallRoughPairCoefficient,signAttachedCoefficient]

private theorem attached_active {N cap b : ℕ} {w z L : ℝ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p ∈ roughPrimeUniverse N cap w z)
    (hb : attachedWeight N cap w L P b ≠ 0) :
    b ∈ smallRoughModuli (actualSmallRosserSupport N cap w) P ∧
      |attachedWeight N cap w L P b| ≤ 1 ∧ 0 < b ∧ b.Coprime N ∧
      ∃ a p : ℕ, b = a*p ∧
        a ∈ actualSmallRosserSupport N cap w ∧ (a : ℝ) < L ∧ p ∈ P := by
  have hm : b ∈ smallRoughModuli (actualSmallRosserSupport N cap w) P := by
    by_contra hn
    exact hb (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
  obtain ⟨⟨a,p⟩,hap,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hp⟩ := mem_product.mp hap
  rw [attached_value hP ha hp] at hb ⊢
  have hpU := hP p hp
  have hprime := mem_roughPrimeUniverse_prime hpU
  exact ⟨hm,actualSmallRosserPlus_abs_le_one _ _ _ _ _,Nat.mul_pos (Nat.pos_of_mem_divisors ha) hprime.pos,
    (actualSmallRosserSupport_coprime_target N cap w ha).mul_left
      (hprime.coprime_iff_not_dvd.mpr (mem_roughPrimeUniverse_not_dvd hpU)),
    a,p,rfl,ha,(actualSmallRosserPlus_active hb).2.1,hp⟩

private theorem tensor_attach {N cap : ℕ} {w z L : ℝ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p ∈ roughPrimeUniverse N cap w z) (F : ℕ → ℂ) :
    let S := actualSmallRosserSupport N cap w
    let B := smallRoughModuli S P
    let β := actualSmallRosserPlus N cap w L
    (∑ a ∈ S, ∑ p ∈ P, ∑ q ∈ P,
      if Squarefree (p*q) then (β a : ℂ) * F (a*(p*q)) else 0) =
      ∑ p ∈ P, ∑ b ∈ B,
        if Squarefree (p*b) then (attachedWeight N cap w L P b : ℂ) * F (p*b) else 0 := by
  intro S B β
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  unfold B smallRoughModuli
  rw [sum_image (smallRough_mul_injOn
    (fun a ha => actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
    (fun q hq => prime_rough (hP q hq))), smallRoughPairs,sum_product]
  refine sum_congr rfl fun a ha => sum_congr rfl fun q hq => ?_
  have hrp := prime_rough (hP p hp)
  have hrq := prime_rough (hP q hq)
  have hr : RoughPrimeSupportedAt w (p*q) := by
    refine ⟨mul_ne_zero hrp.1 hrq.1,fun l hl => ?_⟩
    have h := Nat.mem_primeFactors.mp hl
    rcases h.1.dvd_mul.mp h.2.1 with h | h'
    · exact hrp.2 l (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hl,h,hrp.1⟩)
    · exact hrq.2 l (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hl,h',hrq.1⟩)
  have hsf : Squarefree (a*(p*q)) ↔ Squarefree (p*q) :=
    (Nat.squarefree_mul (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha) hr)).trans
        (and_iff_right (actualSmallRosserSupport_squarefree N cap w ha))
  rw [attached_value hP ha hq, show p*(a*q) = a*(p*q) by ac_rfl]
  by_cases hs : Squarefree (p*q)
  · simp [β,hs,hsf.mpr hs]
  · simp [hs,show ¬Squarefree (a*(p*q)) from fun h => hs (hsf.mp h)]

set_option maxHeartbeats 1800000 in
/-- The F041 estimate on the actual rank-two upper tagged discrepancy.
First-prefix preservation is the only read of the finite tag used in
the estimate. The moving residue and both source frequencies are those
of the given F040 owner. -/
theorem eventually_tagged_rankTwo_owner_saving
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω ell : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ / 2000) / 200)
    (hgap : 1 / (1 + κ) < 1 - trim - width)
    (hω : 0 < ω) (hell : ell ≤ 1/384)
    (cap : ℕ → ℕ) (tau : ℝ) (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N → preservesFirst N (cap N) ((N : ℝ)^ω) ((N : ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N → ∀ p ∈ roughPrimeUniverse N (cap N) ((N : ℝ)^ω) ((N : ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1 / 4 : ℝ) ((((ζ / 2000) / 280) / 8) / (44 * (κ + 120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^thirdPrefixRho
      let L := (N : ℝ)^ell
      let Q := rankTwoModuli N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      ∀ s : Row K b trim width ζ, s.N = N → ∀ owner ∈ s.ownerBank,
        ‖∑ q ∈ Q, (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q‖ ≤
          D * N / Real.log N ^ A := by
  obtain ⟨D,hD,hSave⟩ := eventually_actual_squarefree_tensor_saving K hK (b := b)
    hwidth hζ hζmax hκ hκmax hgap hω J hJ t khol RM RH lambda RE inputs A
  obtain ⟨Ns,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK (b := b)
    hwidth hκ hζ hgap
  refine ⟨D/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),eventually_ge_atTop Ns,hSave] with N hN hNs hSave
  intro w z L Q ρ s hNs' owner ho
  obtain ⟨v,hvN,hv⟩ := s.ownerAtom_in_family ho
  have hvN' := hvN.trans hNs'
  obtain ⟨_,_,hLarge,_,hHi,hUlo,hUhi,_,_,_⟩ := hSrc ⟨v,hvN'.symm ▸ hNs⟩
  have hres : v.atom.residue.natAbs = N := by rw [v.atom_residue,Int.natAbs_natCast,hvN']
  change (v.atom.residue.natAbs : ℝ) ≤ v.atom.scale^(1+κ) at hHi
  rw [hres] at hHi
  have hx : 1 < v.atom.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hLarge
  let P := admitted N (cap N) w z (keep N)
  let B := smallRoughModuli (actualSmallRosserSupport N (cap N) w) P
  let f (p : ℕ) : ℂ := if p ∈ P then 1 else 0
  let g (b : ℕ) : ℂ := attachedWeight N (cap N) w L P b
  let u (c : ℕ) : ℂ := if c = 1 then 1 else 0
  let Y := (N : ℝ)^(77/384 : ℝ)
  have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hz : 1 ≤ z := Real.one_le_rpow hN'.le (by norm_num [thirdPrefixRho])
  have hY : 1 ≤ Y := Real.one_le_rpow hN'.le (by norm_num)
  have hzY : z*Y < N := by
    change (N : ℝ)^thirdPrefixRho * (N : ℝ)^(77/384 : ℝ) < N
    rw [← Real.rpow_add (zero_lt_one.trans hN')]
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hN'
      (show thirdPrefixRho + 77/384 < (1 : ℝ) by norm_num [thirdPrefixRho])
  have hP (p : ℕ) (hp : p ∈ P) := List.mem_toFinset.mp (mem_filter.mp hp).1
  have hf (p : ℕ) : ‖f p‖ ≤ 1 := by unfold f; split_ifs <;> simp
  have hg (b : ℕ) : ‖g b‖ ≤ 1 := by
    by_cases hb : g b = 0
    · simp [hb]
    · have hg : attachedWeight N (cap N) w L P b ≠ 0 := fun hz => hb (by simp [g,hz])
      simpa only [g,Complex.norm_real,Real.norm_eq_abs] using (attached_active hP hg).2.1
  have hu (c : ℕ) : ‖u c‖ ≤ 1 := by unfold u; split_ifs <;> simp
  have hfu (p : ℕ) (hp : f p ≠ 0) : p ∈ P ∧ 0 < p ∧ p.Coprime N ∧ (p : ℝ) ≤ z := by
    have hm : p ∈ P := by_contra (fun hn => hp (if_neg hn))
    have hpU := hP p hm
    have hprime := mem_roughPrimeUniverse_prime hpU
    exact ⟨hm,hprime.pos,hprime.coprime_iff_not_dvd.mpr (mem_roughPrimeUniverse_not_dvd hpU),
      (mem_roughPrimeUniverse_upper hpU).le⟩
  have huu (c : ℕ) (hc : u c ≠ 0) : c ∈ ({1} : Finset ℕ) ∧ 0 < c ∧ c.Coprime N ∧ (c : ℝ) ≤ 1 := by
    have hc₁ : c = 1 := by_contra (fun hn => hc (if_neg hn))
    simp [hc₁]
  have hgu (b : ℕ) (hb : g b ≠ 0) :
      b ∈ B ∧ 0 < b ∧ b.Coprime N ∧ (b : ℝ) ≤ Y ∧
        ∃ a p : ℕ, b = a*p ∧ a ∈ actualSmallRosserSupport N (cap N) w ∧ p ∈ P := by
    have hb' : attachedWeight N (cap N) w L P b ≠ 0 := fun hz => hb (by simp [g,hz])
    obtain ⟨hm,_,hb₀,hco,a,p,rfl,ha,hal,hp⟩ := attached_active hP hb'
    have hsize : ((a*p : ℕ) : ℝ) ≤ Y := by
      rw [Nat.cast_mul]
      calc
        _ ≤ L*z := mul_le_mul hal.le (mem_roughPrimeUniverse_upper (hP p hp)).le
          (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        _ = (N : ℝ)^(ell + thirdPrefixRho) := (Real.rpow_add (zero_lt_one.trans hN') _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN'.le (by norm_num [thirdPrefixRho] at hell ⊢; linarith)
    exact ⟨hm,hb₀,hco,hsize,a,p,rfl,ha,hp⟩
  have hprod (p b : ℕ) (hp : f p ≠ 0) (hb : g b ≠ 0) :
      p*b ∈ Icc 1 N ∧ ∃ a d : ℕ, p*b = a*d ∧ Squarefree a ∧
        ∀ l : ℕ, l.Prime → l ∣ d → (N : ℝ)^ω ≤ (l : ℝ) := by
    obtain ⟨hpM,hp₀,_,hpz⟩ := hfu p hp
    obtain ⟨_,hb₀,_,hbY,a,r,hbr,ha,hr⟩ := hgu b hb
    have hsize : (p : ℝ)*b ≤ N :=
      (mul_le_mul hpz hbY (Nat.cast_nonneg _) (zero_le_one.trans hz)).trans hzY.le
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hp₀ hb₀,by exact_mod_cast hsize⟩,
      a,p*r,by rw [hbr]; ac_rfl,actualSmallRosserSupport_squarefree _ _ _ ha,?_⟩
    intro l hl hd
    rcases hl.dvd_mul.mp hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hl (mem_roughPrimeUniverse_prime (hP p hpM))).mp hd]
      exact mem_roughPrimeUniverse_lower (hP p hpM)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (mem_roughPrimeUniverse_prime (hP r hr))).mp hd]
      exact mem_roughPrimeUniverse_lower (hP r hr)
  have hSource (n : ℕ) (hn : n ∈ v.atom.alphaCarrier) (m : ℕ) (hm : m ∈ v.atom.betaCarrier)
      (hne : v.atom.alpha n * v.atom.beta m ≠ 0) :
      n*m ∈ Icc 1 ⌈4096 * (Real.exp width * (N : ℝ))⌉₊ := by
    rw [hv] at hn hm hne
    rw [← hNs']
    exact Row.atom_product_mem_widened s (hNs'.symm ▸ hN) hwidth owner n m hn hm hne
  have hNum := numeric_rankTwo hx hζ hζmax rfl hκmax hUlo hUhi hz hY le_rfl le_rfl hHi
  let W := ∑ p ∈ P, ∑ b ∈ B, if Squarefree (p*b) then g b * v.atom.discrepancy (p*b) else 0
  have hW : ‖W‖ ≤ D*N / Real.log N ^ A := by
    by_cases hBig : v.atom.scale^(1/5 : ℝ) ≤ v.atom.U
    · have hm : ‖factorTest P B {1} f g u v.atom‖ ≤ D*N / Real.log N ^ A :=
        hSave v hvN' hSource P B {1} f g u z Y 1 hz hY le_rfl (by simpa only [mul_one] using hzY)
          (by simpa only [if_pos hBig] using hNum) (fun q => ⟨hf q,hg q,hu q⟩)
          hfu (fun q hq => ⟨(hgu q hq).1,(hgu q hq).2.1,(hgu q hq).2.2.1,(hgu q hq).2.2.2.1⟩) huu
          (fun a b c habc => by
            obtain ⟨⟨ha,hb⟩,hc⟩ := mul_ne_zero_iff.mp habc |>.imp_left mul_ne_zero_iff.mp
            have hc₁ := mem_singleton.mp (huu c hc).1
            simpa only [hc₁,mul_one] using hprod a b ha hb)
      have heq : factorTest P B {1} f g u v.atom = W := by
        unfold factorTest W
        refine sum_congr rfl fun p hp => sum_congr rfl fun b _ => ?_
        by_cases hs : Squarefree (p*b) <;> simp [u,f,hp,hs]
      rwa [heq] at hm
    · have hm : ‖factorTest {1} B P u g f v.atom‖ ≤ D*N / Real.log N ^ A :=
        hSave v hvN' hSource {1} B P u g f 1 Y z le_rfl hY hz (by simpa only [one_mul,mul_comm] using hzY)
          (by simpa only [if_neg hBig] using hNum) (fun q => ⟨hu q,hg q,hf q⟩)
          huu (fun q hq => ⟨(hgu q hq).1,(hgu q hq).2.1,(hgu q hq).2.2.1,(hgu q hq).2.2.2.1⟩) hfu
          (fun a b c habc => by
            obtain ⟨⟨ha,hb⟩,hc⟩ := mul_ne_zero_iff.mp habc |>.imp_left mul_ne_zero_iff.mp
            have ha₁ := mem_singleton.mp (huu a ha).1
            simpa only [ha₁,one_mul,mul_comm b c] using hprod c b hc hb)
      have heq : factorTest {1} B P u g f v.atom = W := by
        unfold factorTest W
        rw [sum_singleton,sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun b _ => ?_
        rw [show (1 : ℕ)*b*p = p*b by simp [mul_comm]]
        by_cases hs : Squarefree (p*b) <;> simp [u,f,hp,hs]
      rwa [heq] at hm
  have hdown : ∀ p ∈ P, ∀ q ∈ roughPrimeUniverse N (cap N) w z, q ≤ p → q ∈ P := by
    intro p hp q hq hqp
    have ht := (hfirst N hN p (hP p hp)).mp (mem_filter.mp hp).2
    have hqT := historicalFirstTests_of_le he (by omega : 1 < N)
      (mem_roughPrimeUniverse_prime hq).pos hqp ht
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr hq,(hfirst N hN q hq).mpr hqT⟩
  have hEq : (∑ q ∈ Q, (ρ q : ℂ) * v.atom.discrepancy q) = (1/2 : ℂ)*W :=
    (signed_rankTwo_eq_tensor (htag N hN) hdown v.atom.discrepancy).trans
      (congrArg ((1/2 : ℂ) * ·) (tensor_attach P hP v.atom.discrepancy))
  rw [← hv,hEq,norm_mul,Complex.norm_div]
  norm_num
  exact (mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring)

open P5Z.ActualComputedWLocalScale P5Z.ActualHBMediumBranchPartition
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion P3BActualSmoothNoMediumGeometry

/-- The two paid strata are disjoint by construction. Short rank-two
moduli are included in the rank-two part exactly once. -/
def paidModuli (N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  rankTwoModuli N cap w z ∪
    (P3BActualTaggedShortMedium.shortModuli N cap w z \ rankTwoModuli N cap w z)

/-- On the same upper tagged coefficient, the original Medium return
covers every short modulus and every rough-rank-two modulus. The
remaining term is restricted to longer moduli of rough rank at least
three. -/
theorem eventually_tagged_paid_occupied_medium_modes
    (A K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ alpha a ω ell : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hreserve : trim + width < κ / (4*(1+κ)))
    (hshort : 18*ζ < a) (hgapExponent : a < alpha)
    (hgap : 2*width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (hω : 0 < ω) (hell : ell ≤ 1/384)
    (cap : ℕ → ℕ) (tau : ℝ) (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (htag : ∀ N : ℕ, 2 ≤ N → preservesFirst N (cap N) ((N : ℝ)^ω) ((N : ℝ)^thirdPrefixRho) (keep N) (tag N))
    {e : ℝ} {m : ℕ} (he : 0 ≤ e)
    (hfirst : ∀ N : ℕ, 2 ≤ N → ∀ p ∈ roughPrimeUniverse N (cap N) ((N : ℝ)^ω) ((N : ℝ)^thirdPrefixRho),
      keep N [p] = true ↔ historicalFirstTests e m N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1 / 4 : ℝ) ((((ζ / 2000) / 280) / 8) / (44 * (κ + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^thirdPrefixRho
      let L := (N : ℝ)^ell
      let Q := paidModuli N (cap N) w z
      let ρ := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N) N (cap N) w z tau L
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
        (witness : Fin 2 → Fin (N+1)), pair ∈ blockPairBank N order →
        blockPairWeight K b trim width N j order pair witness ≠ 0 →
        ∀ pos : ℕ, firstMedium (originalLower (completeChartScale j) ζ)
          (originalUpper (completeChartScale j) ζ) (pair.1 ++ pair.2) = some pos →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1+Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D*N / Real.log N ^ A := by
  let T (N : ℕ) := rankTwoModuli N (cap N) ((N : ℝ)^ω) ((N : ℝ)^thirdPrefixRho)
  let S (N : ℕ) := P3BActualTaggedShortMedium.shortModuli N (cap N)
    ((N : ℝ)^ω) ((N : ℝ)^thirdPrefixRho) \ T N
  let ρ (N : ℕ) := P4AUpperTaggedBetaAttachment.rho (keep N) (tag N)
    N (cap N) ((N : ℝ)^ω) ((N : ℝ)^thirdPrefixRho) tau ((N : ℝ)^ell)
  have hS (N : ℕ) (_ : 2 ≤ N) (q : ℕ) (hq : q ∈ S N) :
      0 < q ∧ q.Coprime N ∧ |ρ N q| ≤ 1 ∧ (q : ℝ) ≤ (N : ℝ)^(21/100 : ℝ) := by
    obtain ⟨hp,hcut⟩ := mem_filter.mp (Finset.mem_sdiff.mp hq).1
    exact ⟨Nat.pos_of_ne_zero (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hp).ne_zero,
      P4AUpperTaggedBetaAttachment.support_coprime_target _ _ _ _ hp,
      P4AUpperTaggedBetaAttachment.rho_abs_le_one _ _ _ _ _ _ _ _ _,hcut⟩
  have hmove : 1 / (1 + κ) < 1 - trim - width := by
    have hm := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + κ))).mp hreserve
    exact (div_lt_iff₀ (by positivity : 0 < 1 + κ)).mpr (by nlinarith only [hm,hκ])
  obtain ⟨D₀,hD₀,hSmall⟩ := eventually_short_moduli_occupied_retained_modes A K hK hζ hζmax
    hb hwidth hκ hκmax hreserve hshort hgapExponent hgap S ρ hS J hJ
    t khol RM RH lambda RE inputs
  obtain ⟨D₂,hD₂,hTwo⟩ := eventually_tagged_rankTwo_owner_saving K hK (b := b) hwidth hζ hζmax
    hκ hκmax hmove hω hell cap tau keep tag htag he hfirst J hJ t khol RM RH lambda RE inputs (A+2)
  refine ⟨36*13*D₂+D₀,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,hSmall,hTwo,
    eventually_occupied_medium_mode_error_eq_atom_sum K hb hwidth hζ hshort hgapExponent hgap]
    with N hN hlog hSmall hTwo hRows
  intro w z L Q rho j order pair witness hbank hocc pos hp xi hxi
  let seed : MediumAtom :=
    ⟨1,1,1,1,1,N,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  obtain ⟨s,hsn,_,_,_,_,_,_,hcard,heq⟩ := hRows j order pair witness hbank hocc pos hp xi hxi seed
  let err (U : Finset ℕ) :=
    finiteProductSignedError (widenedCarrier width N) U N (fun q => (rho q : ℂ))
      (modeBlockMass K N j order pair xi)
  have hsum : ‖∑ owner ∈ s.ownerBank, ∑ q ∈ T N, (rho q : ℂ) * (s.ownerAtom owner).discrepancy q‖ ≤
      13 * (D₂*N / Real.log N ^ (A+2)) := by
    calc
      _ ≤ ∑ _owner ∈ s.ownerBank, D₂ * (N : ℝ) / Real.log N ^ (A+2) :=
        (norm_sum_le _ _).trans (sum_le_sum fun owner ho => hTwo s hsn owner ho)
      _ = (s.ownerBank.card : ℝ) * (D₂*N / Real.log N ^ (A+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hs := modeScalar_norm_le_log_sq s (hsn.symm ▸ hN) (hsn.symm ▸ hlog)
  rw [hsn] at hs
  have ht : ‖err (T N)‖ ≤ 36*13*D₂*N / Real.log N ^ A := by
    change ‖finiteProductSignedError _ (T N) _ _ _‖ ≤ _
    rw [heq (T N) (fun q => (rho q : ℂ)),norm_mul]
    calc
      _ ≤ (36*Real.log N^2) * (13 * (D₂*N / Real.log N ^ (A+2))) :=
        mul_le_mul hs hsum (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have hboundSmall : ‖err (S N)‖ ≤ D₀*N / Real.log N ^ A :=
    hSmall j order pair hbank ⟨witness,hocc⟩ xi hxi
  have hsplit : err Q = err (T N) + err (S N) := by
    change err (T N ∪ S N) = _
    unfold err finiteProductSignedError
    rw [sum_union]
    exact Finset.disjoint_left.mpr fun q hq hs => (Finset.mem_sdiff.mp hs).2 hq
  change ‖err Q‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖err (T N)‖ + ‖err (S N)‖ := norm_add_le _ _
    _ ≤ 36*13*D₂*N / Real.log N ^ A + D₀*N / Real.log N ^ A := add_le_add ht hboundSmall
    _ = _ := by ring

/-- Outside the paid union, every nonzero physical modulus has its
original small factor times a rough word of rank at least three.
This is the remaining Medium support for the upper tagged compiler. -/
theorem nonpaid_active_factors {N cap q : ℕ} (hN : 2 ≤ N)
    {w tau ell : ℝ} (hell : ell ≤ 1/1000)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (hq : q ∈ P4AUpperTaggedBetaAttachment.support N cap w ((N : ℝ)^(19/96 : ℝ)))
    (hne : P4AUpperTaggedBetaAttachment.rho keep tag N cap w
      ((N : ℝ)^(19/96 : ℝ)) tau ((N : ℝ)^ell) q ≠ 0)
    (hnot : q ∉ paidModuli N cap w ((N : ℝ)^(19/96 : ℝ))) :
    let z := (N : ℝ)^(19/96 : ℝ)
    ∃ a ∈ actualSmallRosserSupport N cap w, ∃ d ∈ «universe» N cap w z,
      q = a*d ∧ (a : ℝ) < (N : ℝ)^ell ∧ 3 ≤ d.primeFactorsList.length := by
  intro z
  have hn₂ : q ∉ rankTwoModuli N cap w z := fun h => hnot (mem_union_left _ h)
  have hn₀ : q ∉ P3BActualTaggedShortMedium.shortModuli N cap w z := fun h =>
    hnot (mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hn₂⟩))
  obtain ⟨a,ha,d,hd,heq,hL,hr⟩ :=
    P3BActualTaggedShortMedium.nonshort_active_factors hN hell keep tag hq hne hn₀
  refine ⟨a,ha,d,hd,heq,hL,?_⟩
  by_contra hn
  have htwo : d.primeFactorsList.length = 2 := by omega
  exact hn₂ (mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,mem_filter.mpr ⟨hd,htwo⟩⟩,heq.symm⟩)


end
end ImbalancedChen.P3BActualTaggedRankTwo
