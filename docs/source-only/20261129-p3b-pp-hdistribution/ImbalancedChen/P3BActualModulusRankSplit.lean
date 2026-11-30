import ImbalancedChen.P3BActualAttachedCoarseCap
import ImbalancedChen.Part3ActualCompactAllRankSupport
import ImbalancedChen.Part3ActualSmallAttachmentSupport
import Batteries.Tactic.OpenPrivate

/-! F042: the actual upper coefficient is partitioned by rough rank,
before any discrepancy or medium slot is evaluated. Low rank lies
strictly below one half; the high-rank list and square tests are the
original causal frontier, including the inactive fallback. -/
namespace ImbalancedChen.P3BActualModulusRankSplit

noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology ArithmeticFunction
open Part3 P3BActualAttachedCoarseCap Part3.ActualAttachedRoughFrontier
open Part3.ActualCompactAllRankSupport
open Part3.ActualCompactInitialSupport
open Part3.ActualSmallAttachmentSupport
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

def roughCarrier (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  fixedRoughSupport (actualExtendedThirdCompactUpperPolicy e h mesh N false)
    N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)

def smallCarrier (epsilon : ℝ) (N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  actualSmallRosserSupport N (cap N) ((N:ℝ)^(epsilon^2))

def rho (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) (q : ℕ) : ℝ :=
  attachedUpperCoefficient 1 thirdPrefixRho epsilon
    (fun T => actualExtendedThirdCompactUpperPolicy e h mesh T false) cap N q

def rankPairs (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) (k : ℕ) :
    Finset (ℕ × ℕ) :=
  (smallCarrier epsilon N cap ×ˢ roughCarrier e h epsilon mesh N cap).filter
    (fun t => t.2.primeFactors.card = k ∧ rho e h epsilon mesh N cap (t.1*t.2) ≠ 0)

private theorem rough_product_bounds (e h epsilon : ℝ) (mesh N : ℕ)
    (cap : ℕ → ℕ) {d : ℕ} (hd : d ∈ roughCarrier e h epsilon mesh N cap) :
    ((N:ℝ)^(epsilon^2))^d.primeFactors.card ≤ (d:ℝ) ∧
      (d:ℝ) ≤ ((N:ℝ)^thirdPrefixRho)^d.primeFactors.card := by
  have hsf := fixedRoughSupport_squarefree _ _ _ _ _ hd
  have hprod : (∏ p ∈ d.primeFactors, (p:ℝ)) = (d:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  constructor
  · rw [←hprod,←Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      exact (fixedRoughSupport_roughPrimeSupportedAt _ _ _ _ _ hd).2 p hp
  · rw [←hprod,←Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      exact (mem_roughPrimeUniverse_upper (fixedRoughSupport_primeFactors_mem _ _ _ _ _ hd hp)).le

/-- The physical coefficient at a displayed small/rough pair keeps
its actual sign and the actual active small support. -/
theorem rho_at_pair
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) {s d : ℕ}
    (hs : s ∈ smallCarrier epsilon N cap)
    (hd : d ∈ roughCarrier e h epsilon mesh N cap) :
    rho e h epsilon mesh N cap (s*d) =
      ((-1:ℝ)^d.primeFactors.card) *
        (if 0 ≤ (-1:ℝ)^d.primeFactors.card then
          actualSmallRosserPlus N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^epsilon) s
        else actualSmallRosserMinus N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^epsilon) s) := by
  have hsf := fixedRoughSupport_squarefree _ _ _ _ _ hd
  have hc : fixedRoughCoefficient (actualExtendedThirdCompactUpperPolicy e h mesh N false)
      N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) d =
        (-1:ℝ)^d.primeFactors.card := by
    unfold fixedRoughCoefficient oddFirstExitRetainedCoefficient
    have hmem : d ∈ oddFirstExitRetainedModuli (actualExtendedThirdCompactUpperPolicy e h mesh N false)
        (fun _ => 1) (roughPrimeUniverse N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)) := hd
    rw [if_pos hmem,ArithmeticFunction.moebius_apply_of_squarefree hsf]
    have hcard : d.primeFactors.card=d.primeFactorsList.length := by
      rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup hsf.nodup_primeFactorsList]
    rw [hcard]
    norm_cast
  unfold rho attachedUpperCoefficient actualSmallRoughRho
  simp only [one_mul]
  rw [smallRoughRho_mul
    (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ h)
    (fun _ h => fixedRoughSupport_roughPrimeSupportedAt _ _ _ _ _ h)
    _ _ _ hs hd]
  simp only [smallRoughPairCoefficient,signAttachedCoefficient,hc]

private theorem small_bound_of_active_pair
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) {s d : ℕ}
    (hs : s ∈ smallCarrier epsilon N cap)
    (hd : d ∈ roughCarrier e h epsilon mesh N cap)
    (hne : rho e h epsilon mesh N cap (s*d) ≠ 0) :
    (s:ℝ) < (N:ℝ)^epsilon := by
  rw [rho_at_pair e h epsilon mesh N cap hs hd] at hne
  have hb := (mul_ne_zero_iff.mp hne).2
  split_ifs at hb
  · exact (actualSmallRosserPlus_active hb).2.1
  · exact (actualSmallRosserMinus_active hb).2.1

/-- The actual small factor is selected once per rough rank, not
separately for each arithmetic summand. -/
def rankSmallWeight (epsilon : ℝ) (N : ℕ) (cap : ℕ→ℕ) (k s : ℕ) : ℝ :=
  if 0 ≤ (-1:ℝ)^k then actualSmallRosserPlus N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^epsilon) s
  else actualSmallRosserMinus N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^epsilon) s

theorem rankPairs_eq_product
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ) (k : ℕ) :
    rankPairs e h epsilon mesh N cap k =
      ((smallCarrier epsilon N cap).filter (fun s => rankSmallWeight epsilon N cap k s ≠ 0)) ×ˢ
        ((roughCarrier e h epsilon mesh N cap).filter (fun d => d.primeFactors.card=k)) := by
  ext t
  constructor
  · intro ht
    obtain ⟨hp,hk,hn⟩ := mem_filter.mp ht
    obtain ⟨hs,hd⟩ := mem_product.mp hp
    rw [rho_at_pair e h epsilon mesh N cap hs hd,hk] at hn
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hs,(mul_ne_zero_iff.mp hn).2⟩,mem_filter.mpr ⟨hd,hk⟩⟩
  · intro ht
    obtain ⟨hs,hd⟩ := mem_product.mp ht
    obtain ⟨hs,hn⟩ := mem_filter.mp hs
    obtain ⟨hd,hk⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hs,hd⟩,hk,?_⟩
    rw [rho_at_pair e h epsilon mesh N cap hs hd,hk]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn

theorem rankSmallWeight_abs_le_one (epsilon : ℝ) (N : ℕ) (cap : ℕ→ℕ) (k s : ℕ) :
    |rankSmallWeight epsilon N cap k s| ≤ 1 := by
  unfold rankSmallWeight
  split_ifs
  · exact actualSmallRosserPlus_abs_le_one _ _ _ _ _
  · exact actualSmallRosserMinus_abs_le_one _ _ _ _ _

theorem rankSmallWeight_nonzero_lt_level (epsilon : ℝ) (N : ℕ) (cap : ℕ→ℕ) (k s : ℕ)
    (hs : rankSmallWeight epsilon N cap k s≠0) : (s:ℝ)<(N:ℝ)^epsilon := by
  unfold rankSmallWeight at hs
  split_ifs at hs
  · exact (actualSmallRosserPlus_active hs).2.1
  · exact (actualSmallRosserMinus_active hs).2.1

/-- Actual rough rank at most two, including the unit, has support
below 2/5, with the active small attachment paid. -/
theorem low_rank_pair_le_two_fifths
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ)
    (hN : 2≤N) (heps : epsilon≤1/384) {s d : ℕ}
    (hs : s∈smallCarrier epsilon N cap) (hd : d∈roughCarrier e h epsilon mesh N cap)
    (hne : rho e h epsilon mesh N cap (s*d)≠0)
    (hr : d.primeFactors.card≤2) :
    ((s*d:ℕ):ℝ) ≤ (N:ℝ)^(2/5:ℝ) := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have hNp := zero_lt_one.trans hNr
  have hs' := small_bound_of_active_pair e h epsilon mesh N cap hs hd hne
  have hd' := (rough_product_bounds e h epsilon mesh N cap hd).2
  have hD : (d:ℝ) ≤ (N:ℝ)^(2*thirdPrefixRho) := by
    calc
      _ ≤ ((N:ℝ)^thirdPrefixRho)^2 :=
        hd'.trans (pow_le_pow_right₀ (Real.one_le_rpow hNr.le (by norm_num [thirdPrefixRho])) hr)
      _ = _ := by rw [pow_two,←Real.rpow_add hNp,two_mul]
  rw [Nat.cast_mul]
  calc
    _ ≤ (N:ℝ)^epsilon * (N:ℝ)^(2*thirdPrefixRho) :=
      mul_le_mul hs'.le hD (Nat.cast_nonneg _) (by positivity)
    _ = (N:ℝ)^(epsilon+2*thirdPrefixRho) := (Real.rpow_add hNp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [thirdPrefixRho]; linarith)

/-- Fixed positive epsilon gives a single rough rank ceiling, independent
of the target, retained mode, chosen factorization or physical cap. -/
theorem active_pair_rank_le
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ)
    (hN : 2≤N) (he0 : 0≤e) (he : e≤1/384) (heps : 0<epsilon) (hepsE : epsilon≤e)
    {s d : ℕ} (hs : s∈smallCarrier epsilon N cap) (hd : d∈roughCarrier e h epsilon mesh N cap)
    (hne : rho e h epsilon mesh N cap (s*d)≠0) :
    d.primeFactors.card≤Nat.ceil (thirdPrefixTheta/(epsilon^2)) := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have hNp := zero_lt_one.trans hNr
  have hd' := (rough_product_bounds e h epsilon mesh N cap hd).1
  have hspos : 0<s := Nat.pos_of_ne_zero
    (actualSmallRosserSupport_squarefree _ _ _ hs).ne_zero
  have hdq : (d:ℝ)≤((s*d:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left d hspos
  have hq := attachedUpperCoefficient_nonzero_le_coarse_cap cap hN he0 he hepsE hne
  have hp : (N:ℝ)^(epsilon^2*(d.primeFactors.card:ℝ)) ≤ (N:ℝ)^thirdPrefixTheta := by
    rw [Real.rpow_mul hNp.le,Real.rpow_natCast]
    exact hd'.trans (hdq.trans hq)
  have hexp := (Real.rpow_le_rpow_left_iff hNr).mp hp
  have hcard : (d.primeFactors.card:ℝ)≤thirdPrefixTheta/(epsilon^2) :=
    (le_div_iff₀ (pow_pos heps 2)).mpr (by simpa only [mul_comm] using hexp)
  exact_mod_cast hcard.trans (Nat.le_ceil _)

/-- The actual signed error is a sum by original rough rank. No absolute
value is taken, no modulus is changed, and the two small Rosser weights
are chosen with the original coefficient sign. -/
theorem finiteProductSignedError_eq_rank_sum
    (e h epsilon : ℝ) (mesh N a : ℕ) (cap : ℕ→ℕ)
    (hN : 2≤N) (he0 : 0≤e) (he : e≤1/384) (heps : 0<epsilon) (hepsE : epsilon≤e)
    (B : Finset ℕ) (c : ℕ→ℂ) :
    finiteProductSignedError B
      (attachedUpperModuli 1 thirdPrefixRho epsilon
        (fun T => actualExtendedThirdCompactUpperPolicy e h mesh T false) cap N)
      a (fun q => (rho e h epsilon mesh N cap q:ℂ)) c =
      ∑ k∈range (Nat.ceil (thirdPrefixTheta/(epsilon^2))+1),
        ∑ t∈rankPairs e h epsilon mesh N cap k,
          (rho e h epsilon mesh N cap (t.1*t.2):ℂ) *
            ∑ b∈B, c b*finiteProductKernel (t.1*t.2) a b := by
  let P := smallCarrier epsilon N cap ×ˢ roughCarrier e h epsilon mesh N cap
  let S := P.filter (fun t => rho e h epsilon mesh N cap (t.1*t.2)≠0)
  let F (t : ℕ×ℕ) : ℂ := (rho e h epsilon mesh N cap (t.1*t.2):ℂ) *
    ∑ b∈B, c b*finiteProductKernel (t.1*t.2) a b
  let J := Nat.ceil (thirdPrefixTheta/(epsilon^2))
  have hmap : ∀ t∈S, t.2.primeFactors.card∈range (J+1) := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    obtain ⟨hs,hd⟩ := mem_product.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (active_pair_rank_le e h epsilon mesh N cap hN he0 he heps hepsE hs hd hn))
  have hinj : Set.InjOn (fun t : ℕ×ℕ => t.1*t.2) ↑P :=
    smallRough_mul_injOn
      (fun _ h => actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ h)
      (fun _ h => fixedRoughSupport_roughPrimeSupportedAt _ _ _ _ _ h)
  have hsum : (∑ t∈S, F t)=∑ t∈P,F t := by
    apply sum_subset (filter_subset _ _)
    intro t ht hn
    have hz : rho e h epsilon mesh N cap (t.1*t.2)=0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨ht,hne⟩)
    simp [F,hz]
  have hfilter (k : ℕ) : S.filter (fun t => t.2.primeFactors.card=k)=
      rankPairs e h epsilon mesh N cap k := by
    ext t
    simp only [S,P,rankPairs,mem_filter,and_assoc,and_comm]
  unfold finiteProductSignedError attachedUpperModuli actualSmallRoughModuli smallRoughModuli
  simp only [one_mul]
  change (∑ q∈P.image (fun t => t.1*t.2),
    (rho e h epsilon mesh N cap q:ℂ)*∑ b∈B,c b*finiteProductKernel q a b)=_
  rw [sum_image hinj]
  change (∑ t∈P,F t)=_
  rw [←hsum,←sum_fiberwise_of_maps_to hmap F]
  simp only [hfilter,J,F]

/-- Every nonzero high-rank physical coefficient supplies the original
decreasing rough list and the raw frozen full-square tests, EVEN on the
fallback outside adopted cells. The original small factor remains separate.
No compact-cell membership or replacement level is a premise. -/
theorem actual_attached_high_rank_full_squares
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ)
    {q : ℕ} (hq : rho e h epsilon mesh N cap q≠0)
    (hhigh : ∀ s∈smallCarrier epsilon N cap, ∀ d∈roughCarrier e h epsilon mesh N cap,
      q=s*d → 3≤d.primeFactors.card) :
    ∃ (s : ℕ) (state : FirstExitDepthState ℕ),
      s∈smallCarrier epsilon N cap ∧ (s:ℝ)<(N:ℝ)^epsilon ∧
      q=s*state.selectedPrefix.prod ∧ 3≤ state.selectedPrefix.length ∧
      state.selectedPrefix.reverse.Pairwise (· > ·) ∧
      (∀ p∈state.selectedPrefix, p.Prime ∧ p.Coprime N) ∧
      actualDwellSupport
        (actualExtendedThirdCompactRawLevel e h mesh N (rosserAncestor 3 state.selectedPrefix))
        state.selectedPrefix.reverse := by
  obtain ⟨s,k,state,hs,hsL,hlen,hstate,hprod,hbne,hactive⟩ :=
    actual_attached_upper_ne_zero_frontier e h epsilon mesh N cap hq
  let carrier := roughPrimeUniverse N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)
  have hsub := mem_firstExitDepthFrontier_selected_reverse_sublist k
    (actualExtendedThirdCompactUpperPolicy e h mesh N) (fun _=>1) carrier state hstate
  have hsort := (roughPrimeUniverse_pairwise_gt N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)).sublist hsub
  have hp (p:ℕ) (hp:p∈state.selectedPrefix.reverse) : p∈carrier := hsub.subset hp
  have hprime (p:ℕ) (hp':p∈state.selectedPrefix.reverse) : p.Prime := mem_roughPrimeUniverse_prime (hp p hp')
  have hd : state.selectedPrefix.prod ∈ roughCarrier e h epsilon mesh N cap := by
    by_contra hn
    apply hbne
    unfold fixedRoughCoefficient
    exact_mod_cast oddFirstExitRetainedCoefficient_eq_zero_of_not_mem _ _ _ _ hn
  have hpf : state.selectedPrefix.reverse.prod.primeFactors = state.selectedPrefix.reverse.toFinset := by
    have hprod' : (∏ p ∈ state.selectedPrefix.reverse.toFinset, p) = state.selectedPrefix.reverse.prod := by
      simpa using List.prod_toFinset (fun p : ℕ => p) hsort.nodup
    rw [←hprod']
    exact Nat.primeFactors_prod (fun p hp => hprime p (List.mem_toFinset.mp hp))
  have hcard : (state.selectedPrefix.prod).primeFactors.card ≤ state.selectedPrefix.length := by
    rw [←List.prod_reverse state.selectedPrefix,hpf,List.toFinset_card_of_nodup hsort.nodup,List.length_reverse]
  have h3 := (hhigh s hs _ hd hprod).trans hcard
  have hsortC : (carrier.reverse++([]:List ℕ)).Pairwise (· < ·) := by
    simpa only [List.append_nil,List.pairwise_reverse] using
      roughPrimeUniverse_pairwise_gt N (cap N) ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho)
  have hvalid := mem_firstExitDepthFrontier_thirdCapped_valid
    (actualExtendedThirdCompactInitialPolicy e mesh N)
    (actualExtendedThirdCompactRawLevel e h mesh N) k (fun _=>1) [] carrier true 1
    (by simp) rfl (fun p hp=>mem_roughPrimeUniverse_prime hp) hsortC state hstate
  refine ⟨s,state,hs,hsL,hprod,h3,hsort,?_,?_⟩
  · intro p hp'
    have hpc := hp p (by simpa using hp')
    exact ⟨mem_roughPrimeUniverse_prime hpc,
      (mem_roughPrimeUniverse_prime hpc).coprime_iff_not_dvd.mpr (mem_roughPrimeUniverse_not_dvd hpc)⟩
  · apply upper_set_dwell_support _ hprime hsort
    simpa only [List.toFinset_reverse,Bool.false_eq_true,if_false] using (hvalid.1 h3).2

/-- With the same physical history, small factor and raw level, the
full square tests survive attachment at the actual level + epsilon.
The inactive fallback is charged at the literal buffered root level. -/
theorem actual_attached_high_rank_small_full_squares
    (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ→ℕ)
    (hN : 2≤N) (he0 : 0≤e) (he : e≤1/384)
    (heps : epsilon≤e) (hmesh : actualExtendedThirdDyadicStep mesh≤e/2)
    {q : ℕ} (hq : rho e h epsilon mesh N cap q≠0)
    (hhigh : ∀ s∈smallCarrier epsilon N cap, ∀ d∈roughCarrier e h epsilon mesh N cap,
      q=s*d → 3≤d.primeFactors.card) :
    ∃ (s : ℕ) (state : FirstExitDepthState ℕ),
      s∈smallCarrier epsilon N cap ∧ (s:ℝ)<(N:ℝ)^epsilon ∧
      q=s*state.selectedPrefix.prod ∧ 3 ≤ state.selectedPrefix.length ∧
      state.selectedPrefix.reverse.Pairwise (· > ·) ∧
      (∀ p∈state.selectedPrefix, p.Prime ∧ p.Coprime N) ∧
      actualDwellSupport
        ((N:ℝ)^(actualExtendedThirdCompactCellLevel e h mesh
          (primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 state.selectedPrefix)) + epsilon))
        (s::state.selectedPrefix.reverse) := by
  obtain ⟨s,state,hs,hsL,hprod,h3,hsort,hprime,hfull⟩ :=
    actual_attached_high_rank_full_squares e h epsilon mesh N cap hq hhigh
  let history := rosserAncestor 3 state.selectedPrefix
  let t := primeHistoryLogCoordinates (N:ℝ) 3 history
  let lam := actualExtendedThirdCompactCellLevel e h mesh t
  have hLevel : e≤lam := by
    by_cases hActive : actualExtendedThirdCompactActive e h mesh N history
    · obtain ⟨j,hj,ht⟩ := hActive
      change e≤actualExtendedThirdCompactCellLevel e h mesh t
      rw [actualExtendedThirdCompactCellLevel_on_cell hj ht]
      exact actual_compact_level_ge_e he0 he hmesh hj ht
    · change e≤actualExtendedThirdCompactCellLevel e h mesh t
      rw [actualExtendedThirdCompactCellLevel_outside]
      · norm_num [thirdPrefixTheta]; linarith
      · intro j hj ht
        exact hActive ⟨j,hj,ht⟩
  have hNr : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  refine ⟨s,state,hs,hsL,hprod,h3,hsort,hprime,?_⟩
  exact dwell_prepend_small_power hNr s state.selectedPrefix.reverse hsL.le
    (heps.trans hLevel) hfull


end
end ImbalancedChen.P3BActualModulusRankSplit

