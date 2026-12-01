import ImbalancedChen.ActualExtendedThirdCompactUpperRho
import ImbalancedChen.FirstExitValidSelection
import ImbalancedChen.FrozenRosserPolicy
import ImbalancedChen.ActualThirdPrefixTailIntegralCore

/-! Repair candidate for the small-third-prime fallback. Keep the
first two historical decisions, and replace only future odd own-cubes.
The numerical tail margin is exactly the manuscript's existing margin. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open scoped Classical List
open Set MeasureTheory

def tailCap : ℝ := 95/192

def isTail (h : ℝ) (N : ℕ) (history : List ℕ) : Prop :=
  3 ≤ history.length ∧
  primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 history) 2 < h

def policy (e h : ℝ) (mesh N : ℕ) (positive : Bool) (history : List ℕ) : Bool :=
  if isTail h N history then
    oddFirstExitPolicy (fun (pre : List ℕ) => decide (((pre.prod:ℕ):ℝ)*((pre.headD 1:ℕ):ℝ)^2 < (N:ℝ)^tailCap))
      positive history
  else actualExtendedThirdCompactUpperPolicy e h mesh N positive history

theorem policy_even (e h : ℝ) (mesh N : ℕ) (history : List ℕ) :
    policy e h mesh N true history = true := by
  unfold policy
  split_ifs
  · simp
  · exact actualExtendedThirdCompactUpperPolicy_even e h mesh N history

theorem policy_through_two (e h : ℝ) (mesh N : ℕ) (positive : Bool)
    (history : List ℕ) (hlen : history.length ≤ 2) :
    policy e h mesh N positive history =
      actualExtendedThirdCompactUpperPolicy e h mesh N positive history := by
  unfold policy isTail
  rw [if_neg (by omega : ¬(3 ≤ history.length ∧
    primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 history) 2 < h))]

theorem policy_tail_odd (e h : ℝ) (mesh N : ℕ) (history : List ℕ)
    (ht : isTail h N history) :
    policy e h mesh N false history = true ↔
      (history.prod:ℝ)*(history.headD 1:ℝ)^2 < (N:ℝ)^tailCap := by
  rw [policy,if_pos ht]
  simp only [oddFirstExitPolicy,Bool.false_or,decide_eq_true_eq]

theorem tail_residual_margin {x y : ℝ}
    (hx : x ≤ thirdPrefixRho) (hy : y ≤ thirdPrefixRho) :
    thirdPrefixTailMargin ≤ tailCap-x-y := by
  norm_num [thirdPrefixRho,thirdPrefixTailMargin,tailCap] at *
  linarith

theorem tail_third_cube {h x y z : ℝ}
    (hx : x ≤ thirdPrefixRho) (hy : y ≤ thirdPrefixRho)
    (hh : h ≤ thirdPrefixTailMargin/4) (hz : 0<z) (hzh : z≤h) :
    x+y+3*z < tailCap :=
  thirdPrefixTail_ownCube_lt hh hz hzh (tail_residual_margin hx hy)

/-- The extra continuous raw-density cost uses the *same* integrable
kernel and exactly the old positive residual margin. -/
theorem tail_density_kernel {e h x y z : ℝ}
    (he : e ≤ 1/384) (hh : h ≤ thirdPrefixTailMargin/4)
    (hz : 0<z) (hzh : z≤h)
    (hx : 0<x) (hy : 0<y) (hxr : x≤thirdPrefixRho) (hyr : y≤thirdPrefixRho) :
    0 ≤ thirdPrefixCorrectionKernel (thirdPrefixTheta-2*e) tailCap x y z ∧
      thirdPrefixCorrectionKernel (thirdPrefixTheta-2*e) tailCap x y z
        ≤ 12/(x*y*(thirdPrefixTailMargin-h)^2) := by
  apply thirdPrefixCorrectionKernel_tail_bound
    (by norm_num [thirdPrefixTailMargin]) hh hz hzh hx hy (tail_residual_margin hxr hyr)
  norm_num [tailCap,thirdPrefixTheta] at *
  linarith

/-- The beta attachment fits strictly below half, with a fixed
positive margin even at the allowed buffer endpoint. -/
theorem tail_attached_exponent {epsilon : ℝ} (heps : epsilon ≤ 1/384) :
    tailCap+epsilon ≤ 191/384 ∧ tailCap+epsilon < 1/2 := by
  norm_num [tailCap] at *
  constructor <;> linarith

/-- If the final odd node passed, the following even node is below the
same cap: the newly selected prime is no larger than its predecessor. -/
theorem tail_even_after_odd {N p r : ℕ} {history : List ℕ}
    (hp : p≤r) (hr : 1≤r)
    (hodd : ((r::history).prod:ℝ)*(r:ℝ)^2 < (N:ℝ)^tailCap) :
    ((p::r::history).prod:ℝ) < (N:ℝ)^tailCap := by
  simp only [List.prod_cons,Nat.cast_mul] at *
  have hpr : (p:ℝ) ≤ r := by exact_mod_cast hp
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hpr2 : (p:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  calc
    _ = (r*history.prod:ℝ)*p := by ring
    _ ≤ (r*history.prod:ℝ)*(r:ℝ)^2 :=
      mul_le_mul_of_nonneg_left hpr2 (by positivity)
    _ < _ := hodd

/-- Entire continuous tail cost, not just a pointwise estimate. -/
theorem tail_density_mass {e h : ℝ}
    (he : e ≤ 1/384) (hh : 0<h) (hsmall : h≤thirdPrefixTailMargin/4) :
    thirdPrefixTailMass (thirdPrefixTheta-2*e) (fun _ _ _=>tailCap) thirdPrefixRho h ≤
      ENNReal.ofReal (12/(thirdPrefixTailMargin-h)^2 * thirdTailLogPrimitive thirdPrefixRho h) := by
  apply thirdPrefixTailMass_le_twelve (by norm_num [thirdPrefixTailMargin])
    (by norm_num [thirdPrefixRho]) hh hsmall
  · norm_num [thirdPrefixTailMargin,thirdPrefixRho] at *
    linarith
  · intro x y z hz hzh hzy hyx hxr
    refine ⟨tail_residual_margin hxr (hyx.trans hxr),?_⟩
    norm_num [tailCap,thirdPrefixTheta] at *
    linarith

private theorem valid_prefix {pol : Bool → List ℕ → Bool} {pre xs ys : List ℕ}
    {b : Bool} (h : FirstExitValidSelection pol pre b (xs++ys)) :
    FirstExitValidSelection pol pre b xs := by
  induction xs generalizing pre b with
  | nil => trivial
  | cons a as ih =>
    exact ⟨h.1,ih h.2⟩

private theorem valid_last {pol : Bool → List ℕ → Bool} {pre xs : List ℕ}
    {p : ℕ} {b : Bool} (h : FirstExitValidSelection pol pre b (xs++[p])) :
    pol (if xs.length%2=0 then !b else b) (p::(xs.reverse++pre)) = true := by
  induction xs generalizing pre b with
  | nil => simpa using h.1
  | cons a as ih =>
    have hv := ih h.2
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    by_cases he : as.length%2=0
    · have ho : (as.length+1)%2≠0 := by omega
      simp only [if_pos he,Bool.not_not] at hv
      simpa only [if_neg ho] using hv
    · have ho : (as.length+1)%2=0 := by omega
      simp only [if_neg he] at hv
      simpa only [if_pos ho] using hv

/-- Actual retained reverse history in the repaired tail is strictly
below the BV cap. Even terminal nodes use their preceding odd node,
not a rechecked first cube. -/
theorem retained_tail_rough_lt (e h : ℝ) (mesh N : ℕ) {history : List ℕ}
    (ht : isTail h N history)
    (hv : FirstExitValidSelection (policy e h mesh N) [] true history.reverse)
    (hs : history.Pairwise (· < ·))
    (hp : ∀ p∈history, 1≤p) :
    (history.prod:ℝ)<(N:ℝ)^tailCap := by
  cases history with
  | nil => exact False.elim (by simpa [isTail] using ht)
  | cons p rest =>
    have hlast := valid_last (xs:=rest.reverse) (pre:=[]) (p:=p) (b:=true)
      (by simpa only [List.reverse_cons] using hv)
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil,Bool.not_true] at hlast
    by_cases he : rest.length%2=0
    · have htest : policy e h mesh N false (p::rest)=true := by
        simpa only [if_pos he] using hlast
      have hcube := (policy_tail_odd e h mesh N _ ht).mp htest
      have hp1 : (1:ℝ)≤p := by exact_mod_cast hp p (by simp)
      simp only [List.headD_cons] at hcube
      calc
        _ ≤ (((p::rest).prod:ℕ):ℝ)*(p:ℝ)^2 := by
          have hsq : (1:ℝ)≤(p:ℝ)^2 := by nlinarith
          exact le_mul_of_one_le_right (by positivity) hsq
        _ < _ := hcube
    · have hlen : 3≤rest.length := by
        have h3 := ht.1
        simp only [List.length_cons] at h3
        omega
      cases rest with
      | nil => simp at hlen
      | cons r rr =>
        have hprev : isTail h N (r::rr) := by
          refine ⟨hlen,?_⟩
          have ha : rosserAncestor 3 (p::r::rr)=rosserAncestor 3 (r::rr) :=
            rosserAncestor_append 3 [p] (r::rr) hlen
          rw [←ha]
          exact ht.2
        have hvprev : FirstExitValidSelection (policy e h mesh N) [] true (r::rr).reverse :=
          valid_prefix (ys:=[p]) (by simpa only [List.reverse_cons] using hv)
        have htest := valid_last (xs:=rr.reverse) (pre:=[]) (p:=r) (b:=true)
          (by simpa only [List.reverse_cons] using hvprev)
        have hpar : rr.length%2=0 := by
          simp only [List.length_cons] at he
          omega
        simp only [List.length_reverse,List.reverse_reverse,List.append_nil,Bool.not_true,if_pos hpar] at htest
        have hcube := (policy_tail_odd e h mesh N _ hprev).mp htest
        simp only [List.headD_cons] at hcube
        exact tail_even_after_odd ((List.pairwise_cons.mp hs).1 r (by simp)).le
          (hp r (by simp)) hcube

/-- Actual signed small-factor attachment cannot increase the level
beyond 191/384. -/
theorem retained_tail_attached_lt (e h epsilon : ℝ) (mesh N : ℕ)
    (hN : 1<N) (heps : epsilon≤1/384) {s : ℕ} {history : List ℕ}
    (hs : (s:ℝ)<(N:ℝ)^epsilon)
    (ht : isTail h N history)
    (hv : FirstExitValidSelection (policy e h mesh N) [] true history.reverse)
    (ho : history.Pairwise (· < ·)) (hp : ∀ p∈history, 1≤p) :
    ((s*history.prod:ℕ):ℝ)<(N:ℝ)^(191/384:ℝ) := by
  have hrough := retained_tail_rough_lt e h mesh N ht hv ho hp
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hnp : (0:ℝ)<N := zero_lt_one.trans hn
  rw [Nat.cast_mul]
  calc
    _ < (N:ℝ)^epsilon * (N:ℝ)^tailCap :=
      mul_lt_mul'' hs hrough (by positivity) (by positivity)
    _ = (N:ℝ)^(epsilon+tailCap) := (Real.rpow_add hnp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by
      have hh := (tail_attached_exponent heps).1
      linarith)

/-- One corrected coefficient, for both the count and its mean. -/
def rho (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ) (q : ℕ) : ℝ :=
  actualSmallRoughRho (policy e h mesh N false) N (cap N)
    ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ((N:ℝ)^epsilon) q

/-- The correction retains the actual pointwise majorant, including
the integer zero. No numerical density premise is used. -/
theorem rho_majorant (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ)
    (hL : 1<(N:ℝ)^epsilon) (hwL : (N:ℝ)^(epsilon^2)≤(N:ℝ)^epsilon)
    (hwz : (N:ℝ)^(epsilon^2)≤(N:ℝ)^thirdPrefixRho)
    (hzcap : (N:ℝ)^thirdPrefixRho≤(cap N:ℝ)) (n : ℤ) :
    actualSmallRoughIndicator N ((N:ℝ)^thirdPrefixRho) n ≤
      physicalDivisorSum
        (actualSmallRoughModuli (policy e h mesh N false) N (cap N)
          ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho))
        (rho e h epsilon mesh N cap) n.natAbs :=
  actualSmallRoughRho_majorant _ N (cap N) _ _ _ hL hwL hwz hzcap n

/-- Every active modulus of the corrected actual coefficient comes
from a genuine retained history. If that history belongs to the
third-prime tail, the complete attached modulus is below 191/384. -/
theorem rho_nonzero_history (e h epsilon : ℝ) (mesh N : ℕ) (cap : ℕ → ℕ)
    (hN : 1<N) (heps : epsilon≤1/384) {q : ℕ}
    (hq : rho e h epsilon mesh N cap q≠0) :
    ∃ (s : ℕ) (history : List ℕ),
      q=s*history.prod ∧
      (s:ℝ)<(N:ℝ)^epsilon ∧
      history.Pairwise (· < ·) ∧
      (∀ p∈history,p.Prime) ∧
      FirstExitValidSelection (policy e h mesh N) [] true history.reverse ∧
      (isTail h N history → (q:ℝ)<(N:ℝ)^(191/384:ℝ)) := by
  obtain ⟨s,hs,d,hd,heq,hsL,hdne⟩ :=
    actualSmallRoughRho_ne_zero_factors (policy e h mesh N false) N (cap N)
      ((N:ℝ)^(epsilon^2)) ((N:ℝ)^thirdPrefixRho) ((N:ℝ)^epsilon) hq
  rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    (policy e h mesh N) (policy_even e h mesh N)] at hd
  obtain ⟨chosen,hsub,hvalid,hprod⟩ := (mem_firstExitRetainedModuli_iff_validSelection
    (policy e h mesh N) (roughPrimeUniverse N (cap N) ((N:ℝ)^(epsilon^2))
      ((N:ℝ)^thirdPrefixRho)) d).mp hd
  have hsort := (roughPrimeUniverse_pairwise_gt N (cap N) ((N:ℝ)^(epsilon^2))
    ((N:ℝ)^thirdPrefixRho)).sublist hsub
  have hsr : chosen.reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]
    exact hsort
  have hprime (p : ℕ) (hp : p∈chosen.reverse) : p.Prime :=
    mem_roughPrimeUniverse_prime (hsub.subset (by simpa using hp))
  have hqeq : q=s*chosen.reverse.prod := by simpa only [List.prod_reverse,hprod] using heq
  refine ⟨s,chosen.reverse,hqeq,hsL,hsr,hprime,?_,?_⟩
  · simpa only [List.reverse_reverse] using hvalid
  · intro ht
    rw [hqeq]
    apply retained_tail_attached_lt e h epsilon mesh N hN heps hsL ht
      (by simpa only [List.reverse_reverse] using hvalid) hsr
    intro p hp
    exact (hprime p hp).one_lt.le

end
end ImbalancedChen.P3BCausalTailBV
