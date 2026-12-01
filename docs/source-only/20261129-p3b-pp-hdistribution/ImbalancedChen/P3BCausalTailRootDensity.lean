import ImbalancedChen.P3BCausalTailResidual
import ImbalancedChen.ActualFrozenFrontierDensity
import ImbalancedChen.PrimeHistoryLogCoordinates
import ImbalancedChen.FirstExitOwnCubeSplice
import Batteries.Tactic.OpenPrivate

/-! Exact full raw-density comparison on the common rank-two frontier.
Both third admission tests are paid on the actual tail; no old rejected
candidate is silently discarded. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open scoped Classical List
open Finset
open private actualExtendedThirdCompact_third_admissible_iff from ImbalancedChen.ActualExtendedThirdCompactUpperRho

private def g (p : ℕ) : ℝ := 1/((p:ℝ)-1)
private def old (e h : ℝ) (mesh N : ℕ) := actualExtendedThirdCompactUpperPolicy e h mesh N
private def oldCap (e : ℝ) (N : ℕ) : ℝ := (N:ℝ)^(thirdPrefixTheta-2*e)
private def newCap (N : ℕ) : ℝ := (N:ℝ)^tailCap

private theorem tail_inactive (e h : ℝ) (mesh N : ℕ) {pre : List ℕ}
    (ht : isTail h N pre) :
    ¬actualExtendedThirdCompactActive e h mesh N (rosserAncestor 3 pre) := by
  rintro ⟨j,hj,hown⟩
  exact (not_lt_of_ge ((Finset.mem_filter.mp hj).2.trans (hown.1 2 (Set.mem_univ _)).1)) ht.2

private theorem tail_cons {h : ℝ} {N p : ℕ} {pre : List ℕ}
    (hlen : 3≤pre.length) :
    isTail h N (p::pre) ↔ isTail h N pre := by
  unfold isTail
  rw [rosserAncestor_cons 3 p pre hlen]
  simp only [hlen,true_and,List.length_cons]
  have hh : 3≤pre.length+1 := by omega
  simp [hh]

private theorem outside_continuation (e h : ℝ) (mesh N : ℕ)
    (pre carrier : List ℕ) (b : Bool) (mass : ℝ)
    (hlen : 3≤pre.length) (ht : ¬isTail h N pre) :
    firstExitRetainedPolynomial (policy e h mesh N) g pre b mass carrier =
      firstExitRetainedPolynomial (old e h mesh N) g pre b mass carrier := by
  induction carrier generalizing pre b mass with
  | nil => rfl
  | cons p ps ih =>
    have hlen' : 3≤(p::pre).length := by simp; omega
    have ht' : ¬isTail h N (p::pre) := fun h => ht ((tail_cons hlen).mp h)
    simp only [firstExitRetainedPolynomial,policy,if_neg ht',old]
    rw [ih pre b mass hlen ht,ih (p::pre) (!b) (mass*g p) hlen' ht']
    rfl

private theorem old_tail_continuation (e h : ℝ) (mesh N : ℕ)
    (pre carrier : List ℕ) (b : Bool) (mass : ℝ)
    (ht : isTail h N pre) :
    firstExitRetainedPolynomial (old e h mesh N) g pre b mass carrier =
      firstExitRetainedPolynomial (ordinaryParityRosserPolicy false (oldCap e N))
        g pre b mass carrier := by
  induction carrier generalizing pre b mass with
  | nil => rfl
  | cons p ps ih =>
    have ht' := (tail_cons (p:=p) ht.1).mpr ht
    have htest : old e h mesh N (!b) (p::pre)=
        ordinaryParityRosserPolicy false (oldCap e N) (!b) (p::pre) := by
      unfold old
      rw [actualExtendedThirdCompactUpperPolicy_inactive _ _ _ _ _ _
        (tail_inactive e h mesh N ht')]
      have hlen := ht.1
      have hne : pre.length≠0 := by omega
      simp [actualExtendedThirdCompactInitialPolicy,ordinaryParityRosserPolicy,oldCap,oddFirstExitPolicy,hne]
      rfl
    simp only [firstExitRetainedPolynomial,htest]
    rw [ih pre b mass ht, ih (p::pre) (!b) (mass*g p) ht']

/-- Strict gates on every literal tail triple. We choose a smaller root
buffer e<=1/1000, which is allowed by the manuscript's arbitrarily fine
finite approximation and pays the old first cube directly from rho0. -/
private theorem tail_three_gates (e h : ℝ) (mesh N p1 p2 p3 : ℕ)
    (hN : 1<N) (he : e≤1/1000) (hh : h≤thirdPrefixTailMargin/4)
    (hp3 : 0<p3) (h32 : p3<p2) (h21 : p2<p1)
    (hp1 : (p1:ℝ)<(N:ℝ)^thirdPrefixRho)
    (hp2 : (p2:ℝ)<(N:ℝ)^thirdPrefixRho)
    (ht : isTail h N [p3,p2,p1]) :
    ordinaryRosserPrefixAdmissible false (oldCap e N) [p3,p2,p1] ∧
      ((([p3,p2,p1]:List ℕ).prod:ℕ):ℝ)*(p3:ℝ)^2 < newCap N := by
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have hfirst : (p1:ℝ)^3<oldCap e N := by
    calc
      _ < ((N:ℝ)^thirdPrefixRho)^3 := pow_lt_pow_left₀ hp1 (by positivity) (by decide)
      _ = (N:ℝ)^(thirdPrefixRho*3) := by rw [Real.rpow_mul hn0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by
        norm_num [thirdPrefixRho,thirdPrefixTheta]; linarith)
  have hz : primeHistoryLogCoordinates (N:ℝ) 3 [p3,p2,p1] 2<h := by
    simpa only [rosserAncestor_self_of_length 3 [p3,p2,p1] rfl] using ht.2
  have hzp : (p3:ℝ)<(N:ℝ)^h := by
    have hpow := rpow_primeHistoryLogCoordinates (N:ℝ) hn (show ([p3,p2,p1]:List ℕ).length=3 from rfl)
      (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl <;> omega) (2:Fin 3)
    have heq : primeHistoryTuple 3 [p3,p2,p1] 2=p3 := rfl
    rw [heq] at hpow
    rw [←hpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hn hz
  have hthird : (p1:ℝ)*p2*p3^3<newCap N := by
    have ha : (p1:ℝ)*p2 < (N:ℝ)^thirdPrefixRho*(N:ℝ)^thirdPrefixRho :=
      mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
    have hb : (p3:ℝ)^3<((N:ℝ)^h)^3 := pow_lt_pow_left₀ hzp (by positivity) (by decide)
    calc
      _ < ((N:ℝ)^thirdPrefixRho*(N:ℝ)^thirdPrefixRho)*((N:ℝ)^h)^3 :=
        mul_lt_mul'' ha hb (by positivity) (by positivity)
      _ = (N:ℝ)^(thirdPrefixRho+thirdPrefixRho+h*3) := by
        rw [Real.rpow_add hn0,Real.rpow_add hn0,Real.rpow_mul hn0.le h (3:ℝ)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by
        norm_num [thirdPrefixRho,thirdPrefixTailMargin,tailCap] at *
        linarith)
  have hlevels : newCap N≤oldCap e N := Real.rpow_le_rpow_of_exponent_le hn.le (by
    norm_num [tailCap,thirdPrefixTheta]; linarith)
  refine ⟨(actualExtendedThirdCompact_third_admissible_iff _ p1 p2 p3 hp3 h32 h21).mpr
    ⟨hfirst,hthird.trans_le hlevels⟩,?_⟩
  simp only [List.prod_cons,List.prod_nil,Nat.cast_mul,Nat.cast_one,mul_one]
  convert hthird using 1 <;> ring

/-- On a tail triple both policies accept the very same selection.
The exact density increment is old minus new lower residual density. -/
theorem tail_three_density_difference (e h : ℝ) (mesh N cap p1 p2 p3 : ℕ)
    (hN : 1<N) (he : e≤1/1000) (hh : h≤thirdPrefixTailMargin/4)
    (hp3 : p3.Prime) (h32 : p3<p2) (h21 : p2<p1)
    (hp1 : (p1:ℝ)<(N:ℝ)^thirdPrefixRho) (hp2 : (p2:ℝ)<(N:ℝ)^thirdPrefixRho)
    (ht : isTail h N [p3,p2,p1]) (mass : ℝ) :
    (if policy e h mesh N false [p3,p2,p1]=true then
      firstExitRetainedPolynomial (policy e h mesh N) g [p3,p2,p1] false mass
        (roughPrimeUniverse N cap 0 p3) else 0) -
    (if old e h mesh N false [p3,p2,p1]=true then
      firstExitRetainedPolynomial (old e h mesh N) g [p3,p2,p1] false mass
        (roughPrimeUniverse N cap 0 p3) else 0) =
    mass * (actualSmallRosserMinusDensity N cap p3
        (oldCap e N/((([p3,p2,p1]:List ℕ).prod:ℕ):ℝ)) -
      actualSmallRosserMinusDensity N cap p3
        (newCap N/((([p3,p2,p1]:List ℕ).prod:ℕ):ℝ))) := by
  obtain ⟨hold,hnew⟩ := tail_three_gates e h mesh N p1 p2 p3 hN he hh hp3.pos h32 h21 hp1 hp2 ht
  have hn : policy e h mesh N false [p3,p2,p1]=true :=
    (policy_tail_odd e h mesh N _ ht).mpr hnew
  have ho : old e h mesh N false [p3,p2,p1]=true := by
    unfold old
    rw [actualExtendedThirdCompactUpperPolicy_inactive _ _ _ _ _ _
      (tail_inactive e h mesh N ht)]
    change decide (ordinaryRosserPrefixAdmissible false (oldCap e N) [p3,p2,p1] ∧
      (([p3,p2,p1]:List ℕ).length=1 → _))=true
    simp [hold]
  have hP : (0:ℝ)<(([p3,p2,p1]:List ℕ).prod:ℕ) := by
    simp only [List.prod_cons,List.prod_nil,Nat.cast_mul,Nat.cast_one,mul_one]
    have : 0<p2 := by omega
    have : 0<p1 := by omega
    have hp := hp3.pos
    positivity
  have hp3r : (1:ℝ)≤p3 := by exact_mod_cast hp3.one_lt.le
  have hR : (p3:ℝ)<newCap N/((([p3,p2,p1]:List ℕ).prod:ℕ):ℝ) := by
    apply (lt_div_iff₀ hP).mpr
    have hsq : (p3:ℝ)≤(p3:ℝ)^2 := by nlinarith
    calc
      _ ≤ (([p3,p2,p1]:List ℕ).prod:ℝ)*(p3:ℝ)^2 := by
        rw [mul_comm (p3:ℝ)]
        exact mul_le_mul_of_nonneg_left hsq hP.le
      _ < _ := hnew
  rw [if_pos hn,if_pos ho,old_tail_continuation e h mesh N _ _ _ _ ht]
  unfold g
  rw [tail_continuation_actualDensity e h mesh N cap _ ht hP _ _ hp3r hR]
  have hsort : ([p3,p2,p1]:List ℕ).Pairwise (· < ·) := by simp; omega
  have hcut : ∀ p∈([p3,p2,p1]:List ℕ),(p3:ℝ)≤p := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    exact_mod_cast (show p3≤p by omega)
  rw [firstExitRetainedPolynomial_ordinaryParityRosser_continuation_actualDensity false N cap
    p3 (oldCap e N) [p3,p2,p1] hold hsort hP (by simp) hcut false mass rfl]
  simp only [ordinaryRosserResidualLower,List.length_cons,List.length_nil,
    show ¬Even (0+1+1+1:ℕ) by decide,if_false,Bool.not_false,if_true,signedTreeCoefficient_false]
  change -mass*actualSmallRosserMinusDensity N cap p3 (newCap N/_) -
    -mass*actualSmallRosserMinusDensity N cap p3 (oldCap e N/_) = _
  ring

/-- Exact finite increment of the actual root raw density. The common
rank-two frontier enumerates every third selection, and all non-tail
branches cancel. No inherited first-cube hypothesis or asymptotic
density approximation remains in this finite identity. -/
theorem root_raw_density_difference (e h : ℝ) (mesh N cap : ℕ)
    (hN : 1<N) (he : e≤1/1000) (hh : h≤thirdPrefixTailMargin/4) :
    firstExitRetainedPolynomial (policy e h mesh N) g [] true 1
      (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)) -
    firstExitRetainedPolynomial (old e h mesh N) g [] true 1
      (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)) =
      ((firstExitDepthFrontier 2 (old e h mesh N) g [] true 1
        (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho))).map
        (fun frontier => ((firstExitNextSelectionCandidates g frontier.selectedPrefix
          frontier.positive frontier.mass frontier.remaining).map
            (fun candidate => if isTail h N candidate.selectedPrefix then
              candidate.mass * (
                actualSmallRosserMinusDensity N cap (candidate.selectedPrefix.headD 0:ℝ)
                  (oldCap e N/(candidate.selectedPrefix.prod:ℝ)) -
                actualSmallRosserMinusDensity N cap (candidate.selectedPrefix.headD 0:ℝ)
                  (newCap N/(candidate.selectedPrefix.prod:ℝ)))
              else 0)).sum)).sum := by
  have hsplice : firstExitDepthSplicePolicy 2 (old e h mesh N) (policy e h mesh N)
      =policy e h mesh N := by
    funext b pre
    unfold firstExitDepthSplicePolicy
    split_ifs with hlen
    · exact (policy_through_two e h mesh N b pre hlen).symm
    · rfl
  have hroot := firstExitRetainedPolynomial_ownCubeSplice_root_sub_eq 2
    (old e h mesh N) (policy e h mesh N) (old e h mesh N) g
    (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho))
  rw [hsplice,firstExitDepthSplicePolicy_self] at hroot
  rw [hroot]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frontier hf
  apply congrArg List.sum
  apply List.map_congr_left
  intro candidate hc
  obtain ⟨hlen,hsort,hP,hcut,hremaining,hsign,hmass,hprime⟩ :=
    actualPrimeNextSelection_geometry 2 (old e h mesh N) N cap
      ((N:ℝ)^thirdPrefixRho) frontier hf candidate hc
  by_cases ht : isTail h N candidate.selectedPrefix
  · have hsub := firstExitDepthFrontier_selected_remaining_sublist 2 (old e h mesh N) g []
      (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)) true 1 frontier hf
    obtain ⟨before,p,after,hr,heq⟩ :=
      (mem_firstExitNextSelectionCandidates_iff g frontier.selectedPrefix
        frontier.remaining frontier.positive frontier.mass candidate).mp hc
    have hsel' : candidate.selectedPrefix=p::frontier.selectedPrefix := by rw [heq]
    have hbound (r : ℕ) (hm : r∈candidate.selectedPrefix) :
        (r:ℝ)<(N:ℝ)^thirdPrefixRho := by
      apply mem_roughPrimeUniverse_upper
      rw [hsel'] at hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hsub.subset (List.mem_append.mpr (Or.inr (by simp [hr])))
      · exact hsub.subset (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr hm)))
    have h3 : candidate.selectedPrefix.length=3 := hlen
    obtain ⟨p3, t2, ht3, hl2⟩ := List.length_eq_succ_iff.mp h3
    obtain ⟨p2, t1, ht2, hl1⟩ := List.length_eq_succ_iff.mp hl2
    obtain ⟨p1, t0, ht1, hl0⟩ := List.length_eq_succ_iff.mp hl1
    have ht0 : t0=[] := List.length_eq_zero_iff.mp hl0
    have hsel : candidate.selectedPrefix=[p3,p2,p1] := by
      rw [←ht3,←ht2,←ht1,ht0]
    have hp3 := hprime p3 (by simp [hsel])
    have hp1 := hbound p1 (by simp [hsel])
    have hp2 := hbound p2 (by simp [hsel])
    have hsort' : p3<p2 ∧ p2<p1 := by
      rw [hsel] at hsort
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at hsort
      exact ⟨hsort.1 p2 (by simp),hsort.2.1 p1 (by simp)⟩
    have hrem : candidate.remaining=roughPrimeUniverse N cap 0 (p3:ℝ) := by
      simpa only [hsel,List.headD_cons] using hremaining
    have hsign' : candidate.positive=false := by
      simpa [hsel,evenListLength] using hsign
    rw [if_pos ht,hsign',hsel,hrem]
    simp only [List.headD_cons]
    exact tail_three_density_difference e h mesh N cap p1 p2 p3 hN he hh hp3
      hsort'.1 hsort'.2 hp1 hp2 (hsel ▸ ht) candidate.mass
  · rw [if_neg ht]
    have hsame : policy e h mesh N candidate.positive candidate.selectedPrefix =
        old e h mesh N candidate.positive candidate.selectedPrefix := by
      simp only [policy,if_neg ht,old]
    rw [hsame]
    by_cases htest : old e h mesh N candidate.positive candidate.selectedPrefix=true
    · simp only [if_pos htest]
      rw [outside_continuation e h mesh N _ _ _ _ (by omega) ht,sub_self]
    · simp [htest]

end
end ImbalancedChen.P3BCausalTailBV
