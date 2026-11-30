import ImbalancedChen.P3BCausalTailPrimeMoment
import Batteries.Tactic.OpenPrivate

/-! The genuine raw density increment is bounded by a uniform O(h^(1/4)).
A quarter moment pays all third-prime histories down to p3=3. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open private g old oldCap newCap from ImbalancedChen.P3BCausalTailRootDensity
open private recover_prime weight_nonneg from ImbalancedChen.P3BCausalTailPrimeMoment

private def tupleIncrement (e h : ℝ) (N cap : ℕ) (p : Fin 3 → ℕ) : ℝ :=
  if logCoord N (p 2)<h then
    actualSmallRosserMinusDensity N cap (p 2) (oldCap e N/((∏ i,p i:ℕ):ℝ)) -
    actualSmallRosserMinusDensity N cap (p 2) (newCap N/((∏ i,p i:ℕ):ℝ))
  else 0

private theorem root_diff_eq_tuples (e h : ℝ) (mesh N cap : ℕ)
    (hn : 1<N) (he : e ≤ 1/1000) (hh : h ≤ thirdPrefixTailMargin/4) :
    firstExitRetainedPolynomial (policy e h mesh N) g [] true 1
      (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)) -
    firstExitRetainedPolynomial (old e h mesh N) g [] true 1
      (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)) =
      ∑ p ∈ firstExitFrontierTuples 2 (old e h mesh N)
        (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)),
        (∏ i,primeWeight (p i))*tupleIncrement e h N cap p := by
  rw [root_raw_density_difference e h mesh N cap hn he hh]
  change _ = ∑ p ∈ _, (∏ i,1/((p i:ℝ)-1))*tupleIncrement e h N cap p
  rw [←actualPrimeFrontier_candidates_weighted_sum_eq_tuple_sum 2 (old e h mesh N)
    g N cap 0 ((N:ℝ)^thirdPrefixRho) (tupleIncrement e h N cap)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frontier hf
  apply congrArg List.sum
  apply List.map_congr_left
  intro candidate hc
  obtain ⟨hlen,hsort,hP,hcut,hremaining,hsign,hmass,hprime⟩ :=
    actualPrimeNextSelection_geometry 2 (old e h mesh N) N cap
      ((N:ℝ)^thirdPrefixRho) frontier hf candidate hc
  have hl : candidate.selectedPrefix.length=3 := hlen
  have hlast : primeHistoryTuple 3 candidate.selectedPrefix 2=candidate.selectedPrefix.headD 0 :=
    primeHistoryTuple_last hl
  have ht : isTail h N candidate.selectedPrefix ↔
      logCoord N (primeHistoryTuple 3 candidate.selectedPrefix 2)<h := by
    unfold isTail
    rw [rosserAncestor_self_of_length 3 candidate.selectedPrefix hl]
    simp only [hl,le_refl,true_and,primeHistoryLogCoordinates,logCoord]
  rw [hmass]
  unfold tupleIncrement
  rw [primeHistoryTuple_prod hl,hlast]
  rw [hlast] at ht
  by_cases htail : logCoord N (candidate.selectedPrefix.headD 0)<h
  · simp only [htail,if_pos,ht.mpr htail]
  · have hnot : ¬isTail h N candidate.selectedPrefix := fun H=>htail (ht.mp H)
    rw [if_neg hnot,if_neg htail,mul_zero]

private def residualFloor : ℝ := 19/256

private theorem tuple_increment_bound (M : ℝ) (hM : 0<M)
    (hdef : ∀ N cap : ℕ, 1<N → Even N → ∀ w L a : ℝ,
      2<w → w ≤ (cap:ℝ) → 2 ≤ L → w ≤ L → 0<a →
      (N:ℝ)^a ≤ L → 2 ≤ roundedSieveCoordinate L w →
      Real.exp 1 ≤ Real.log (⌈L⌉₊:ℝ) →
      (Real.log (N:ℝ)/singularSeries N)*deficit N cap w L ≤ (M/a^2)*(Real.log w/Real.log (N:ℝ)))
    (e h : ℝ) (N cap : ℕ) (hn : 1<N) (hEven : Even N)
    (he : e ≤ 1/1000) (hh : h ≤ thirdPrefixTailMargin/4)
    (hlarge : max 2 (Real.exp (Real.exp 1)) ≤ (N:ℝ)^residualFloor)
    (p : Fin 3→ℕ) (hp : ∀ i,(p i).Prime ∧ 2<p i ∧ p i<cap ∧ (p i:ℝ)<(N:ℝ)^thirdPrefixRho)
    (ht : logCoord N (p 2)<h) :
    (Real.log (N:ℝ)/singularSeries N)*tupleIncrement e h N cap p ≤ (M/residualFloor^2)*logCoord N (p 2) := by
  let t := fun i : Fin 3=>logCoord N (p i)
  let B := ((∏ i,p i:ℕ):ℝ)
  let L := newCap N/B
  let Lold := oldCap e N/B
  let d := tailCap-(t 0+t 1+t 2)
  have hnR : (1:ℝ)<N := by exact_mod_cast hn
  have hn0 : (0:ℝ)<N := by positivity
  have hlogN := Real.log_pos hnR
  have htpos (i : Fin 3) : 0<t i := logCoord_pos hn (hp i).2.1
  have htrho (i : Fin 3) : t i<thirdPrefixRho := by
    have h := (hp i).2.2.2
    rw [←recover_prime hn (hp i).2.1] at h
    exact (Real.rpow_lt_rpow_left_iff hnR).mp h
  have hB : 0<B := by
    unfold B
    exact_mod_cast Finset.prod_pos (fun i _ => (hp i).1.pos)
  have hBpow : B=(N:ℝ)^(t 0+t 1+t 2) := by
    unfold B
    rw [Nat.cast_prod,Fin.prod_univ_three]
    rw [←recover_prime hn (hp 0).2.1,←recover_prime hn (hp 1).2.1,
      ←recover_prime hn (hp 2).2.1]
    rw [←Real.rpow_add hn0,←Real.rpow_add hn0]
  have hLpow : L=(N:ℝ)^d := by
    dsimp only [L,newCap,d]
    rw [hBpow,Real.rpow_sub hn0]
  have hda : residualFloor ≤ d := by
    have h0 := htrho 0
    have h1 := htrho 1
    change t 2<h at ht
    dsimp [residualFloor,d,tailCap,thirdPrefixRho,thirdPrefixTailMargin] at *
    linarith
  have ha : 0<residualFloor := by norm_num [residualFloor]
  have hdt : 2*t 2 ≤ d := by
    have ht2 : t 2<h := ht
    have h0 := htrho 0
    have h1 := htrho 1
    dsimp [d,tailCap,thirdPrefixRho,thirdPrefixTailMargin] at *
    linarith
  have hpow : (N:ℝ)^residualFloor ≤ L := by
    rw [hLpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR.le hda
  have hL2 : 2 ≤ L := (le_max_left _ _).trans (hlarge.trans hpow)
  have hL1 : 1<L := by linarith
  have hw2 : (2:ℝ)<p 2 := by exact_mod_cast (hp 2).2.1
  have hwcap : (p 2:ℝ) ≤ cap := by exact_mod_cast (hp 2).2.2.1.le
  have hwL : (p 2:ℝ) ≤ L := by
    rw [←recover_prime hn (hp 2).2.1,hLpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR.le (by linarith [htpos 2])
  have hlogw : 0<Real.log (p 2:ℝ) := Real.log_pos (by linarith)
  have hlogL : Real.log L=d*Real.log (N:ℝ) := by
    rw [hLpow,Real.log_rpow hn0]
  have hlogwEq : Real.log (p 2:ℝ)=t 2*Real.log (N:ℝ) := by
    dsimp [t,logCoord]
    field_simp [hlogN.ne']
  have hlogceil : Real.log L ≤ Real.log (⌈L⌉₊:ℝ) :=
    Real.log_le_log (by linarith) (Nat.le_ceil L)
  have hs : 2 ≤ roundedSieveCoordinate L (p 2) := by
    unfold roundedSieveCoordinate
    apply (le_div_iff₀ hlogw).mpr
    rw [hlogwEq]
    exact (by nlinarith only [mul_le_mul_of_nonneg_right hdt hlogN.le,hlogL] :
      2*(t 2*Real.log (N:ℝ)) ≤ Real.log L).trans hlogceil
  have hlog : Real.exp 1 ≤ Real.log (⌈L⌉₊:ℝ) := by
    have hexp : Real.exp (Real.exp 1) ≤ L := (le_max_right _ _).trans (hlarge.trans hpow)
    have H := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at H
    exact H.trans hlogceil
  have hlevels : L ≤ Lold := by
    apply div_le_div_of_nonneg_right _ hB.le
    unfold newCap oldCap
    apply Real.rpow_le_rpow_of_exponent_le hnR.le
    norm_num [tailCap,thirdPrefixTheta] at *
    linarith
  have holddef := deficit_nonneg N cap hEven (hwL.trans hlevels) (hL1.trans_le hlevels)
  have hincr : tupleIncrement e h N cap p ≤ deficit N cap (p 2) L := by
    unfold tupleIncrement
    rw [if_pos ht]
    change actualSmallRosserMinusDensity N cap (p 2) Lold -
      actualSmallRosserMinusDensity N cap (p 2) L ≤ _
    unfold deficit at holddef ⊢
    linarith
  exact (mul_le_mul_of_nonneg_left hincr (div_nonneg hlogN.le (singularSeries_pos N).le)).trans
    (hdef N cap hn hEven (p 2) L residualFloor hw2 hwcap hL2 hwL ha hpow hs hlog)

private theorem quarter_product_bound {h x y z : ℝ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hzy : z ≤ y) (hzx : z ≤ x) (hzh : z ≤ h) :
    z ≤ h^(1/4:ℝ)*(x^(1/4:ℝ)*y^(1/4:ℝ)*z^(1/4:ℝ)) := by
  have hr : 0 ≤ z^(1/4:ℝ) := by positivity
  have hpow : (z^(1/4:ℝ))^4=z := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hz.le]
    norm_num
  have hh := Real.rpow_le_rpow hz.le hzh (by norm_num : (0:ℝ) ≤ 1/4)
  have h1 := Real.rpow_le_rpow hz.le hzx (by norm_num : (0:ℝ) ≤ 1/4)
  have h2 := Real.rpow_le_rpow hz.le hzy (by norm_num : (0:ℝ) ≤ 1/4)
  calc
    z = (z^(1/4:ℝ))^4 := hpow.symm
    _ = z^(1/4:ℝ)*(z^(1/4:ℝ)*z^(1/4:ℝ)*z^(1/4:ℝ)) := by ring
    _ ≤ _ := mul_le_mul hh
      (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hr (by positivity)) hr)
      (mul_nonneg (mul_nonneg hr hr) hr) (Real.rpow_nonneg (hz.le.trans hzh) _)

/-- The actual corrected and original root polynomials, not a surrogate
tuple model, have a uniform vanishing tail density cost. -/
theorem exists_root_raw_density_tail_bound :
    ∃ C : ℝ, 0<C ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N ≥ N0, Even N → ∀ (e h : ℝ) (mesh cap : ℕ),
        e ≤ 1/1000 → 0<h → h ≤ thirdPrefixTailMargin/4 →
        (Real.log (N:ℝ)/singularSeries N)*
          (firstExitRetainedPolynomial (policy e h mesh N) primeWeight [] true 1
            (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)) -
          firstExitRetainedPolynomial (actualExtendedThirdCompactUpperPolicy e h mesh N)
            primeWeight [] true 1 (roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho))) ≤ C*h^(1/4:ℝ) := by
  obtain ⟨M,hM,hdef⟩ := exists_deficit_normalized_tail
  obtain ⟨H,hH,hmoment⟩ := exists_prime_quarter_moment
  have ha : 0<residualFloor := by norm_num [residualFloor]
  have hev : ∀ᶠ N : ℕ in atTop, max 2 (Real.exp (Real.exp 1)) ≤ (N:ℝ)^residualFloor :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp hev
  refine ⟨(M/residualFloor^2)*H^3,by positivity,max N0 2,le_max_right _ _,?_⟩
  intro N hN hEven e h mesh cap he hh hsmall
  have hn : 1<N := by omega
  have hnR : (1:ℝ)<N := by exact_mod_cast hn
  have hlog := Real.log_pos hnR
  have hlarge := hN0 N ((le_max_left _ _).trans hN)
  let U := roughPrimeUniverse N cap 0 ((N:ℝ)^thirdPrefixRho)
  let S := roughPrimeFinset N cap 0 ((N:ℝ)^thirdPrefixRho)
  let T := firstExitFrontierTuples 2 (old e h mesh N) U
  let k := Real.log (N:ℝ)/singularSeries N
  let A := M/residualFloor^2
  have hk : 0 ≤ k := div_nonneg hlog.le (singularSeries_pos N).le
  have hA : 0 ≤ A := by positivity
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2<p ∧ p<cap ∧ (p:ℝ)<(N:ℝ)^thirdPrefixRho := by
    obtain ⟨hpc,hprime,hnot,_,hhi⟩ := mem_roughPrimeFinset.mp hp
    have hodd := actualSmallPrimeFinset_odd_of_even hEven
      (show p ∈ actualSmallPrimeFinset N cap ((N:ℝ)^thirdPrefixRho) from hp)
    exact ⟨hprime,hodd.2,hpc,hhi⟩
  have hcoords (p : ℕ) (hp : p ∈ S) : logCoord N p<thirdPrefixRho := by
    have h := (hS p hp).2.2.2
    rw [←recover_prime hn (hS p hp).2.1] at h
    exact (Real.rpow_lt_rpow_left_iff hnR).mp h
  have hSm := hmoment N hn 1 (by norm_num) S (by
    intro p hp
    exact ⟨(hS p hp).1,(hS p hp).2.1,
      (hcoords p hp).trans (by norm_num [thirdPrefixRho])⟩)
  have hsum : (∑ p ∈ S,momentWeight N p) ≤ H := by simpa using hSm
  have hnonneg (p : ℕ) (hp : p ∈ S) : 0 ≤ momentWeight N p := by
    unfold momentWeight
    exact mul_nonneg (weight_nonneg (hS p hp).2.1)
      (Real.rpow_nonneg (logCoord_pos hn (hS p hp).2.1).le _)
  have hmem (p : Fin 3→ℕ) (hp : p ∈ T) : StrictAnti p ∧ ∀ i,p i ∈ S := by
    have H := (mem_firstExitFrontierTuples_iff_of_decreasing 2 (old e h mesh N) U
      (roughPrimeUniverse_pairwise_gt N cap 0 ((N:ℝ)^thirdPrefixRho)) p).mp hp
    refine ⟨H.1,?_⟩
    intro i
    exact (mem_roughPrimeFinset.mpr (mem_roughPrimeUniverse.mp (H.2.1 i)))
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin 3=>S) := by
    intro p hp
    exact Fintype.mem_piFinset.mpr (hmem p hp).2
  have hroot := root_diff_eq_tuples e h mesh N cap hn he hsmall
  change k*(firstExitRetainedPolynomial (policy e h mesh N) g [] true 1 U -
    firstExitRetainedPolynomial (old e h mesh N) g [] true 1 U) ≤ _
  rw [hroot,Finset.mul_sum]
  change (∑ p ∈ T,k*((∏ i,primeWeight (p i))*tupleIncrement e h N cap p)) ≤ _
  calc
    _ ≤ ∑ p ∈ T,A*h^(1/4:ℝ)*(∏ i,momentWeight N (p i)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hm := hmem p hp
      have hw (i : Fin 3) := hS (p i) (hm.2 i)
      have htpos (i : Fin 3) := logCoord_pos hn (hw i).2.1
      have hwp : 0 ≤ ∏ i,primeWeight (p i) :=
        Finset.prod_nonneg (fun i _=>weight_nonneg (hw i).2.1)
      by_cases ht : logCoord N (p 2)<h
      · have hinc := tuple_increment_bound M hM hdef e h N cap hn hEven he hsmall hlarge p hw ht
        have horder {i j : Fin 3} (hij : i<j) : logCoord N (p j) ≤ logCoord N (p i) := by
          unfold logCoord
          apply div_le_div_of_nonneg_right _ hlog.le
          exact Real.log_le_log (by have := (hw j).2.1; positivity)
            (by exact_mod_cast (hm.1 hij).le)
        have hquarter := quarter_product_bound (htpos 0) (htpos 1) (htpos 2)
          (horder (show (1:Fin 3)<2 by decide)) (horder (show (0:Fin 3)<2 by decide)) ht.le
        calc
          _ = (∏ i,primeWeight (p i))*(k*tupleIncrement e h N cap p) := by ring
          _ ≤ (∏ i,primeWeight (p i))*(A*logCoord N (p 2)) :=
            mul_le_mul_of_nonneg_left hinc hwp
          _ ≤ (∏ i,primeWeight (p i))*(A*(h^(1/4:ℝ)*
              (logCoord N (p 0)^(1/4:ℝ)*logCoord N (p 1)^(1/4:ℝ)*logCoord N (p 2)^(1/4:ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquarter hA) hwp
          _ = _ := by
            change (∏ i : Fin 3,primeWeight (p i))*
              (A*(h^(1/4:ℝ)*(logCoord N (p 0)^(1/4:ℝ)*logCoord N (p 1)^(1/4:ℝ)*logCoord N (p 2)^(1/4:ℝ)))) =
              A*h^(1/4:ℝ)*(∏ i : Fin 3,momentWeight N (p i))
            simp only [momentWeight,Fin.prod_univ_three]
            ring
      · simp only [tupleIncrement,if_neg ht,mul_zero]
        exact mul_nonneg (mul_nonneg hA (by positivity))
          (Finset.prod_nonneg (fun i _=>hnonneg _ (hm.2 i)))
    _ = A*h^(1/4:ℝ)*(∑ p ∈ T,∏ i,momentWeight N (p i)) := by rw [Finset.mul_sum]
    _ ≤ A*h^(1/4:ℝ)*(∑ p ∈ Fintype.piFinset (fun _ : Fin 3=>S),
          ∏ i,momentWeight N (p i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _=>Finset.prod_nonneg (fun i _=>hnonneg _ (Fintype.mem_piFinset.mp hp i))))
        (by positivity)
    _ = A*h^(1/4:ℝ)*(∑ p ∈ S,momentWeight N p)^3 := by rw [←Finset.sum_pow']
    _ ≤ A*h^(1/4:ℝ)*H^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg hnonneg) hsum 3)
        (by positivity)
    _ = _ := by unfold A; ring

end
end ImbalancedChen.P3BCausalTailBV
