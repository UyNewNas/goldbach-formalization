import ImbalancedChen.P3BActualAttachedCoarseCap
import ImbalancedChen.ActualExtendedThirdDyadicCoverage
import ImbalancedChen.ActualFirstExitDensityProjection

/-! The literal compact third policy at a presieve cutoff that covers all
of its actual third ancestors. The original first stop supplies the first
coordinate's exact grid licence. The small-prime attachment reserve is
uniform in the later compact-policy choices. -/
namespace ImbalancedChen.P3BActualCompactPresieveAlignment

noncomputable section
open Classical Filter Finset VariableEnvelope
open Part3.ActualAttachedRoughFrontier
open scoped List Topology

private theorem active_of_actual_first_stop {e h : ℝ} {m N p : ℕ} {history : List ℕ}
    (hstop : actualExtendedThirdCompactFirstStop e m N [p])
    (ht₀ : primeHistoryLogCoordinates N 3 history 0 = primeHistoryLogCoordinates N 1 [p] 0)
    (horder : primeHistoryLogCoordinates N 3 history ∈ actualExtendedThirdClosedOrder)
    (hz : h + actualExtendedThirdDyadicStep m ≤ primeHistoryLogCoordinates N 3 history 2) :
    actualExtendedThirdCompactActive e h m N history := by
  let t := primeHistoryLogCoordinates N 3 history
  obtain ⟨i, hlo, hhi, hStop⟩ := hstop
  rw [← ht₀] at hlo hhi
  have htρ : t 0 < thirdPrefixRho := hhi.trans_le (actualExtendedThirdDyadic_bounds _ _ _).2.2
  obtain ⟨j, hj⟩ := exists_actualExtendedThirdOwnedCell horder htρ
  let j' : ActualExtendedThirdDyadicLabel m := fun k => if k = 0 then i else j k
  have hj' : t ∈ actualExtendedThirdOwnedCell m j' := by
    refine ⟨?_, hj.2⟩
    intro k hk
    by_cases h0 : k = 0
    · subst k
      exact ⟨by simpa only [j', if_pos rfl, actualExtendedThirdDyadicLo] using hlo,
        by simpa only [j', if_pos rfl, actualExtendedThirdDyadicHi] using hhi⟩
    · have hc := hj.1 k hk
      simpa only [actualExtendedThirdDyadicLo, actualExtendedThirdDyadicHi, j', if_neg h0] using hc
  have hEq : j' = j := actualExtendedThirdOwnedCell_unique hj' hj
  have hFirst : actualExtendedThirdDyadicHi m j 0 ≤ thirdPrefixRho - 4 * e := by
    rw [← hEq]
    simpa only [actualExtendedThirdDyadicHi, j', if_pos rfl] using hStop
  have hThird := (hj.1 2 (Set.mem_univ _)).2
  rw [actualExtendedThirdDyadicHi_eq_lo_add_step] at hThird
  refine ⟨j, mem_filter.mpr ⟨mem_actualExtendedThirdRetainedCells.mpr
    ⟨⟨t, actualExtendedThirdOwnedCell_subset_physicalCell m j hj⟩, hFirst⟩, ?_⟩, hj⟩
  linarith

private theorem physicalLevel_le_bufferedCap {e : ℝ} {m : ℕ}
    {j : ActualExtendedThirdDyadicLabel m} (he : 0 ≤ e)
    {t : Fin 3 → ℝ} (ht : t ∈ actualExtendedThirdPhysicalCell m j) :
    actualExtendedThirdPhysicalLevel e m j ≤ VariableEnvelope.cap - 2 * e := by
  have hGamma := actualExtendedThirdPhysicalGamma_le_envelope he ht
  have hEnvelope : actualExtendedThirdEnvelope (t 0) (t 1) (t 2) ≤ VariableEnvelope.cap := by
    unfold actualExtendedThirdEnvelope
    split_ifs with hμ
    · exact original_le_cap ⟨ht.2.1, ht.2.2.1, ht.2.2.2, hμ⟩
    · exact v_le_cap _
  unfold actualExtendedThirdPhysicalLevel thirdPrefixBufferedCap
  exact (min_le_right _ _).trans (sub_le_sub_right (hGamma.trans hEnvelope) _)

private theorem word_size_le_of_rank_le_two {N cap : ℕ} {w : ℝ}
    (hN : (1 : ℝ) ≤ N) (ps : List ℕ)
    (hsub : ps <+ roughPrimeUniverse N cap w ((N : ℝ)^thirdPrefixRho))
    (hlen : ps.length ≤ 2) :
    (ps.prod : ℝ) ≤ (N : ℝ)^(2*thirdPrefixRho) := by
  let z := (N : ℝ)^thirdPrefixRho
  have hz : 1 ≤ z := Real.one_le_rpow hN (by norm_num [thirdPrefixRho])
  have hP := List.prod_map_le_prod_map₀ (s := ps)
    (fun p : ℕ => (p : ℝ)) (fun _ : ℕ => z) (fun p _ => Nat.cast_nonneg p)
    (fun p hp => (mem_roughPrimeUniverse_upper (hsub.subset hp)).le)
  calc
    (ps.prod : ℝ) ≤ z^ps.length := by
      simpa only [List.map_const', List.prod_replicate, actualNatList_cast_prod] using hP
    _ ≤ z^(2 : ℕ) := pow_le_pow_right₀ hz hlen
    _ = _ := by rw [show z = _ from rfl, pow_two, ← Real.rpow_add (zero_lt_one.trans_le hN), two_mul]

/-- Every actually retained rough word of rank at least three is in its
own third cell when the original rough cutoff covers the activation floor. -/
theorem valid_word_third_active_of_presieve
    {e h epsilon : ℝ} {m N cap : ℕ} {ps : List ℕ} (hN : 1 < N)
    (halign : h + actualExtendedThirdDyadicStep m ≤ epsilon ^ 2)
    (hsub : ps <+ roughPrimeUniverse N cap ((N : ℝ)^(epsilon^2)) ((N : ℝ)^thirdPrefixRho))
    (hrank : 3 ≤ ps.length)
    (hvalid : FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h m N) [] true ps) :
    actualExtendedThirdCompactActive e h m N (rosserAncestor 3 ps.reverse) := by
  let retain := actualExtendedThirdCompactUpperPolicy e h m N
  let w := (N : ℝ)^(epsilon^2)
  let z := (N : ℝ)^thirdPrefixRho
  have hprime (p : ℕ) (hp : p ∈ roughPrimeUniverse N cap w z) := mem_roughPrimeUniverse_prime hp
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNreal
  have hLog := Real.log_pos hNreal
  obtain ⟨p₀, p₁, p₂, tail, rfl⟩ : ∃ p₀ p₁ p₂ tail, ps = p₀ :: p₁ :: p₂ :: tail := by
    cases ps with
    | nil => simp at hrank
    | cons p₀ ps =>
      cases ps with
      | nil => simp at hrank
      | cons p₁ ps =>
        cases ps with
        | nil => simp at hrank
        | cons p₂ tail => exact ⟨p₀,p₁,p₂,tail,rfl⟩
  have hs : rosserAncestor 3 (p₀ :: p₁ :: p₂ :: tail).reverse = [p₂,p₁,p₀] := by
    simp [rosserAncestor, List.reverse_cons, List.append_assoc, List.length_reverse]
  rw [hs]
  have hpr₀ := hprime p₀ (hsub.subset List.mem_cons_self)
  have hpr₂ := hprime p₂ (hsub.subset (by simp))
  have hstop := hvalid.1
  change retain false [p₀] = true at hstop
  rw [show retain false [p₀] = actualExtendedThirdCompactInitialPolicy e m N false [p₀] from
    actualExtendedThirdCompactUpperPolicy_through_two e h m N false [p₀] (by simp)] at hstop
  have hfirst := ((actualExtendedThirdCompactInitialPolicy_first_iff e m N p₀ hpr₀.pos).mp hstop).2
  have hdesc := (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
  have hp₁₀ : p₁ < p₀ := (List.pairwise_cons.mp hdesc).1 p₁ List.mem_cons_self
  have hp₂₁ : p₂ < p₁ :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdesc).2).1 p₂ List.mem_cons_self
  have hcoord {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
      Real.log (u : ℝ) / Real.log N ≤ Real.log (v : ℝ) / Real.log N :=
    div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu)
      (by exact_mod_cast huv)) hLog.le
  have h₂ : epsilon^2 ≤ Real.log (p₂ : ℝ) / Real.log N := by
    apply (le_div_iff₀ hLog).mpr
    have hlow := Real.log_le_log (Real.rpow_pos_of_pos hNp _)
      (mem_roughPrimeUniverse_lower (hsub.subset (show p₂ ∈ p₀ :: p₁ :: p₂ :: tail by simp)))
    rw [Real.log_rpow hNp] at hlow
    simpa only [mul_comm] using hlow
  apply active_of_actual_first_stop hfirst
  · rfl
  · exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hpr₂.pos)) hLog.le,
      hcoord hpr₂.pos hp₂₁.le, hcoord (hpr₂.pos.trans hp₂₁) hp₁₀.le⟩
  · exact halign.trans h₂

/-- The actual attached compact coefficient lies strictly inside the
frozen high-rank ceiling when the cofinal presieve is above the
third-activation floor plus one mesh width. This is the original
coefficient, including the analogous bound for rough ranks zero to two. -/
theorem attachedUpperCoefficient_lt_bufferedCap
    {e h epsilon : ℝ} {m N q : ℕ} (cap : ℕ → ℕ) (hN : 2 ≤ N)
    (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hε : epsilon ≤ e)
    (halign : h + actualExtendedThirdDyadicStep m ≤ epsilon ^ 2)
    (hq : attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N q ≠ 0) :
    (q : ℝ) < (N : ℝ) ^ (VariableEnvelope.cap - e) := by
  let w := (N : ℝ)^(epsilon ^ 2)
  let z := (N : ℝ)^thirdPrefixRho
  let retain := actualExtendedThirdCompactUpperPolicy e h m N
  let carrier := roughPrimeUniverse N (cap N) w z
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp := zero_lt_one.trans hNreal
  obtain ⟨a, _ha, b, hb, hprod, haLvl, _hbne⟩ :=
    actualSmallRoughRho_ne_zero_factors (retain false) N (cap N) w z ((N : ℝ)^epsilon)
      (by simpa only [attachedUpperCoefficient, one_mul] using hq)
  rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    retain (actualExtendedThirdCompactUpperPolicy_even e h m N) N (cap N) w z] at hb
  obtain ⟨ps, hsub, hvalid, hps⟩ :=
    (mem_firstExitRetainedModuli_iff_validSelection retain carrier b).mp hb
  have hbBound : (b : ℝ) ≤ (N : ℝ)^(VariableEnvelope.cap - 2*e) := by
    by_cases hrank : 3 ≤ ps.length
    · have hprime (p : ℕ) (hp : p ∈ carrier) := mem_roughPrimeUniverse_prime hp
      obtain ⟨state, hstate, hselected⟩ :=
        valid_selection_frontier_witness retain (fun _ => 1) hsub [] true 1 hvalid
      have hsel : state.selectedPrefix = ps.reverse := by simpa only [List.append_nil] using hselected
      have hsorted : (carrier.reverse ++ ([] : List ℕ)).Pairwise (· < ·) := by
        simpa only [List.append_nil, List.pairwise_reverse] using
          roughPrimeUniverse_pairwise_gt N (cap N) w z
      have hAdm := mem_firstExitDepthFrontier_thirdCapped_valid
        (actualExtendedThirdCompactInitialPolicy e m N) (actualExtendedThirdCompactRawLevel e h m N)
        (0+ps.length) (fun _ => 1) [] carrier true 1 (by simp) rfl hprime hsorted state hstate
      have hProd := (hAdm.1 (by simpa only [hsel, List.length_reverse] using hrank)).1
      have hCell : actualExtendedThirdCompactActive e h m N (rosserAncestor 3 state.selectedPrefix) := by
        rw [hsel]
        exact valid_word_third_active_of_presieve (by omega : 1 < N) halign hsub hrank hvalid
      obtain ⟨j, hj, ht⟩ := hCell
      rw [actualExtendedThirdCompactRawLevel_on_cell hj ht] at hProd
      rw [hsel, List.prod_reverse, hps] at hProd
      exact hProd.le.trans (Real.rpow_le_rpow_of_exponent_le hNreal.le
        (physicalLevel_le_bufferedCap he₀ (actualExtendedThirdOwnedCell_subset_physicalCell _ _ ht)))
    · rw [← hps]
      exact (word_size_le_of_rank_le_two hNreal.le ps hsub (by omega)).trans
        (Real.rpow_le_rpow_of_exponent_le hNreal.le (by
          change (2 : ℝ) * (19 / 96) ≤ (153 / 256) - 2*e
          linarith))
  have hbPos : (0 : ℝ) < b := by
    rw [← hps]
    exact_mod_cast (List.prod_pos (fun p hp => (mem_roughPrimeUniverse_prime (hsub.subset hp)).pos))
  calc
    (q : ℝ) = (a : ℝ)*(b : ℝ) := by rw [hprod, Nat.cast_mul]
    _ < (N : ℝ)^epsilon * (b : ℝ) := mul_lt_mul_of_pos_right haLvl hbPos
    _ ≤ (N : ℝ)^epsilon * (N : ℝ)^(VariableEnvelope.cap - 2*e) :=
      mul_le_mul_of_nonneg_left hbBound (Real.rpow_nonneg hNp.le _)
    _ = (N : ℝ)^(epsilon + (VariableEnvelope.cap - 2*e)) := (Real.rpow_add hNp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNreal.le (by linarith)

/-- Choose the original attachment precision before a sufficiently small
positive activation floor and an arbitrary sufficiently fine grid. Both
the stronger physical support and the existing full signed density
comparison apply to the same coefficient. The floor can be below any
prescribed positive cutoff used in the manuscript's tail estimate. -/
theorem exists_compact_presieve_aligned
    {e eta H : ℝ} (he₀ : 0 < e) (he : e ≤ 1 / 384) (heta : 0 < eta) (hH : 0 < H) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < e ∧ epsilon^2 ≤ thirdPrefixRho ∧
      ∃ h : ℝ, 0 < h ∧ h ≤ H ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
        actualExtendedThirdDyadicStep m ≤ e / 2 ∧
        h + actualExtendedThirdDyadicStep m ≤ epsilon^2 ∧
        ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
          let cap := fun T : ℕ => ⌈(T : ℝ)^thirdPrefixRho⌉₊
          let z := (N : ℝ)^thirdPrefixRho
          let retain := fun T => actualExtendedThirdCompactUpperPolicy e h m T false
          let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N
          let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
          (∀ q, rho q ≠ 0 → (q : ℝ) < (N : ℝ)^(VariableEnvelope.cap - e)) ∧
          physicalDensitySum Q rho ≤
            reciprocalTotientDensity (fixedRoughSupport (retain N) N (cap N) 0 z)
              (fixedRoughCoefficient (retain N) N (cap N) 0 z) +
            eta * singularSeries N / Real.log (N : ℝ) := by
  obtain ⟨epsilon, hε, _, hεe, hε2, N₀, hN₀, hReserve⟩ :=
    exists_actualSmallRoughRho_density_le_full_reserve
      1 thirdPrefixRho eta e (by norm_num) (by norm_num [thirdPrefixRho]) heta he₀
  have hPositive : 0 < epsilon^2 / 2 := by positivity
  let h := min H (epsilon^2 / 2)
  have hh : 0 < h := lt_min hH hPositive
  have hMesh := tendsto_actualExtendedThirdDyadicStep.eventually
    (gt_mem_nhds (lt_min (half_pos he₀) hPositive))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hMesh
  refine ⟨epsilon, hε, hεe, hε2, h, hh, min_le_left _ _, m₀, ?_⟩
  intro m hm
  have hstep : actualExtendedThirdDyadicStep m < min (e/2) (epsilon^2/2) := hm₀ m hm
  have halign : h + actualExtendedThirdDyadicStep m ≤ epsilon^2 := by
    have hsmall := hstep.le.trans (min_le_right _ _)
    have hhalf : h ≤ epsilon^2/2 := min_le_right _ _
    linarith
  refine ⟨hstep.le.trans (min_le_left _ _), halign, N₀, hN₀, ?_⟩
  intro N hN hEven cap z retain Q rho
  refine ⟨fun q hq => attachedUpperCoefficient_lt_bufferedCap
    cap (hN₀.trans hN) he₀.le he hεe.le halign hq, ?_⟩
  have hcap : (N : ℝ)^(1*thirdPrefixRho) ≤ (cap N : ℝ) := by
    simpa only [cap, one_mul] using Nat.le_ceil ((N : ℝ)^thirdPrefixRho)
  have hQ : Q = actualSmallRoughModuli (retain N) N (cap N) ((N : ℝ)^epsilon^2) z := by
    simp only [Q, attachedUpperModuli, z, one_mul]
  have hRho : rho = actualSmallRoughRho (retain N) N (cap N) ((N : ℝ)^epsilon^2) z
      ((N : ℝ)^epsilon) := by
    funext q
    simp only [rho, attachedUpperCoefficient, z, one_mul]
  rw [hQ, hRho]
  simpa only [one_mul, z] using hReserve N hN hEven (cap N) hcap (retain N)

end
end ImbalancedChen.P3BActualCompactPresieveAlignment
