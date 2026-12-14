import ImbalancedChen.P5OriginalLowerGainFullLimit
import ImbalancedChen.P5OriginalLockedF072F074

/-!
F075.raw.rev2: ordinary fourth/fifth history and literal sourceBank restoration
are disjoint. The third ideal cap is bounded by the original m800 box
envelope, including every original mask and the W plane. The clipped
restoration slab lies strictly above that envelope. No new policy or numerical
certificate is introduced.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Set
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

/-- The diagonal third envelope is dominated by any box enclosing its
three active coordinates. The unused coordinates need not agree. -/
theorem f075_ideal_third_envelope_le_box (lo hi x : Fin 5 → ℝ)
    (hx : ∀ i : Fin 5, i.val < 3 → lo i ≤ x i ∧ x i ≤ hi i) :
    thirdBoxUpper x x ≤ thirdBoxUpper lo hi := by
  have hbase : (249 / 448 : ℝ) ≤ thirdBoxUpper lo hi := by
    unfold thirdBoxUpper
    exact le_max_left _ _
  have hW := third_W_le_boxUpper lo hi (x 2) (hx 2 (by decide)).1
  unfold thirdBoxUpper
  apply max_le
  · exact hbase
  apply max_le
  · exact hW
  apply Finset.sup'_le
  intro I hI
  have hmask : ∀ i ∈ I, i.val < 3 := by
    intro i hi
    have hsub : I ⊆ Finset.univ.filter (fun j : Fin 5 => j.val < 3) :=
      Finset.mem_powerset.mp hI
    exact (Finset.mem_filter.mp (hsub hi)).2
  rw [lowerGain_tentUpper_diagonal]
  exact third_tent_le_boxUpper lo hi x I hmask hx

/-- The fourth cube is exactly the same linear form in both the ordinary
history and the sourceBank restoration slab. -/
theorem f075_four_cube_form_eq (t : Fin 4 → ℝ) :
    primeTupleOwnCubeForm (k := 3) t = t 0 + t 1 + t 2 + 3 * t 3 := by
  simp [primeTupleOwnCubeForm, Fin.sum_univ_four, Fin.last] <;> ring

/-- In every original restoration slab the ideal third cap is no larger
than its certified enclosing m800 envelope. This binds the ideal policy,
not merely a finite rounded third cap, to the frozen restoration box. -/
theorem f075_sourceBank_ideal_third_le_envelope
    (S : CompactStart) (box : RestoreBox) (t : Fin 4 → ℝ)
    (ht : t ∈ m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) :
    lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t) ≤
      m800U3 box := by
  let x := lowerGainPoint S (historicalPrefixProject (by decide : 3 ≤ 4) t)
  have hc := ((mem_m800Region box (qA0 box : ℝ) (qA1 box : ℝ) t).mp ht).1
  change thirdBoxUpper x x ≤ thirdBoxUpper (m800Lo5 box) (m800Hi5 box)
  apply f075_ideal_third_envelope_le_box
  intro i hi
  fin_cases i
  · exact ⟨(hc 0).1.le, (hc 0).2.le⟩
  · exact ⟨(hc 1).1.le, (hc 1).2.le⟩
  · exact ⟨(hc 2).1.le, (hc 2).2.le⟩
  · norm_num at hi
  · norm_num at hi

/-- The actual clipped restoration slab is strictly above the ideal
ordinary third cap; the frozen positive margin is retained. -/
theorem f075_sourceBank_ideal_four_rejected
    (S : CompactStart) (box : RestoreBox) (hb : box ∈ sourceBank)
    (t : Fin 4 → ℝ)
    (ht : t ∈ m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) :
    lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t) +
      (13977600 : ℝ)⁻¹ < t 0 + t 1 + t 2 + 3 * t 3 := by
  have hcap := f075_sourceBank_ideal_third_le_envelope S box t ht
  obtain ⟨_, _, _, _, _, _, _, ha0, _⟩ := sourceBank_row box hb
  have hslab := ((mem_m800Region box (qA0 box : ℝ) (qA1 box : ℝ) t).mp ht).2.1
  rw [f075_four_cube_form_eq] at hslab
  linarith only [hcap, ha0, hslab]

/-- The original ideal fourth kernel vanishes on every actual restoration
slab. The ordinary fourth guard is tested before any fourth cap change. -/
theorem f075_sourceBank_ordinary_four_kernel_zero
    (S : CompactStart) (box : RestoreBox) (hb : box ∈ sourceBank)
    (t : Fin 4 → ℝ)
    (ht : t ∈ m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) :
    lowerGainIdealFourKernel S t = 0 := by
  have hr := f075_sourceBank_ideal_four_rejected S box hb t ht
  have hp : (0 : ℝ) < (13977600 : ℝ)⁻¹ := by norm_num
  have hnot : ¬ (StrictAnti t ∧ t 0 + 3 * t 1 < (249 / 448 : ℝ) ∧
      t 0 + t 1 + t 2 + 3 * t 3 <
        lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t)) := by
    intro h
    linarith only [hr, hp, h.2.2]
  unfold lowerGainIdealFourKernel
  rw [if_neg hnot, zero_mul]

/-- An ordinary rank-five history inherits exactly the same fourth
prefix. A restoration of that prefix therefore contributes no ordinary
rank-five gain, even if the fifth coordinate itself would pass a test. -/
theorem f075_sourceBank_ordinary_five_kernel_zero
    (S : CompactStart) (box : RestoreBox) (hb : box ∈ sourceBank)
    (t : Fin 5 → ℝ)
    (ht : historicalPrefixProject (by decide : 4 ≤ 5) t ∈
      m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) :
    lowerGainIdealFiveKernel S t = 0 := by
  let t4 := historicalPrefixProject (by decide : 4 ≤ 5) t
  have hr := f075_sourceBank_ideal_four_rejected S box hb t4 ht
  change lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t4) +
      (13977600 : ℝ)⁻¹ < t 0 + t 1 + t 2 + 3 * t 3 at hr
  have hp : (0 : ℝ) < (13977600 : ℝ)⁻¹ := by norm_num
  have hnot : ¬ (StrictAnti t ∧ t 0 + 3 * t 1 < (249 / 448 : ℝ) ∧
      t 0 + t 1 + t 2 + 3 * t 3 <
        lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t4)) := by
    intro h
    linarith only [hr, hp, h.2.2]
  change (if StrictAnti t ∧ t 0 + 3 * t 1 < (249 / 448 : ℝ) ∧
      t 0 + t 1 + t 2 + 3 * t 3 <
        lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t4)
    then _ else 0) * _ = 0
  rw [if_neg hnot, zero_mul]

/-- Set-level disjointness of nonzero ordinary fourth gains and the
original restoration region, with no almost-everywhere qualification. -/
theorem f075_sourceBank_four_gain_disjoint
    (S : CompactStart) (box : RestoreBox) (hb : box ∈ sourceBank) :
    Disjoint {t : Fin 4 → ℝ | lowerGainIdealFourKernel S t ≠ 0}
      (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) := by
  apply Set.disjoint_left.mpr
  intro t hgain ht
  exact hgain (f075_sourceBank_ordinary_four_kernel_zero S box hb t ht)

/-- Set-level disjointness in dimension five uses the inverse image of
the four-dimensional restoration region under the actual prefix map. -/
theorem f075_sourceBank_five_gain_disjoint
    (S : CompactStart) (box : RestoreBox) (hb : box ∈ sourceBank) :
    Disjoint {t : Fin 5 → ℝ | lowerGainIdealFiveKernel S t ≠ 0}
      ((historicalPrefixProject (by decide : 4 ≤ 5)) ⁻¹'
        m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) := by
  apply Set.disjoint_left.mpr
  intro t hgain ht
  exact hgain (f075_sourceBank_ordinary_five_kernel_zero S box hb t ht)


/-- The finite cell's actual incoming third cap lies below the ideal
third cap on its own projected cell. This needs neither a strict
second-history margin nor convergence in the mesh. -/
theorem f075_actual_four_parent_le_ideal
    (S : CompactStart) (m : ℕ) (e : ℚ) (he : 0 < e)
    (rho : ℝ) (hrho : 0 ≤ rho)
    (j : Fin 4 → Fin (m+1)) (t : Fin 4 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) m j)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) m < (e : ℝ)/10) :
    lowerGainFourOld S m e rho j ≤
      lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t) := by
  change lowerGainThreeNew S m e rho
      (historicalPrefixProject (by decide : 3 ≤ 4) j) ≤ _
  exact lowerGainThreeNew_le_ideal S m e he rho hrho
    (historicalPrefixProject (by decide : 3 ≤ 4) j)
    (historicalPrefixProject (by decide : 3 ≤ 4) t)
    (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3 ≤ 4) ht)
    hmesh

/-- The ordinary finite fourth cell is disjoint from the actual
restoration slab, before taking any limit. The finite policy and ideal
policy are not identified; only the proved comparison is used. -/
theorem f075_sourceBank_finite_four_disjoint
    (S : CompactStart) (m : ℕ) (e : ℚ) (he : 0 < e)
    (rho : ℝ) (hrho : 0 ≤ rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (j : Fin 4 → Fin (m+1))
    (box : RestoreBox) (hb : box ∈ sourceBank) :
    Disjoint
      (logPrimeMeshCell (S.epsilon : ℝ) (startCutoff S.start : ℝ) m j ∩
        primeAffineGateRegion lowerGainFourForms
          (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j)))
      (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) := by
  apply Set.disjoint_left.mpr
  intro t hcell hr
  have hc := f075_actual_four_parent_le_ideal S m e he rho hrho j t hcell.1 hmesh
  have hg := (mem_lowerGainFourRegion (baselineCap rho)
    (lowerGainFourOld S m e rho j) t).mp hcell.2
  have hbnd := f075_sourceBank_ideal_four_rejected S box hb t hr
  have hp : (0 : ℝ) < (13977600 : ℝ)⁻¹ := by norm_num
  linarith only [hc, hg.2.2, hbnd, hp]

/-- Every actual finite fifth cell carries the same projected incoming
third cap. The fourth restoration slab excludes that entire descendant
cell whenever its fourth prefix is in the slab. -/
theorem f075_sourceBank_finite_five_disjoint
    (S : CompactStart) (m : ℕ) (e : ℚ) (he : 0 < e)
    (rho : ℝ) (hrho : 0 ≤ rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (j : Fin 5 → Fin (m+1))
    (box : RestoreBox) (hb : box ∈ sourceBank) :
    Disjoint (lowerGainFiveRegion S m e rho j)
      ((historicalPrefixProject (by decide : 4 ≤ 5)) ⁻¹'
        m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) := by
  apply Set.disjoint_left.mpr
  intro t hcell hr
  let j4 := historicalPrefixProject (by decide : 4 ≤ 5) j
  let t4 := historicalPrefixProject (by decide : 4 ≤ 5) t
  have ht4 : t4 ∈ logPrimeMeshCell (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) m j4 :=
    mem_logPrimeMeshCell_historicalPrefixProject (by decide : 4 ≤ 5) hcell.1
  have hc := f075_actual_four_parent_le_ideal S m e he rho hrho j4 t4 ht4 hmesh
  change lowerGainFiveThird S m e rho j ≤
    lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t4) at hc
  have hg := (mem_lowerGainFiveRegion (baselineCap rho)
    (lowerGainFiveThird S m e rho j) t).mp hcell.2
  have hbnd := f075_sourceBank_ideal_four_rejected S box hb t4 hr
  change lowerGainIdealThird S (historicalPrefixProject (by decide : 3 ≤ 4) t4) +
    (13977600 : ℝ)⁻¹ < t 0 + t 1 + t 2 + 3*t 3 at hbnd
  have hp : (0 : ℝ) < (13977600 : ℝ)⁻¹ := by norm_num
  linarith only [hc, hg.2.2, hbnd, hp]


/-- A single certificate for a chosen original coarse table: all ordinary
fourth and fifth finite cells, and both ideal kernels, are separated from
every selected restoration slab. The same S,m,e,rho appears throughout.
This can be consumed after choosing the common history witness, without
introducing a second existential choice of caps or policies. -/
/-- The literal separation certificate on a selected fixed history. -/
def F075RestoreSeparation (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : Prop :=
    ∀ box ∈ sourceBank,
      (Disjoint {t : Fin 4 → ℝ | lowerGainIdealFourKernel S t ≠ 0}
        (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))) ∧
      (Disjoint {t : Fin 5 → ℝ | lowerGainIdealFiveKernel S t ≠ 0}
        ((historicalPrefixProject (by decide : 4 ≤ 5)) ⁻¹'
          m800Region box (qA0 box : ℝ) (qA1 box : ℝ))) ∧
      (∀ j : Fin 4 → Fin (m+1),
        Disjoint
          (logPrimeMeshCell (S.epsilon : ℝ) (startCutoff S.start : ℝ) m j ∩
            primeAffineGateRegion lowerGainFourForms
              (lowerGainFourBounds (baselineCap rho) (lowerGainFourOld S m e rho j)))
          (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))) ∧
      (∀ j : Fin 5 → Fin (m+1),
        Disjoint (lowerGainFiveRegion S m e rho j)
          ((historicalPrefixProject (by decide : 4 ≤ 5)) ⁻¹'
            m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))

/-- Produce the certificate without a second choice of policy or cap. -/
theorem f075_raw_rev2_restore_separation
    (S : CompactStart) (m : ℕ) (e : ℚ) (he : 0 < e)
    (rho : ℝ) (hrho : 0 ≤ rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) m < (e : ℝ)/10) :
    F075RestoreSeparation S m e rho := by
  unfold F075RestoreSeparation
  intro box hb
  exact ⟨f075_sourceBank_four_gain_disjoint S box hb,
    f075_sourceBank_five_gain_disjoint S box hb,
    fun j => f075_sourceBank_finite_four_disjoint S m e he rho hrho hmesh j box hb,
    fun j => f075_sourceBank_finite_five_disjoint S m e he rho hrho hmesh j box hb⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_sourceBank_ideal_four_rejected
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_sourceBank_four_gain_disjoint
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_sourceBank_five_gain_disjoint

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_sourceBank_finite_four_disjoint
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_sourceBank_finite_five_disjoint

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_raw_rev2_restore_separation
