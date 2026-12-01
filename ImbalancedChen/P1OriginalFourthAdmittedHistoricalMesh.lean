import ImbalancedChen.P1OriginalFourthManifestDirectPrefix
import ImbalancedChen.P4AOriginalFull87GammaApproximation
import ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover

/-!
An admitted original fourth record has one integral lattice unit of slack
above its actual inherited third cube. The same historical Gamma lookup
therefore covers the positive trims of admitted rows on a common pre-N
refinement. All archive occurrence data come from the original bank.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set Filter VariableEnvelope HistoricalThirdCoarse
open scoped Classical Topology
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow toCommonRow_producer)
open P1OriginalFourthIntegerGapSemantics
open P1OriginalFourthIntegerCubeGateSemantics
open P1OriginalFourthIntegerGeometryAdmission
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)

def cubeMargin : ℝ := 1 / 6553600

theorem archived_cube_margin (r : ProducerRow) (hr : originalAdmission4 r)
    (t : Point) (ht : t ∈ r.box) : oldCube.eval t + cubeMargin ≤ oldCap t := by
  obtain ⟨raw, _, hr, hcheck⟩ := hr
  subst r
  let c := toCommonRow raw
  have hc : integerGeometryRows c := (integerGeometryAccept_iff c).mp hcheck
  obtain ⟨j, hj⟩ := (integerOldCubeSlack_pos_iff c).mp hc.2.2.1
  have hs (s : Bool) : (1 : ℤ) ≤ ((programOldPiece j s).sub sourceCube).lower c.lo c.hi := by
    cases s
    · have h := hj.trans_le (min_le_left _ _)
      omega
    · have h := hj.trans_le (min_le_right _ _)
      omega
  have hlow : raw.toProducerRow.lower = endpoint c.lo := rfl
  have hhigh : raw.toProducerRow.upper = endpoint c.hi := rfl
  have hl (s : Bool) : cubeMargin ≤
      (((oldPiece (pythonToCommon j) s).sub oldCube).lower raw.toProducerRow.lower
        raw.toProducerRow.upper : ℝ) := by
    have h := lower_scaled ((programOldPiece j s).sub sourceCube) c.lo c.hi
    simp only [toAffine_sub, programOldPiece, sourceOld_toAffine, sourceCube_toAffine] at h
    rw [hlow, hhigh, h]
    simp only [cubeMargin, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs s) (by norm_num)
  have hsup :
      min (((oldPiece (pythonToCommon j) false).sub oldCube).lower raw.toProducerRow.lower
          raw.toProducerRow.upper : ℝ)
        (((oldPiece (pythonToCommon j) true).sub oldCube).lower raw.toProducerRow.lower
          raw.toProducerRow.upper : ℝ) ≤ oldCubeLower raw.toProducerRow.lower raw.toProducerRow.upper :=
    Finset.le_sup' (fun k => min (((oldPiece k false).sub oldCube).lower raw.toProducerRow.lower
        raw.toProducerRow.upper : ℝ)
      (((oldPiece k true).sub oldCube).lower raw.toProducerRow.lower raw.toProducerRow.upper : ℝ))
      (Finset.mem_univ (pythonToCommon j))
  have h := ((le_min (hl false) (hl true)).trans hsup).trans
    (oldCubeLower_le raw.toProducerRow.lower raw.toProducerRow.upper t ht.1 ht.2)
  linarith

def prefix3 (t : Point) : Fin 3 → ℝ := fun i => t i.castSucc

def trimmedBox (r : ProducerRow) (δ : ℝ) : Set Point :=
  {t | ∀ i, (r.lower i : ℝ) + δ ≤ t i ∧ t i ≤ (r.upper i : ℝ) - δ}

theorem trimmedBox_subset (r : ProducerRow) {δ : ℝ} (hδ : 0 ≤ δ) :
    trimmedBox r δ ⊆ r.box := by
  intro t ht
  exact ⟨fun i => by linarith [(ht i).1], fun i => by linarith [(ht i).2]⟩

theorem trimmed_adjacent (r : ProducerRow) (hg : r.Geometry) (δ : ℝ)
    (t : Point) (ht : t ∈ trimmedBox r δ) (i : Fin 3) :
    t i.succ + 2 * δ ≤ t i.castSucc := by
  have h := hg.2.2.2.1 i
  have hR : (r.upper i.succ : ℝ) ≤ (r.lower i.castSucc : ℝ) := by
    have hh : (r.hi i.succ : ℝ) ≤ (r.lo i.castSucc : ℝ) := by exact_mod_cast h
    simpa only [ProducerRow.upper, ProducerRow.lower, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat] using div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 204800)
  linarith [(ht i.succ).2, (ht i.castSucc).1]

private theorem actual_box_width (m : ℕ) (j : HistoricalThirdCoarse.Cell m) :
    ((box m j).width : ℝ) = logPrimeMeshStep 0 (19 / 96) m := by
  have hs (i : Fin 3) :
      qLogPrimeMeshHi 0 (19 / 96) m j i - qLogPrimeMeshLo 0 (19 / 96) m j i =
        (19 / 96 : ℚ) / (m + 1 : ℚ) := by
    simp only [qLogPrimeMeshHi, qLogPrimeMeshLo, qLogPrimeMeshPoint]
    push_cast
    ring
  have hp : (0 : ℚ) ≤ (19 / 96 : ℚ) / (m + 1 : ℚ) := by positivity
  simp only [RationalBox.width, box, hs, max_self, max_eq_right hp]
  simp [logPrimeMeshStep]

private theorem actual_box_lower_nonneg (m : ℕ) (j : HistoricalThirdCoarse.Cell m) :
    0 ≤ (box m j).lz := by
  dsimp [box, qLogPrimeMeshLo, qLogPrimeMeshPoint]
  positivity

def commonE0 (δ : ℝ) : ℝ :=
  min δ (min cubeMargin (min (3 / 256) (1 / 3200))) / 100

theorem commonE0_pos {δ : ℝ} (hδ : 0 < δ) : 0 < commonE0 δ := by
  unfold commonE0 cubeMargin
  exact div_pos (lt_min hδ (by norm_num)) (by norm_num)

theorem commonE0_bounds {δ e : ℝ} (he : e < commonE0 δ) :
    100 * e < δ ∧ 100 * e < cubeMargin ∧
      100 * e < 3 / 256 ∧ 100 * e < 1 / 3200 := by
  unfold commonE0 at he
  have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mp he
  obtain ⟨hδ, h⟩ := lt_min_iff.mp h
  obtain ⟨hM, h⟩ := lt_min_iff.mp h
  obtain ⟨hG, hT⟩ := lt_min_iff.mp h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The genuine gated third lookup on all admitted original physical trims,
including its residual legality on the original fourth coordinate. -/
theorem exists_common_admitted_actual_mesh (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r : ProducerRow, originalAdmission4 r →
      ∀ t : Point, t ∈ trimmedBox r δ →
      ∃ j ∈ cells e chi m,
        prefix3 t ∈ logPrimeMeshCell 0 (19 / 96) m j ∧
        3 * t 0 < exponent e chi m (prefix3 t) ∧
        oldCube.eval t < exponent e chi m (prefix3 t) ∧
        oldCap t - ((9 / 2 : ℝ) * chi + 2 * e) ≤ exponent e chi m (prefix3 t) ∧
        exponent e chi m (prefix3 t) ≤ oldCap t ∧
        1 < (exponent e chi m (prefix3 t) - total t) / t 3 := by
  obtain ⟨hed, heM, heg, het⟩ := commonE0_bounds he0
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_logPrimeMeshStep 0 (19 / 96)).eventually (gt_mem_nhds hchi))
  refine ⟨m₀, ?_⟩
  intro m hm r hr t ht
  have htbox := trimmedBox_subset r hδ.le ht
  have hgeo := originalAdmission4_geometry r hr
  have ho := r.ordered hgeo t htbox
  have htop : t 0 ≤ (39 / 200 : ℝ) := by
    have hR : (r.upper 0 : ℝ) ≤ (39 / 200 : ℝ) := by
      have hcast : (r.upper 0 : ℝ) ≤ ((39 / 200 : ℚ) : ℝ) :=
        Rat.cast_le.mpr hgeo.2.2.2.2.2.1
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast
    exact (htbox.2 0).trans hR
  have hbox : prefix3 t ∈ logPrimeBox (fun _ => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)) := by
    apply mem_logPrimeBox.mpr
    intro k
    fin_cases k
    · change 0 ≤ t 0 ∧ t 0 < (19 / 96 : ℝ)
      exact ⟨ho.1.1.trans (ho.1.2.1.trans ho.1.2.2.1), htop.trans_lt (by norm_num)⟩
    · change 0 ≤ t 1 ∧ t 1 < (19 / 96 : ℝ)
      exact ⟨ho.1.1.trans ho.1.2.1, ho.1.2.2.1.trans_lt (htop.trans_lt (by norm_num))⟩
    · change 0 ≤ t 2 ∧ t 2 < (19 / 96 : ℝ)
      exact ⟨ho.1.1, ho.1.2.1.trans_lt (ho.1.2.2.1.trans_lt (htop.trans_lt (by norm_num)))⟩
  obtain ⟨j, hjt⟩ := exists_logPrimeMeshCell 0 (19 / 96) m hbox
  have hb := inBox_of_cell hjt
  change (box m j).InBox (t 0) (t 1) (t 2) at hb
  have hw : ((box m j).width : ℝ) ≤ chi := by
    rw [actual_box_width]
    exact (hm₀ m hm).le
  obtain ⟨hx, hy, hz⟩ := P4AOriginalFull87GammaApproximation.side_widths hw
  have hfull : ((box m j).ux : ℝ) ≤ mu - 4 * e := by
    change ((box m j).ux : ℝ) ≤ (25 / 128 : ℝ) - 4 * e
    linarith [hb.1]
  have hj : j ∈ cells e chi m := by
    apply (mem_cells e chi m j).mpr
    refine ⟨RationalBox.wellFormed_of_inBox hb, actual_box_lower_nonneg m j, ?_, ?_, ?_, hw⟩
    · have hgap := trimmed_adjacent r hgeo δ t ht 1
      change t 2 + 2 * δ ≤ t 1 at hgap
      have hh : ((box m j).uz : ℝ) ≤ (box m j).ly := by
        linarith [hb.2.2.2.1, hb.2.2.2.2.1]
      exact_mod_cast hh
    · have hgap := trimmed_adjacent r hgeo δ t ht 0
      change t 1 + 2 * δ ≤ t 0 at hgap
      have hh : ((box m j).uy : ℝ) ≤ (box m j).lx := by
        linarith [hb.2.1, hb.2.2.1]
      exact_mod_cast hh
    · have hmu : mu ≤ extendedFirstStop := by norm_num [mu, extendedFirstStop]
      linarith
  have hgamma := P4AOriginalFull87GammaApproximation.actual_gamma_sandwich
    he.le ho.1 hb hw hfull (by linarith : e + 7 * chi ≤ 3 / 256)
  have hcube := archived_cube_margin r hr t htbox
  have hfirst := first_cube_margin e chi (box m j) he (by linarith)
    (by linarith) hw hb ((mem_cells e chi m j).mp hj).2.2.2.2.1
  refine ⟨j, hj, hjt, ?_⟩
  rw [exponent_on_cell e chi m _ j hj hjt]
  change oldCube.eval t + cubeMargin ≤ six (t 0) (t 1) (t 2) at hcube
  have hc : oldCube.eval t < levelExponent e (box m j) := by linarith [hgamma.1]
  refine ⟨hfirst, hc, hgamma.1, hgamma.2, ?_⟩
  apply (one_lt_div ho.2.1).mpr
  rw [oldCube_eval] at hc
  rw [total, Fin.sum_univ_four]
  linarith [ho.2.2]

/-- The actual first 1500 original occurrences get one cofinal common mesh. -/
theorem exists_first1500_actual_refined_mesh (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ refinedMesh q ∧ ∀ raw ∈ originalFourthWireRows.take 1500, ∀ t : Point,
      t ∈ trimmedBox raw.toProducerRow δ →
      ∃ j ∈ cells e chi (refinedMesh q),
        prefix3 t ∈ logPrimeMeshCell 0 (19 / 96) (refinedMesh q) j ∧
        3 * t 0 < exponent e chi (refinedMesh q) (prefix3 t) ∧
        oldCube.eval t < exponent e chi (refinedMesh q) (prefix3 t) ∧
        oldCap t - ((9 / 2 : ℝ) * chi + 2 * e) ≤ exponent e chi (refinedMesh q) (prefix3 t) ∧
        exponent e chi (refinedMesh q) (prefix3 t) ≤ oldCap t ∧
        1 < (exponent e chi (refinedMesh q) (prefix3 t) - total t) / t 3 := by
  obtain ⟨m₀, hm₀⟩ := exists_common_admitted_actual_mesh δ hδ e he he0 chi hchi hchie
  refine ⟨max qMin (max (mMin + 1) (m₀ + 1)), le_max_left _ _, ?_⟩
  intro q hq
  have hm : mMin ≤ refinedMesh q := by unfold refinedMesh; omega
  have h₀ : m₀ ≤ refinedMesh q := by unfold refinedMesh; omega
  refine ⟨hm, fun raw hr t ht => ?_⟩
  exact hm₀ _ h₀ _ (P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hr) t ht

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
