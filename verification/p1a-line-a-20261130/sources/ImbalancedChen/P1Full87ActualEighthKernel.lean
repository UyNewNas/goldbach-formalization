import ImbalancedChen.P1Full87ActualParentMesh
import ImbalancedChen.P4AOriginalFull87EighthKernelTransport

/-! Connect the original eighth residual kernel to the actual byte-bound
sixth policy. The shared positive trim / historical mesh removes the
caller-supplied residual and comparison bounds. The real integral budget
is separate from the arithmetic signed-mean and physical density budget. -/
namespace ImbalancedChen.P1Full87ActualEighthKernel
noncomputable section
open scoped Classical BigOperators
open Set VariableEnvelope
open P4AOriginalFull87SourceDictionary (Point Cell Source comparison newCap)
open P4AOriginalFull87HistoryCore (width width_pos oldHistory core)
open P4AOriginalFull87StrictActionTrim (trim trim_subset_source trim_subset_core)
open P4AOriginalFull87EighthKernelControl
open P4AOriginalFull87EighthKernelTransport
open P4AOriginalFull87FiniteEighthCap (finiteCap finiteCap_licensed finiteCap_upper)
open P1HistoricalFifthFiniteFallbackLaterPreservation
open P1HistoricalFifthFiniteFallbackArchivePreservation
  (firstCoord firstCoord_eq firstCoord_ancestor fifth_below_eq_old)
open P1HistoricalFifthChangedParentFallbackReduction (original_seed_le_old_five)
open P1HistoricalFifthFiniteFallbackPolicy (point)
open P1HistoricalFifthFiniteFallbackLateLedger (fifthExponent)
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1OriginalVariableFourthContinuation (finiteMax_seed_le)

/-- The true saved/eleven/later chronology retains its inherited seed.
No assumption about the numerical archive gains is needed for this. -/
theorem actual_seed_le_sixth (d : OriginalData) (m : ℕ) (N : ℝ)
    (f : Bool) (pre : List ℕ) (hl : pre.length = 8)
    (c : Cell) (hs : Source c (primeHistoryLogCoordinates N 8 pre)) :
    originalSeed d N (rosserAncestor 4 pre) ≤
      complete6 actualSaved d m N f (rosserAncestor 6 pre) := by
  let a := rosserAncestor 6 pre
  let b := rosserAncestor 5 pre
  have hb : b.length = 5 := by simp [b,hl]
  have h0 := firstCoord_eq N 8 (by decide) pre hl.ge
  rw [show point N 8 pre = primeHistoryLogCoordinates N 8 pre by
    simp only [point,rosserAncestor_self_of_length 8 pre hl]] at h0
  have hx : firstCoord N b ≤ mu := by
    rw [show firstCoord N b = firstCoord N pre from firstCoord_ancestor N 5 (by decide) pre,← h0]
    exact (P4AOriginalFull87SourceDictionary.source_basic hs).1.le
  have hp : originalSeed d N (rosserAncestor 4 pre) ≤ parent5 d m N f a := by
    change _ ≤ fifthExponent d m N f (rosserAncestor 5 (rosserAncestor 6 pre))
    rw [rosserAncestor_nested 5 6 (by decide)]
    change _ ≤ fifthExponent d m N f b
    rw [fifth_below_eq_old d m N f b hb hx]
    have h := original_seed_le_old_five d N b
    simpa only [b,rosserAncestor_nested 4 5 (by decide)] using h
  have hsav : parent5 d m N f a ≤ savedCap actualSaved d m N f a := by
    exact finiteMax_seed_le _ _ _ _
  have hbase : savedCap actualSaved d m N f a ≤ afterLater actualSaved d m N f a 0 := by
    exact finiteMax_seed_le _ _ _ _
  have hmono : ∀ k, afterLater actualSaved d m N f a 0 ≤ afterLater actualSaved d m N f a k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact ih.trans (show _ ≤ applyLater k N _ a from finiteMax_seed_le _ _ _ _)
  exact hp.trans (hsav.trans (hbase.trans (hmono 8)))

/-- On a retained original source, the actual parent residual has the
literal last-prime lower floor. The new endpoint has the strict upper
terminal wall. The original analytic saving kernel is conservatively
bounded by the residual at the actual parent and the finite endpoint. -/
theorem actual_kernel_transport (r n : ℕ) (hn : 4 * width n < width r)
    (d : OriginalData) (m : ℕ) (N : ℝ) (f : Bool)
    (pre : List ℕ) (hl : pre.length = 8) (c : Cell)
    (ht : primeHistoryLogCoordinates N 8 pre ∈ trim c (width r))
    (hP : complete6 actualSaved d m N f (rosserAncestor 6 pre) ≤
      comparison c (primeHistoryLogCoordinates N 8 pre))
    (hh : ∀ j : Fin 4, oldHistory (primeHistoryLogCoordinates N 8 pre) j <
      originalSeed d N (rosserAncestor 4 pre)) :
    let t := primeHistoryLogCoordinates N 8 pre
    let P := complete6 actualSaved d m N f (rosserAncestor 6 pre)
    let L := (finiteCap n c t : ℝ)
    cutoff < t 7 ∧ t 7 < P - total t ∧ P ≤ comparison c t ∧
      comparison c t < L ∧ L - total t < 3 * t 7 ∧
      kernel c t ≤ residual (total t) (product t) P L + roundingConstant * width n := by
  dsimp only
  let t := primeHistoryLogCoordinates N 8 pre
  let P := complete6 actualSaved d m N f (rosserAncestor 6 pre)
  let L := (finiteCap n c t : ℝ)
  have hs := trim_subset_source c (width_pos r) ht
  have hseed := actual_seed_le_sixth d m N f pre hl c hs
  have hlast := (hh 3).trans_le hseed
  have hord := (P4AOriginalFull87SourceDictionary.source_basic hs).2.2.2 6
  have hres : t 7 < P - total t := by
    change oldHistory t (3 : Fin 4) < P at hlast
    change t 7 < t 6 at hord
    dsimp [oldHistory,P4AOriginalRemainingEighthSources.history] at hlast
    have he : total t = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := by
      norm_num [total,Fin.sum_univ_succ,Fin.succ,Fin.ofNat]
      <;> (try simp only [show (⟨2, by decide⟩ : Fin 8) = 2 by rfl,
        show (⟨3, by decide⟩ : Fin 8) = 3 by rfl,
        show (⟨4, by decide⟩ : Fin 8) = 4 by rfl,
        show (⟨5, by decide⟩ : Fin 8) = 5 by rfl,
        show (⟨6, by decide⟩ : Fin 8) = 6 by rfl,
        show (⟨7, by decide⟩ : Fin 8) = 7 by rfl]) <;> ring
    rw [he]
    linarith only [hlast,hord]
  have hlic := finiteCap_licensed n (width_pos r) hn ht
  have hRL : comparison c t < L := by
    have hd := width_pos r
    have hg := hlic.2.1
    change comparison c t + width r/2 < L at hg
    linarith only [hg,hd]
  have hterminal := (finiteCap_upper n hs).2
  have herr := rounded_kernel_loss r n hn ht
  have hmono := residual_parent_mono (total t) (product t) P (comparison c t) L
    (cutoff_pos.trans ((source_coordinate_lower hs 7).trans hres))
    (source_product_lower hs).2 hP hRL
  refine ⟨source_coordinate_lower hs 7,hres,hP,hRL,?_,?_⟩
  · change L < total t + 3*t 7 at hterminal
    linarith
  · change roundedKernel n c t ≤ _ at hmono
    linarith [herr.2.2]

/-- Joint analytic schedule: the same trim r controls the original
integral error and the actual parent-history realization. Every mesh is
chosen before N and the integer prefix. -/
theorem exists_actual_kernel_schedule (eps : ℝ) (heps : 0 < eps) :
    ∃ r : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0,
      4 * width n < width r ∧ 0 ≤ totalKernelLoss r n ∧ totalKernelLoss r n < eps ∧
      ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
      ∀ chi : ℝ, 0 < chi → chi ≤ (e:ℝ)/10 →
      ∃ m0 : ℕ, ∀ d : OriginalData, d.e = e → d.chi = chi →
      m0 ≤ d.m → d.omega ≤ 1/100 →
      ∀ (m : ℕ) (N : ℝ), 1 < N → ∀ (pre : List ℕ), pre.length = 8 →
      (∀ p ∈ pre, 0 < p) → ∀ c : Cell,
      primeHistoryLogCoordinates N 8 pre ∈ trim c (width r) →
      ∀ f : Bool,
      let t := primeHistoryLogCoordinates N 8 pre
      let P := complete6 actualSaved d m N f (rosserAncestor 6 pre)
      let L := (finiteCap n c t : ℝ)
      cutoff < t 7 ∧ t 7 < P - total t ∧ P ≤ comparison c t ∧
        comparison c t < L ∧ L - total t < 3 * t 7 ∧
        kernel c t ≤ residual (total t) (product t) P L + roundingConstant * width n := by
  obtain ⟨r,hr⟩ := exists_common_eighth_kernel_transport eps heps
  obtain ⟨n0,hn0⟩ := hr r le_rfl
  refine ⟨r,n0,?_⟩
  intro n hn
  obtain ⟨hcap,hlo,hhi⟩ := hn0 n hn
  refine ⟨hcap,hlo,hhi,?_⟩
  obtain ⟨e0,he0,H⟩ := P1Full87ActualParentMesh.exists_actual_parent_mesh (width r) (width_pos r)
  refine ⟨e0,he0,?_⟩
  intro e he he' chi hchi hchie
  obtain ⟨m0,hm0⟩ := H e he he' chi hchi hchie
  refine ⟨m0,?_⟩
  intro d hde hdc hdm hom m N hN pre hl hp c ht f
  have hs := trim_subset_source c (width_pos r) ht
  obtain ⟨hP,hh⟩ := hm0 d hde hdc hdm hom m N hN pre hl hp c hs
    (trim_subset_core c (width r) ht)
  exact actual_kernel_transport r n hcap d m N f pre hl c ht (hP f) hh

end
end ImbalancedChen.P1Full87ActualEighthKernel

