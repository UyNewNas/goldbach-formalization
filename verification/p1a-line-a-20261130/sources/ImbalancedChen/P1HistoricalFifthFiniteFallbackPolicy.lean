import ImbalancedChen.P1HistoricalFifthFiniteFallbackBank
import ImbalancedChen.P1HistoricalFifthChangedParentFallbackReduction

/-! The original finite fallback bank is now read on the literal original
ancestor, and its cap is inserted into the SAME old fourth/fifth row banks.
No ideal-cap coefficient is identified with the finite-cap coefficient.
-/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackPolicy
noncomputable section
open scoped Classical BigOperators
open P4AFallbackCanonicalBanks
open P4AOriginalFiniteFallbackBank (read read_some_iff)
open P5OriginalAboveMuThirdLowerPhysicalCoefficient (secondGuard thirdGuard secondMask thirdMask SecondRegion ThirdRegion)
open P5OriginalCommonRefinedConstructor (OriginalData old3 fallbackSeed originalSeed)
open P1HistoricalFifthChangedParentFallbackReduction
open VariableEnvelope

abbrev point (N : ℝ) (k : ℕ) (pre : List ℕ) :=
  primeHistoryLogCoordinates N k (rosserAncestor k pre)

def secondRead (m : ℕ) (N : ℝ) (pre : List ℕ) : Option ℚ :=
  read m (bank m).second (point N 2 pre)

def thirdRead (m : ℕ) (N : ℝ) (pre : List ℕ) : Option ℚ :=
  read m (bank m).third (point N 3 pre)

/-- Read the original second or third finite table only after its
original splice rank. A missing owner retains the old level. -/
def finiteRead (m : ℕ) (N : ℝ) (pre : List ℕ) : Option ℚ :=
  if pre.length ≤ 2 then none
  else if pre.length ≤ 3 then secondRead m N pre
  else if thirdGuard N pre then thirdRead m N pre
  else secondRead m N pre

/-- The actual accepted second row supplies its complete and selected
squares on its entire closed cell, with the original rational buffer. -/
theorem secondRead_license {m : ℕ} {N : ℝ} {pre : List ℕ} {c : ℚ}
    (h : secondRead m N pre = some c) :
    let t := point N 2 pre
    secondGuard N pre ∧
    (1/2 : ℝ) < c ∧ (c:ℝ) < 299/500 ∧
    (∀ i, prefixSquareExpr t i < (c:ℝ)) ∧
    (∀ i ∉ secondMask, selectedSquareExpr secondMask t i < (c:ℝ)) ∧
    (c:ℝ) + (buffer m:ℝ) ≤ v (t 1) := by
  obtain ⟨j,hj,hrow⟩ := read_some_iff.mp h
  obtain ⟨hg,rfl⟩ := (second_some_iff m j c).mp hrow
  let t := point N 2 pre
  have hbox : t ∈ closedBox m j := meshCell_subset_closedBox m j hj
  obtain ⟨hreg,_,_,hcap,hhalf,hfull,hsel,_⟩ := good2_sound m j hg t hbox
  have hlo : (lo m j 1 : ℝ) ≤ t 1 := hbox.1 1
  have hhi : t 1 ≤ (hi m j 1 : ℝ) := hbox.2 1
  have hgap : (level2 m j:ℝ) + (buffer m:ℝ) ≤ v (t 1) := by
    unfold level2 P4AOriginalBufferedFallbackCaps.table2
    push_cast
    rw [sub_add_cancel]
    exact qVLo_le_v hlo hhi
  exact ⟨hreg,hhalf,hcap,hfull,hsel,hgap⟩

/-- The corresponding actual third row, with its original {2,3} mask. -/
theorem thirdRead_license {m : ℕ} {N : ℝ} {pre : List ℕ} {c : ℚ}
    (h : thirdRead m N pre = some c) :
    let t := point N 3 pre
    thirdGuard N pre ∧
    (1/2 : ℝ) < c ∧ (c:ℝ) < 299/500 ∧
    (∀ i, prefixSquareExpr t i < (c:ℝ)) ∧
    (∀ i ∉ thirdMask, selectedSquareExpr thirdMask t i < (c:ℝ)) ∧
    (c:ℝ) + (buffer m:ℝ) ≤ v (t 1 + t 2) := by
  obtain ⟨j,hj,hrow⟩ := read_some_iff.mp h
  obtain ⟨hg,rfl⟩ := (third_some_iff m j c).mp hrow
  let t := point N 3 pre
  have hbox : t ∈ closedBox m j := meshCell_subset_closedBox m j hj
  obtain ⟨hreg,_,_,_,hcap,hhalf,hfull,hsel,_⟩ := good3_sound m j hg t hbox
  have hlo (i : Fin 3) : (lo m j i:ℝ) ≤ t i := hbox.1 i
  have hhi (i : Fin 3) : t i ≤ (hi m j i:ℝ) := hbox.2 i
  have hl : ((lo m j 1 + lo m j 2 : ℚ):ℝ) ≤ t 1+t 2 := by
    push_cast
    exact add_le_add (hlo 1) (hlo 2)
  have hu : t 1+t 2 ≤ ((hi m j 1+hi m j 2 : ℚ):ℝ) := by
    push_cast
    exact add_le_add (hhi 1) (hhi 2)
  have hgap : (level3 m j:ℝ) + (buffer m:ℝ) ≤ v (t 1+t 2) := by
    unfold level3 P4AOriginalBufferedFallbackCaps.table3
    push_cast
    rw [sub_add_cancel]
    exact qVLo_le_v hl hu
  exact ⟨hreg,hhalf,hcap,hfull,hsel,hgap⟩

/-- One bank width before N supplies a positive upper reserve for every
accepted row; no uniformity in a target-dependent ideal endpoint is used. -/
def sigma (m : ℕ) : ℝ := min (buffer m:ℝ) (1/1000)

theorem sigma_pos (m : ℕ) : 0 < sigma m := by
  exact lt_min (by exact_mod_cast buffer_pos m) (by norm_num)

theorem finiteRead_native_license {m : ℕ} {N : ℝ} {pre : List ℕ}
    {c : ℚ} (h : finiteRead m N pre = some c) :
    (1/2:ℝ) < c ∧ (c:ℝ) < 299/500 ∧
    ((thirdGuard N pre ∧ 3 < pre.length ∧
        (∀ i, prefixSquareExpr (point N 3 pre) i < (c:ℝ)) ∧
        (∀ i ∉ thirdMask, selectedSquareExpr thirdMask (point N 3 pre) i < (c:ℝ)) ∧
        (c:ℝ)+sigma m ≤ v (point N 3 pre 1 + point N 3 pre 2)) ∨
     (secondGuard N pre ∧
        (∀ i, prefixSquareExpr (point N 2 pre) i < (c:ℝ)) ∧
        (∀ i ∉ secondMask, selectedSquareExpr secondMask (point N 2 pre) i < (c:ℝ)) ∧
        (c:ℝ)+sigma m ≤ v (point N 2 pre 1))) := by
  have hs : sigma m ≤ (buffer m:ℝ) := min_le_left _ _
  have hsecond (h2 : secondRead m N pre = some c) :
      (1/2:ℝ) < c ∧ (c:ℝ) < 299/500 ∧
      ((thirdGuard N pre ∧ 3 < pre.length ∧
          (∀ i, prefixSquareExpr (point N 3 pre) i < (c:ℝ)) ∧
          (∀ i ∉ thirdMask, selectedSquareExpr thirdMask (point N 3 pre) i < (c:ℝ)) ∧
          (c:ℝ)+sigma m ≤ v (point N 3 pre 1 + point N 3 pre 2)) ∨
       (secondGuard N pre ∧
          (∀ i, prefixSquareExpr (point N 2 pre) i < (c:ℝ)) ∧
          (∀ i ∉ secondMask, selectedSquareExpr secondMask (point N 2 pre) i < (c:ℝ)) ∧
          (c:ℝ)+sigma m ≤ v (point N 2 pre 1))) := by
    obtain ⟨hg,hl,hu,hfull,hsel,hgap⟩ := secondRead_license h2
    exact ⟨hl,hu,Or.inr ⟨hg,hfull,hsel,by linarith only [hs,hgap]⟩⟩
  by_cases h2 : pre.length ≤ 2
  · simp [finiteRead,h2] at h
  · by_cases h3 : pre.length ≤ 3
    · simp only [finiteRead,if_neg h2,if_pos h3] at h
      exact hsecond h
    · by_cases ht : thirdGuard N pre
      · simp only [finiteRead,if_neg h2,if_neg h3,if_pos ht] at h
        obtain ⟨hg,hl,hu,hfull,hsel,hgap⟩ := thirdRead_license h
        exact ⟨hl,hu,Or.inl ⟨hg,by omega,hfull,hsel,by linarith only [hs,hgap]⟩⟩
      · simp only [finiteRead,if_neg h2,if_neg h3,if_neg ht] at h
        exact hsecond h

/-- Actual base decisions: the original old third policy is retained
literally, the finite bank may add a licensed ordinary test. -/
def finiteBase (d : OriginalData) (m : ℕ) (N : ℝ)
    (positive : Bool) (pre : List ℕ) : Bool :=
  old3 d N positive pre ||
    match finiteRead m N pre with
    | some c => ordinaryParityRosserPolicy false (N^(c:ℝ)) positive pre
    | none => false

def finiteSeed (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ) : ℝ :=
  match finiteRead m N pre with
  | some c => c
  | none => originalSeed d N pre

/-- The actual fourth/fifth row banks remain the original finite maxima.
Only the inherited fallback term is replaced by the certified finite one. -/
def finiteFive (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ) : ℝ :=
  max (oldFive d N pre) (finiteSeed d m N (rosserAncestor 4 pre))

theorem oldFive_le_finiteFive (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ) :
    oldFive d N pre ≤ finiteFive d m N pre := le_max_left _ _

/-- Strict actual fifth change implies a read from the concrete finite
bank. An absent row cannot manufacture a changed parent. -/
theorem strict_finiteFive_attained (d : OriginalData) (m : ℕ) (N : ℝ)
    (pre : List ℕ) (h : oldFive d N pre < finiteFive d m N pre) :
    ∃ c : ℚ, finiteRead m N (rosserAncestor 4 pre) = some c ∧
      finiteFive d m N pre = (c:ℝ) := by
  unfold finiteFive finiteSeed at h ⊢
  cases hr : finiteRead m N (rosserAncestor 4 pre) with
  | none =>
    rw [hr] at h
    simp only [max_eq_left (original_seed_le_old_five d N pre)] at h
    exact False.elim ((lt_irrefl _) h)
  | some c =>
    rw [hr] at h
    have hc : oldFive d N pre < (c:ℝ) := by
      by_contra hn
      rw [max_eq_left (le_of_not_gt hn)] at h
      exact (lt_irrefl _) h
    exact ⟨c,rfl,max_eq_right hc.le⟩

private theorem ordinary_approval_mono {D E : ℝ} (hDE : D ≤ E)
    (positive : Bool) (pre : List ℕ)
    (h : ordinaryParityRosserPolicy false D positive pre = true) :
    ordinaryParityRosserPolicy false E positive pre = true := by
  cases positive
  · have ha : ordinaryRosserPrefixAdmissible false D pre := by
      simpa [ordinaryParityRosserPolicy, oddFirstExitPolicy] using h
    have hb := ordinaryRosserPrefixAdmissible_mono false pre hDE ha
    simpa [ordinaryParityRosserPolicy, oddFirstExitPolicy] using hb
  · exact ordinaryParityRosserPolicy_upper_even _ _

/-- The finite base is contained in the actual ideal common base, with
the same original rank-2/rank-3 chronology. -/
theorem finiteBase_implies_common (d : OriginalData) (m : ℕ) (N : ℝ)
    (hN : 1 ≤ N) (positive : Bool) (pre : List ℕ)
    (h : finiteBase d m N positive pre = true) :
    P5OriginalCommonRefinedConstructor.common3 d N positive pre = true := by
  unfold finiteBase at h
  by_cases ho : old3 d N positive pre = true
  · simp [P5OriginalCommonRefinedConstructor.common3,ho]
  · have hold : old3 d N positive pre = false := by
      cases h0 : old3 d N positive pre <;> simp_all
    have hf := h
    rw [hold] at hf
    simp only [Bool.false_or] at hf
    simp only [P5OriginalCommonRefinedConstructor.common3,hold,Bool.false_or]
    have hs (c : ℚ) (h2 : secondRead m N pre = some c)
        (happ : ordinaryParityRosserPolicy false (N^(c:ℝ)) positive pre = true) :
        secondGuard N pre ∧
          ordinaryParityRosserPolicy false (N^v (point N 2 pre 1)) positive pre = true := by
      obtain ⟨hg,_,_,_,_,hgap⟩ := secondRead_license h2
      have hb : (0:ℝ) ≤ buffer m := by exact_mod_cast (buffer_pos m).le
      exact ⟨hg,ordinary_approval_mono (Real.rpow_le_rpow_of_exponent_le hN
        (by linarith only [hb,hgap])) positive pre happ⟩
    have ht (c : ℚ) (h3 : thirdRead m N pre = some c)
        (happ : ordinaryParityRosserPolicy false (N^(c:ℝ)) positive pre = true) :
        thirdGuard N pre ∧ ordinaryParityRosserPolicy false
          (N^v (point N 3 pre 1+point N 3 pre 2)) positive pre = true := by
      obtain ⟨hg,_,_,_,_,hgap⟩ := thirdRead_license h3
      have hb : (0:ℝ) ≤ buffer m := by exact_mod_cast (buffer_pos m).le
      exact ⟨hg,ordinary_approval_mono (Real.rpow_le_rpow_of_exponent_le hN
        (by linarith only [hb,hgap])) positive pre happ⟩
    by_cases h2 : pre.length ≤ 2
    · simp [finiteRead,h2] at hf
    · by_cases h3 : pre.length ≤ 3
      · simp only [finiteRead,if_neg h2,if_pos h3] at hf
        cases hr : secondRead m N pre with
        | none => simp [hr] at hf
        | some c =>
          have hf' : ordinaryParityRosserPolicy false (N^(c:ℝ)) positive pre = true := by
            simpa [hr] using hf
          obtain ⟨hguard,hpass⟩ := hs c hr hf'
          simpa [P5OriginalCommonRefinedConstructor.fallback23,
            P5OriginalAboveMuThirdLowerPhysicalCoefficient.finalPolicy,
            P5OriginalAboveMuThirdLowerPhysicalCoefficient.secondPolicy,
            P5OriginalAboveMuThirdLowerPhysicalCoefficient.secondReplacement,
            firstExitDepthSplicePolicy,h2,h3,hguard] using hpass
      · by_cases hg : thirdGuard N pre
        · simp only [finiteRead,if_neg h2,if_neg h3,if_pos hg] at hf
          cases hr : thirdRead m N pre with
          | none => simp [hr] at hf
          | some c =>
            have hf' : ordinaryParityRosserPolicy false (N^(c:ℝ)) positive pre = true := by
              simpa [hr] using hf
            obtain ⟨_,hpass⟩ := ht c hr hf'
            simpa [P5OriginalCommonRefinedConstructor.fallback23,
              P5OriginalAboveMuThirdLowerPhysicalCoefficient.finalPolicy,
              P5OriginalAboveMuThirdLowerPhysicalCoefficient.thirdReplacement,
              P5OriginalAboveMuThirdLowerPhysicalCoefficient.thirdQ,
              firstExitDepthSplicePolicy,h3,hg] using hpass
        · simp only [finiteRead,if_neg h2,if_neg h3,if_neg hg] at hf
          cases hr : secondRead m N pre with
          | none => simp [hr] at hf
          | some c =>
            have hf' : ordinaryParityRosserPolicy false (N^(c:ℝ)) positive pre = true := by
              simpa [hr] using hf
            obtain ⟨hguard,hpass⟩ := hs c hr hf'
            simpa [P5OriginalCommonRefinedConstructor.fallback23,
              P5OriginalAboveMuThirdLowerPhysicalCoefficient.finalPolicy,
              P5OriginalAboveMuThirdLowerPhysicalCoefficient.thirdReplacement,
              P5OriginalAboveMuThirdLowerPhysicalCoefficient.secondPolicy,
              P5OriginalAboveMuThirdLowerPhysicalCoefficient.secondReplacement,
              firstExitDepthSplicePolicy,h2,h3,hg,hguard] using hpass

/-- The new finite fifth cap is bounded by the *actual* ideal fifth cap.
The old seed is preserved even on cells on which no finite row is read. -/
theorem finiteFive_le_ideal (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ)
    (hlen : 5 ≤ pre.length) :
    finiteFive d m N pre ≤ P5OriginalCommonRefinedConstructor.exponent5 d N pre := by
  rw [common_five_eq_max_fallback]
  unfold finiteFive finiteSeed fallbackFour
  let a := rosserAncestor 4 pre
  have ha : a.length = 4 := by simp [a,rosserAncestor_length,Nat.min_eq_left (by omega : 4 ≤ pre.length)]
  change max (oldFive d N pre) (match finiteRead m N a with
      | some c => (c:ℝ) | none => originalSeed d N a) ≤
      max (oldFive d N pre) (fallbackSeed d N a)
  cases hr : finiteRead m N a with
  | none =>
    apply max_le (le_max_left _ _)
    exact (original_seed_le_old_five d N pre).trans (le_max_left _ _)
  | some c =>
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    unfold finiteRead at hr
    have h2 : ¬a.length ≤ 2 := by omega
    have h3 : ¬a.length ≤ 3 := by omega
    simp only [if_neg h2,if_neg h3] at hr
    by_cases hg : thirdGuard N a
    · rw [if_pos hg] at hr
      obtain ⟨_,_,_,_,_,hgap⟩ := thirdRead_license hr
      have hb : (0:ℝ) ≤ buffer m := by exact_mod_cast (buffer_pos m).le
      simp only [fallbackSeed,if_pos hg]
      linarith only [hb,hgap]
    · rw [if_neg hg] at hr
      obtain ⟨hguard,_,_,_,_,hgap⟩ := secondRead_license hr
      have hb : (0:ℝ) ≤ buffer m := by exact_mod_cast (buffer_pos m).le
      simp only [fallbackSeed,if_neg hg,if_pos hguard]
      linarith only [hb,hgap]

/-- Both finite comparisons use the same actual finite base, exactly as
the earlier ideal changed-parent comparison used the same ideal base. -/
def finitePolicy5 (d : OriginalData) (m : ℕ) (N : ℝ) (common : Bool) :
    Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 4 (finiteBase d m N)
    (frozenParityRosserPolicy false 5 (fun pre =>
      N^(if common then finiteFive d m N pre else oldFive d N pre)))

theorem finitePolicy5_even (d : OriginalData) (m : ℕ) (N : ℝ)
    (common : Bool) (pre : List ℕ) :
    finitePolicy5 d m N common true pre = true := by
  unfold finitePolicy5
  by_cases h4 : pre.length ≤ 4
  · simp [firstExitDepthSplicePolicy,h4,finiteBase,old3,HistoricalThirdCoarse.policy_even]
  · simp [firstExitDepthSplicePolicy,h4]

theorem finite_old_approval_implies_new (d : OriginalData) (m : ℕ) (N : ℝ)
    (hN : 1 ≤ N) (positive : Bool) (pre : List ℕ)
    (h : finitePolicy5 d m N false positive pre = true) :
    finitePolicy5 d m N true positive pre = true := by
  by_cases h4 : pre.length ≤ 4
  · simpa [finitePolicy5,firstExitDepthSplicePolicy,h4] using h
  · simp only [finitePolicy5,firstExitDepthSplicePolicy,if_neg h4,
      frozenParityRosserPolicy,ancestorFrozenPolicy,Bool.false_eq_true,if_false,if_true] at h ⊢
    exact ordinary_approval_mono (Real.rpow_le_rpow_of_exponent_le hN
      (oldFive_le_finiteFive d m N _)) positive pre h

theorem finitePolicy5_implies_ideal_common (d : OriginalData) (m : ℕ) (N : ℝ)
    (hN : 1 ≤ N) (common positive : Bool) (pre : List ℕ)
    (h : finitePolicy5 d m N common positive pre = true) :
    P5OriginalCommonRefinedConstructor.policy5 d N positive pre = true := by
  by_cases h4 : pre.length ≤ 4
  · simp only [finitePolicy5,firstExitDepthSplicePolicy,if_pos h4] at h
    simpa only [P5OriginalCommonRefinedConstructor.policy5,firstExitDepthSplicePolicy,if_pos h4]
      using finiteBase_implies_common d m N hN positive pre h
  · have hlen : 5 ≤ (rosserAncestor 5 pre).length := by
      simp [rosserAncestor_length,Nat.min_eq_left (by omega : 5 ≤ pre.length)]
    have hcap := finiteFive_le_ideal d m N (rosserAncestor 5 pre) hlen
    simp only [finitePolicy5,P5OriginalCommonRefinedConstructor.policy5,
      P5OriginalCommonRefinedConstructor.level5,firstExitDepthSplicePolicy,if_neg h4,
      frozenParityRosserPolicy,ancestorFrozenPolicy] at h ⊢
    apply ordinary_approval_mono _ positive pre h
    apply Real.rpow_le_rpow_of_exponent_le hN
    cases common
    · exact (oldFive_le_finiteFive d m N _).trans hcap
    · exact hcap

/-- The actual physical coefficients, with their literal attachment.
These are new finite coefficients, not an equality with the ideal ones. -/
def finiteRho (d : OriginalData) (m : ℕ) (common : Bool) (N cap : ℕ)
    (w z L : ℝ) : ℕ → ℝ :=
  actualSmallRoughRho (finitePolicy5 d m N common false) N cap w z L

def finiteModuli (d : OriginalData) (m : ℕ) (common : Bool) (N cap : ℕ)
    (w z : ℝ) : Finset ℕ :=
  actualSmallRoughModuli (finitePolicy5 d m N common false) N cap w z

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackPolicy
