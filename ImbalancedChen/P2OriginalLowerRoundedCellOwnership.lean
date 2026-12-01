import ImbalancedChen.P5OriginalStartsRoundedSupport
import ImbalancedChen.P2OriginalLowerCompactTraceBinding

/-!
The actual rounded lower root has one retained representative per active
label word. The representative is chosen from the original raw carrier
before any progression discrepancy is evaluated. The exact root sum
partitions through these words, including outward-rounded negative cells.
-/

namespace ImbalancedChen.P2OriginalLowerRoundedCellOwnership

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label cell «universe» rawSupport)
open P2LowerFiniteCellBetaCompiler (rho rho_at_product support)
open P5OriginalStartsCommonBetaCount
open P2LowerCanonicalRetainedTrace (raw_support_iff_canonical_trace)
open P2LowerCapPlanIntegerRetention (retainEven physicalWord)
open P2OriginalLowerCompactTraceBinding (codeAt)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff)
open P2PhysicalIncomingPrefixCells (CapPlan incomingCode)
open P2LowerCapPlanIntegerRetention (marked)

/-- Every indexed word has a real retained modulus in the original raw
carrier. Equal original labels appear only once in this finite image. -/
def retainedLabels (policy : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ) : Finset (List ℤ) :=
  (rawSupport policy N cap w z).image (label N tau)

/-- The least retained natural modulus with the given original label
word. A nonempty indexed cell uses this actual modulus as its fixed owner. -/
def retainedCellOwner (policy : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ)
    (word : List ℤ) : ℕ :=
  let kept := (rawSupport policy N cap w z).filter (fun r => label N tau r = word)
  if h : kept.Nonempty then kept.min' h else 0

/-- The fixed owner lies in the raw support and has precisely that word. -/
theorem retainedCellOwner_raw_and_label (policy : List ℕ → Bool) (N cap : ℕ)
    (w z tau : ℝ) {word : List ℤ} (hw : word ∈ retainedLabels policy N cap w z tau) :
    retainedCellOwner policy N cap w z tau word ∈ rawSupport policy N cap w z ∧
      label N tau (retainedCellOwner policy N cap w z tau word) = word := by
  let kept := (rawSupport policy N cap w z).filter (fun r => label N tau r = word)
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hw
  have hne : kept.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, heq⟩⟩
  have howner : retainedCellOwner policy N cap w z tau word = kept.min' hne := by
    change (if h : kept.Nonempty then kept.min' h else 0) = kept.min' hne
    rw [dif_pos hne]
  rw [howner]
  exact Finset.mem_filter.mp (Finset.min'_mem _ _)

/-- On a native cap plan, the fixed owner retains its original canonical
integer history. This is the very trace tested by the raw support. -/
theorem retainedCellOwner_native_trace {depth mesh N : ℕ}
    (P : CapPlan depth mesh) (a b seed z0 z tau : ℝ) (cap : ℕ)
    (hN : 1 < (N : ℝ)) (hmargin : 2 * z < seed) {word : List ℤ}
    (hw : word ∈ retainedLabels (retainEven P a b seed N) N cap z0 ((N : ℝ) ^ z) tau) :
    let owner := retainedCellOwner (retainEven P a b seed N) N cap z0 ((N : ℝ) ^ z) tau word
    owner ∈ «universe» N cap z0 ((N : ℝ) ^ z) ∧ label N tau owner = word ∧
      retainEven P a b seed N owner.primeFactorsList = true := by
  obtain ⟨hraw, hlabel⟩ := retainedCellOwner_raw_and_label _ N cap z0 ((N : ℝ) ^ z) tau hw
  obtain ⟨hu, htrace⟩ := (raw_support_iff_canonical_trace P a b seed hN cap z0 z hmargin _).mp hraw
  exact ⟨hu, hlabel, htrace⟩

/-- The actual compact rank-three lookup reads only the owner history's
first three chronological slots. -/
theorem third_owner_code_reads_prefix (S : CompactStart) (mesh N r : ℕ) :
    codeAt S mesh 3 (physicalWord N r.primeFactorsList) =
      codeAt S mesh 3 ((physicalWord N r.primeFactorsList).take 3) := by
  simp only [codeAt, incomingCode, marked, ← List.map_take, List.take_take, min_self]

/-- A nonzero actual physical coefficient has an indexed retained word,
including when the outward rounding has added a new rough modulus. -/
theorem label_mem_of_nonzero_rounded_product (policy : List ℕ → Bool) (N cap : ℕ)
    (w z tau L : ℝ) {s d : ℕ} (hs : s ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w z) (hactive : rho policy N cap w z tau L (s * d) ≠ 0) :
    label N tau d ∈ retainedLabels policy N cap w z tau := by
  rw [rho_at_product policy N cap w z tau L hs hd] at hactive
  obtain ⟨_, r, hr, heq⟩ := rounded_nonzero_has_retained_witness policy N cap w z tau (mul_ne_zero_iff.mp hactive).1
  exact Finset.mem_image.mpr ⟨r, hr, heq.symm⟩

/-- The complete actual rounded lower support sum partitions by its
distinct retained label owners. The original physical coefficient and
small factor are kept in every summand. -/
theorem rounded_root_sum_by_retained_cells (policy : List ℕ → Bool) (N cap : ℕ)
    (w z tau L : ℝ) (H : ℕ → ℝ) :
    (∑ q ∈ support N cap w z, rho policy N cap w z tau L q * H q) =
      ∑ word ∈ retainedLabels policy N cap w z tau,
        ∑ s ∈ actualSmallRosserSupport N cap w,
          ∑ d ∈ cell N cap w z tau (retainedCellOwner policy N cap w z tau word),
            rho policy N cap w z tau L (s * d) * H (s * d) := by
  let U := «universe» N cap w z
  let S := actualSmallRosserSupport N cap w
  let V := retainedLabels policy N cap w z tau
  let f := fun s d : ℕ => rho policy N cap w z tau L (s * d) * H (s * d)
  have hroot : (∑ q ∈ support N cap w z, rho policy N cap w z tau L q * H q) =
      ∑ s ∈ S, ∑ d ∈ U, f s d := by
    unfold support
    rw [sum_smallRoughModuli
      (fun _ hs => actualSmallRosserSupport_smallPrimeSupportedAt N cap w hs)
      (fun _ hd => P2LowerFiniteCellRounding.universe_rough N cap w z hd)]
    exact Finset.sum_product S U (fun p : ℕ × ℕ => f p.1 p.2)
  have hfibre (s : ℕ) (hs : s ∈ S) : (∑ d ∈ U, f s d) =
      ∑ word ∈ V, ∑ d ∈ cell N cap w z tau (retainedCellOwner policy N cap w z tau word), f s d := by
    let kept := U.filter (fun d => label N tau d ∈ V)
    have hkeep : (∑ d ∈ kept, f s d) = ∑ d ∈ U, f s d := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hnot
      have hl : label N tau d ∉ V := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
      have hz : rho policy N cap w z tau L (s * d) = 0 := by
        by_contra hne
        exact hl (label_mem_of_nonzero_rounded_product policy N cap w z tau L hs hd hne)
      simp [f, hz]
    have hgroup := Finset.sum_fiberwise_of_maps_to (s := kept) (t := V)
      (fun (d : ℕ) hd => (Finset.mem_filter.mp hd).2) (f s)
    calc
      _ = ∑ d ∈ kept, f s d := hkeep.symm
      _ = ∑ word ∈ V, ∑ d ∈ kept.filter (fun d => label N tau d = word), f s d := hgroup.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro word hw
        have hlabel := (retainedCellOwner_raw_and_label policy N cap w z tau hw).2
        have heq : kept.filter (fun d => label N tau d = word) =
            cell N cap w z tau (retainedCellOwner policy N cap w z tau word) := by
          ext d
          simp only [kept, cell, Finset.mem_filter, hlabel]
          constructor
          · rintro ⟨⟨hd, _⟩, he⟩
            exact ⟨hd, he⟩
          · rintro ⟨hd, he⟩
            exact ⟨⟨hd, he.symm ▸ hw⟩, he⟩
        rw [heq]
  rw [hroot]
  calc
    _ = ∑ s ∈ S, ∑ word ∈ V,
        ∑ d ∈ cell N cap w z tau (retainedCellOwner policy N cap w z tau word), f s d :=
      Finset.sum_congr rfl hfibre
    _ = _ := Finset.sum_comm

/-- The actual sharp PP error of the original lower starts uses the
same global cell partition and the same physical coefficient. -/
theorem common_rounded_sharp_error_by_retained_cells (policy : List ℕ → Bool) (N : ℕ)
    (epsilon z tau : ℝ) :
    let cap := commonCap N
    let w := commonPresieve epsilon N
    let L := commonBetaLevel epsilon N
    sharpError epsilon N z tau policy =
      ∑ word ∈ retainedLabels policy N cap w z tau,
        ∑ s ∈ actualSmallRosserSupport N cap w,
          ∑ d ∈ cell N cap w z tau (retainedCellOwner policy N cap w z tau word),
            rho policy N cap w z tau L (s * d) * (chenPrimeAPCount N N (s * d) -
              ((chenPrimePrefix N).card : ℝ) / (Nat.totient (s * d) : ℝ)) := by
  exact rounded_root_sum_by_retained_cells policy N (commonCap N) (commonPresieve epsilon N) z tau
    (commonBetaLevel epsilon N) (fun q => chenPrimeAPCount N N q -
      ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ))

end

end ImbalancedChen.P2OriginalLowerRoundedCellOwnership
