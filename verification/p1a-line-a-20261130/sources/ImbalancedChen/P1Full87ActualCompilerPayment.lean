import ImbalancedChen.P1Full87ActualCompilerReads
import ImbalancedChen.P1Full87ActualTaggedSupport
import ImbalancedChen.P1Full87ActualNativeProgram
import ImbalancedChen.P4AUpperTaggedFirstPrefixDisagreementCore
import ImbalancedChen.P4AFull87NativeAdmissionFamiliesCore
import ImbalancedChen.P4AFull87PhysicalReserveFromRateCore

/-!
The actual saved-sixth/finite-eighth policy has a finite catalogue of
all its tagged compiler changes. Frozen reads come from its genuine
finite fallback and eighth cap; a native disagreement is paid by the
existing complete affine program, including its changing source guard.
No native affine-sign decisions are added to the tag.

The resulting physical error can be made arbitrarily small after beta
has already been fixed. This preserves the joint source/fallback/beta
schedule instead of choosing a second, incompatible small-prime cutoff.
The width and threshold precede N, and the scalar and native catalogue
depend only on the already fixed coarse source data.
-/
namespace ImbalancedChen.P1Full87ActualCompilerPayment
noncomputable section
open scoped Classical BigOperators
open P4AUpperTaggedParityCompiler P4AUpperTaggedFirstPrefixDisagreement
open P4AHeldTaggedCompilerSupport P4AUpperTaggedFrozenAdmissionCatalogue
open P4AFull87NativeAdmissionFamilies P4AFull87OrdinaryAdmissionDeletion
open P4AFull87NativeThirdProgram
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1Full87ActualCompilerReads
open P4AFull87PhysicalReserveFromRate (Keep Tags WallRate)
open P4AFull87PhysicalReserveFromRate (choose_width)

private theorem parity_after (p : Bool) (xs : List ℕ) :
    polarityAfter p xs.length = if evenListLength xs then p else !p := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,polarityAfter,ih,evenListLength]
    cases evenListLength xs <;> cases p <;> rfl

private theorem native_on_coords (d : OriginalData) (m N x : ℕ)
    (hN : 1 < N) (hr : 6 ≤ x.primeFactorsList.length) :
    (complete d).eval (P4AFull87ActualAffineDeletion.coords N 6 x.primeFactorsList.reverse) =
      P1HistoricalFifthFiniteFallbackLaterPreservation.complete6
        P1SavedSixthFirstKeyBinding.actualSaved d m N false
        (rosserAncestor 6 x.primeFactorsList) := by
  rw [P4AFull87ActualAffineDeletion.canonical_coords N 6 x hr,
    ← P4AFull87SamePieceCapVariation.coord_ancestor hr N]
  exact P1Full87ActualNativeProgram.complete_on_canonical_six d m N x
    (by exact_mod_cast hN) hr

/-- Every changed actual cell crosses either a genuine finite cap wall
or a wall of the same native sixth program. Earlier frozen historical
decisions agree by their recorded ancestor, not by a boundary assumption. -/
theorem changed_seen (delta : ℝ) (n : ℕ) (d : OriginalData) (he : 0 ≤ d.e)
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ VariableEnvelope.mu)
    (m N cap : ℕ) (hN : 2 ≤ N) (omega v tau : ℝ)
    (hw : 0 < omega) (hv : omega ≤ v) (ht : 0 < tau) {x : ℕ}
    (hx : x ∈ «universe» N cap ((N:ℝ)^omega) ((N:ℝ)^v))
    (hc : changed (keep delta n d m N) (tag delta n d m N)
      N cap ((N:ℝ)^omega) ((N:ℝ)^v) tau x) :
    Seen (complete d) (scalars n d m) N cap (J0 omega) omega v tau x := by
  let F := keep delta n d m N
  let tags := tag delta n d m N
  have hJ : x.primeFactorsList.length < J0 omega := by
    obtain ⟨u,hu⟩ := (changed_implies_crossing F tags _ _ _ _ _ hx hc).1
    obtain ⟨hu1,hu2⟩ := Finset.mem_inter.mp hu
    rw [← cell_rank_preserved _ _ _ _ _ _ hu1]
    exact (P1Full87ActualTaggedSupport.raw_range delta n d he m N cap hN omega _ hw hu2).1
  obtain ⟨y,hy,heq,_,k,hk,ho,hneq,_⟩ :=
    changed_first_actual_odd_prefix F tags _ _ _ _ _ hx hc
  let r := k+1
  have hr : r ≤ x.primeFactorsList.length := by omega
  have hry : r ≤ y.primeFactorsList.length := by
    rw [cell_rank_preserved _ _ _ _ _ _ hy]
    exact hr
  have rev (z : ℕ) (hz : r ≤ z.primeFactorsList.length) :
      (z.primeFactorsList.reverse.take r).reverse = rosserAncestor r z.primeFactorsList := by
    rw [← canonicalPrefix_ofFn hz,reversed_prefix z r hz]
  change F ((x.primeFactorsList.reverse.take r).reverse) ≠
    F ((y.primeFactorsList.reverse.take r).reverse) at hneq
  rw [rev x hr,rev y hry] at hneq
  have hodd : evenListLength (rosserAncestor r x.primeFactorsList) = false := by
    have hlen : (rosserAncestor r x.primeFactorsList).length = r := by
      simp only [rosserAncestor_length,Nat.min_eq_left hr]
    have hp : polarityAfter true r = false := ho
    rw [← hlen,parity_after] at hp
    cases heven : evenListLength (rosserAncestor r x.primeFactorsList) <;> simp_all
  obtain ⟨hread,hhist⟩ := read_tag heq
  let q := reads delta n d m N x
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hvx := policy_read delta n d h4 h5 m N hNr r x hr
  have hvy := policy_read delta n d h4 h5 m N hNr r y hry
  rw [hread] at hvy
  have hdiff : evaluate d m N r x (mode r q) ≠ evaluate d m N r y (mode r q) :=
    fun e => hneq (hvx.trans (e.trans hvy.symm))
  cases hmode : mode r q with
  | common =>
      have ha := (mode_bounds r q).1 hmode
      have hsame := (early_agree d N x y r (by omega) hr hry hhist.symm hodd).1
      exact False.elim (hdiff (by
        simpa only [hmode,evaluate] using hsame))
  | oldFifth =>
      have ha := (mode_bounds r q).2.1 hmode
      have hsame := (early_agree d N x y r ha hr hry hhist.symm hodd).2
      exact False.elim (hdiff (by
        simpa only [hmode,evaluate] using hsame))
  | fixed a =>
      apply constant_seen _ _ N cap _ (by omega) omega v tau hw hv ht tags hx hy
        hr (hr.trans hJ.le) a.property
      intro h
      exact hdiff (by
        simpa only [hmode,evaluate] using
          congrArg (fun q : Prop => decide q) (propext h))
  | native =>
      have h6 := (mode_bounds r q).2.2 hmode
      apply native_seen _ _ N cap _ (by omega) omega v tau hw hv ht tags hx hy
        h6.le hr (hr.trans hJ.le)
      rw [native_on_coords d m N x (by omega) (h6.le.trans hr),
        native_on_coords d m N y (by omega) (h6.le.trans hry)]
      intro h
      exact hdiff (by
        simpa only [hmode,evaluate] using
          congrArg (fun q : Prop => decide q) (propext h))

abbrev count (n : ℕ) (d : OriginalData) (m : ℕ) :=
  Fintype.card (Family (complete d) (scalars n d m))

/-- A single finite wall catalogue pays the complete actual changed set.
Its cardinality is independent of N, beta, and the fine width. -/
theorem actual_rate (delta : ℝ) (n : ℕ) (d : OriginalData) (he : 0 ≤ d.e)
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ VariableEnvelope.mu)
    (m : ℕ) :
    WallRate (count n d m) (keep delta n d m) (tag delta n d m) := by
  obtain ⟨K,E,hK,hE,hh⟩ := P4AFull87FiniteWallRate.exists_finite_rate
    (ι := Family (complete d) (scalars n d m))
  refine ⟨K,E,hK,hE,?_⟩
  intro B hB N cap hN hEven omega v tau hw hv hv1 ht h3 hlog
  apply hh B hB N cap (by omega) hEven omega v tau hw hv hv1 ht.le h3 hlog
    (bank (complete d) (scalars n d m) N (J0 omega))
  intro x hx
  obtain ⟨hU,hc⟩ := Finset.mem_filter.mp hx
  exact changed_seen delta n d he h4 h5 m N cap hN omega v tau hw hv ht hU hc

end
end ImbalancedChen.P1Full87ActualCompilerPayment
