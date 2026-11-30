import ImbalancedChen.P4AOriginalFull87SourceDictionary

/-!
CANDIDATE / NO KERNEL CREDIT in this round.
Base: 298f394c020b6718287f021fb73489364828f17e.
Reuse the exact winner, leftMasks, kind and kindWinner definitions from
the existing ownership source (blob 76850ed3c0afdae208543383266c1f58db3abe55). No new source region,
mask or arithmetic condition is introduced.

Exact external literal replay: 87 original labels; kind counts
15,15,13,1,1,13,12,7,10; all 498 unordered different-label pairs in the
same kind have a separating nonwinner mask in 1..63; zero failures.
Counts of pairs with 1..8 separators: 110,143,118,74,33,14,4,2.
Input blob SHA:
P4AOriginalAscendingFourteenAffineSource 36d9e058f2c0f8ff444413ab298608fd8125a790
P4AOriginalSeed7Unequal15Literal c3d6a151ff31089e163564b696831a0da66183c6
OriginalDescendingFifteenCellOwnership a45a25fc6ff041fd2391ece39a9d93fdd4e0d13f
OriginalAscendingThirteenCellOwnership 1724b0414518a602af24bf7d15483a175db6723c
P4AOriginalFirstFailureH3Literal 535c50da36caa41b5b31932a80b75494c6763c6c
P4AOriginalFirstFailureH5H7Literal b5de84d59d50b924b77e61e6bf5ddbc0aa3566e7

62 literal side/priority coefficient vectors checked against exact
original row indices: nine 13 x {15,16}; fiftyA and fiftyD each 15;
h5 7 x {15,17}; h7 10 x {15,17}. All matched exactly.
This is not a new source payload and does not certify real inequalities
until the candidate below is compiled.

Previous ownership attempt failed on Rat division reduction (decide stuck
at Rat.inv), dependent Fin numerals, and conditional Decidable instance
differences. Use explicit row indices, literal definitional identities,
and Fin.ext rather than reducing rational inverses. The two imports of
the prior Ownership proof are cached in P1. P1 is shared with B and C;
backup P2/P3 sessions are terminated, public Cloud returned 429.
No independent compile or axiom audit of this candidate was available.
Do not add it to MANIFEST.json as verified.

Integration: replace the old same_kind_separator body by the signature
injectivity argument here. Source-row proof repairs must still establish
source_old_planes, source_winner_tent, source_kind_rows/common_source_kind.
Then use original source_owner_unique, with
3*A(s)+C(s)=4*cap, to finish the ownership theorem.
The actual sixth parent comparison, finite-box dynamic owner and
compiler density reserve remain separate.
-/
namespace ImbalancedChen.P4AOriginalFull87OwnershipFiniteData
open VariableEnvelope P4AOriginalFull87SourceDictionary

def winner : Cell → ℕ
  | .remaining c => P4AOriginalRemainingEighthSources.winner c
  | .descending _ => 6
  | _ => 9

def leftMasks : Cell → Finset ℕ
  | .remaining c => P4AOriginalRemainingEighthSources.leftMasks c
  | .descending i => OriginalDescendingFifteenCellOwnership.leftMasks i
  | .ascendingPair i => OriginalAscendingThirteenCellOwnership.leftMasks i
  | .h3 i => P4AOriginalFirstFailureH3Literal.leftMasks i

/-- This is the source chronology/branch kind, not a new permission. -/
def kind : Cell → Fin 9
  | .remaining (.ascending _) | .remaining .seed => 0
  | .descending _ => 1
  | .remaining (.nine _) => 2
  | .remaining .fiftyA => 3
  | .remaining .fiftyD => 4
  | .ascendingPair _ => 5
  | .h3 _ => 6
  | .remaining (.h5 _) => 7
  | .remaining (.h7 _) => 8


def kindWinner (k : Fin 9) : ℕ := if k.val ≤ 1 then 6 else if k.val = 3 ∨ k.val = 4 then 50 else 9

theorem kindWinner_eq (c : Cell) : kindWinner (kind c) = winner c := by
  cases c with
  | remaining c => cases c <;> norm_num [kindWinner,kind,winner,P4AOriginalRemainingEighthSources.winner]
  | descending i => norm_num [kindWinner,kind,winner]
  | ascendingPair i => norm_num [kindWinner,kind,winner]
  | h3 i => norm_num [kindWinner,kind,winner]


/-- Filter out the omitted winner and retain only original legal masks. -/
def nonwinnerLeft (c : Cell) : Finset ℕ :=
  (leftMasks c).filter (fun m => m ∈ Finset.Icc 1 63 ∧ m ≠ winner c)

def signature (c : Cell) : Fin 9 × Finset ℕ :=
  (kind c, nonwinnerLeft c)

/- One finite image cardinality computation replaces the original
498 existential searches. This remains a pending kernel decision. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signature_injective : Function.Injective signature := by
  have hcard : (Finset.univ.image signature).card = (Finset.univ : Finset Cell).card := by decide
  have h := Finset.card_image_iff.mp hcard
  intro c d he
  exact h (by simp) (by simp) he

theorem same_kind_separator (c d : Cell) (hcd : c ≠ d) (hk : kind c = kind d) :
    ∃ m ∈ Finset.Icc 1 63, m ≠ winner c ∧ m ≠ winner d ∧
      ((m ∈ leftMasks c ∧ m ∉ leftMasks d) ∨
        (m ∈ leftMasks d ∧ m ∉ leftMasks c)) := by
  classical
  have hw : winner c = winner d := by
    rw [← kindWinner_eq c, ← kindWinner_eq d, hk]
  have hne : nonwinnerLeft c ≠ nonwinnerLeft d :=
    fun he => hcd (signature_injective (Prod.ext hk he))
  by_cases hsub : nonwinnerLeft c ⊆ nonwinnerLeft d
  · obtain ⟨m, hm, hn⟩ := Finset.not_subset.mp
      (show ¬ nonwinnerLeft d ⊆ nonwinnerLeft c from
        fun h => hne (Finset.Subset.antisymm hsub h))
    obtain ⟨hmd, hr, hnw⟩ := Finset.mem_filter.mp hm
    have hnwc : m ≠ winner c := by rw [hw]; exact hnw
    refine ⟨m, hr, hnwc, hnw, Or.inr ⟨hmd, ?_⟩⟩
    intro hc
    exact hn (Finset.mem_filter.mpr ⟨hc, hr, hnwc⟩)
  · obtain ⟨m, hm, hn⟩ := Finset.not_subset.mp hsub
    obtain ⟨hmc, hr, hnw⟩ := Finset.mem_filter.mp hm
    have hnwd : m ≠ winner d := by rw [← hw]; exact hnw
    refine ⟨m, hr, hnw, hnwd, Or.inl ⟨hmc, ?_⟩⟩
    intro hd
    exact hn (Finset.mem_filter.mpr ⟨hd, hr, hnwd⟩)

open P4AOriginalRemainingEighthSources (row rowCount)

theorem nine_side_coeff (i : Fin 13) :
    row (.nine i) ⟨15, by norm_num [rowCount]⟩ = (![25/64,-2,0,0,-2,0,0,0,0] : Fin 9 → ℚ) := by
  fin_cases i <;> rfl

theorem nine_region_coeff (i : Fin 13) :
    row (.nine i) ⟨16, by norm_num [rowCount]⟩ = (![-25/64,0,2,2,0,0,0,0,0] : Fin 9 → ℚ) := by
  fin_cases i <;> rfl

theorem fiftyA_side_coeff :
    row .fiftyA ⟨15, by norm_num [rowCount]⟩ = (![25/64,0,-2,0,0,-2,-2,0,0] : Fin 9 → ℚ) := by
  rfl

theorem fiftyD_side_coeff :
    row .fiftyD ⟨15, by norm_num [rowCount]⟩ = (![-25/64,0,2,0,0,2,2,0,0] : Fin 9 → ℚ) := by
  rfl

theorem h5_side_coeff (i : Fin 7) :
    row (.h5 i) ⟨15, by norm_num [rowCount]⟩ = (![25/64,-2,0,0,-2,0,0,0,0] : Fin 9 → ℚ) := by
  fin_cases i <;> rfl

theorem h7_side_coeff (i : Fin 10) :
    row (.h7 i) ⟨15, by norm_num [rowCount]⟩ = (![25/64,-2,0,0,-2,0,0,0,0] : Fin 9 → ℚ) := by
  fin_cases i <;> rfl

theorem h5_region_coeff (i : Fin 7) :
    row (.h5 i) ⟨17, by norm_num [rowCount]⟩ = (![-25/128,0,1,1,0,0,0,0,0] : Fin 9 → ℚ) := by
  fin_cases i <;> rfl

theorem h7_region_coeff (i : Fin 10) :
    row (.h7 i) ⟨17, by norm_num [rowCount]⟩ = (![-25/128,0,1,1,0,0,0,0,0] : Fin 9 → ℚ) := by
  fin_cases i <;> rfl

end ImbalancedChen.P4AOriginalFull87OwnershipFiniteData
