import CanonicalRangeAssembly

/-! Validation-only canonical root. This module contains no literal tables,
no numeric recurrence, and no dependency on unbuilt production modules.
Its fields are the complete remaining concrete supplier interfaces.
A theorem on CanonicalInputs is conditional; the production root must
construct every field from actual checked data. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

structure CanonicalInputs (T : ℕ → Array HistoricNode)
    (A : ℕ → Array Pair) : Prop where
  tableShape : ∀ b, b < 1280 → (T b).size=128
  prefixShape : ∀ b, b < 1280 → (A b).size=129
  past : NatRange (HistoricalTile T) 0 99
  rest : NatRange (TilePass T) 99 1280
  zero : (A 0)[0]?=some (0,0)
  overlap : ∀ b, b+1 < 1280 → ∃ v : Pair,
    (A b)[128]?=some v ∧ (A (b+1))[0]?=some v
  advance : NatRange (PrefixLocalPass T A) 0 1280

theorem CanonicalInputs.boundary
    {T : ℕ → Array HistoricNode} {A : ℕ → Array Pair}
    (h : CanonicalInputs T A) (b : ℕ) (hb : b+1 < 1280) :
    PrefixBoundary A b := by
  obtain ⟨v,hl,hr⟩ := h.overlap b hb
  simp [PrefixBoundary,prefixTileRead,hl,hr]

theorem CanonicalInputs.anchor
    {T : ℕ → Array HistoricNode} {A : ℕ → Array Pair}
    (h : CanonicalInputs T A) :
    prefixTileRead A 0 0=(0,0) := by
  simp [prefixTileRead,h.zero]

theorem CanonicalInputs.joinRange
    {T : ℕ → Array HistoricNode} {A : ℕ → Array Pair}
    (h : CanonicalInputs T A) :
    NatRange (PrefixBoundary A) 0 1279 := by
  intro b _ hb
  exact h.boundary b (by omega)

theorem CanonicalInputs.readers
    {T : ℕ → Array HistoricNode} {A : ℕ → Array Pair}
    (h : CanonicalInputs T A) :
    (∀ i, i ≤ 196608 → lookup tableArray i=tileReader T i) ∧
    (∀ n, n ≤ 163840 → fastPrimitive n=prefixReader A n) :=
  tablePrefix_from_ranges T A h.past h.rest h.anchor h.joinRange h.advance

-- Exact overlap equality is transported from local arrays; a missing
-- boundary is not a valid zero. This is the sole boundary construction
-- recipe for the existing 1279 joins, not a new mathematical target.
theorem overlap_of_local
    (A : ℕ → Array Pair) (b : ℕ) (u v : Array Pair) (z : Pair)
    (hu : u=A b) (hv : v=A (b+1))
    (hl : u[128]?=some z) (hr : v[0]?=some z) :
    ∃ w : Pair, (A b)[128]?=some w ∧ (A (b+1))[0]?=some w := by
  exact ⟨z,hu ▸ hl,hv ▸ hr⟩

end F031V31
#print axioms F031V31.CanonicalInputs.boundary
#print axioms F031V31.CanonicalInputs.anchor
#print axioms F031V31.CanonicalInputs.joinRange
#print axioms F031V31.CanonicalInputs.readers
#print axioms F031V31.overlap_of_local
