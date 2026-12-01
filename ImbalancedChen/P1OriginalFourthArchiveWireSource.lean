import ImbalancedChen.P1HistoricalFifthOriginalByteLiteral
import ImbalancedChen.P1OriginalFourthPackedParserCompleteness
import ImbalancedChen.P1OriginalFourthIntegerGeometryAdmission

/-!
The original 17-byte fourth-row payload is read from the tracked manuscript
fixture. The lossless parser preserves all 3,699,127 wire occurrences in order.
Integer geometry is an explicit per-row admission test.
-/
namespace ImbalancedChen.P1OriginalFourthArchiveWireSource

open Lean Elab Term
open P1HistoricalFifthOriginalByteLiteral

elab "include_original_fourth_bytes% " path:str : term => do
  let sourceFile := System.FilePath.mk (← getFileName)
  let raw ← IO.FS.readBinFile (sourceFile.withFileName path.getString)
  if raw.size != 62885159 then
    throwError "original fourth payload must contain 62885159 bytes; found {raw.size}"
  let mut layer : Array Expr := #[]
  for leaf in [: (raw.size + 255) / 256] do
    let start := 256 * leaf
    let count := min 256 (raw.size - start)
    let mut packed : Nat := 0
    for digit in [:count] do
      packed := 256 * packed + (raw.get! (start + count - 1 - digit)).toNat
    layer := layer.push <| mkApp2 (mkConst ``ByteLiteral.block)
      (mkNatLit count) (mkNatLit packed)
  while 1 < layer.size do
    let mut next : Array Expr := #[]
    for pair in [: (layer.size + 1) / 2] do
      let left := layer[2 * pair]!
      if 2 * pair + 1 < layer.size then
        next := next.push <| mkApp2 (mkConst ``ByteLiteral.node) left layer[2 * pair + 1]!
      else
        next := next.push left
    layer := next
  if layer.isEmpty then return mkConst ``ByteLiteral.empty else return layer[0]!

noncomputable section
open scoped Classical
open P1OriginalFourthPackedTable P1OriginalFourthPackedParserCompleteness
open P1OriginalFourthPackedArithmeticSoundness
open P1OriginalFourthIntegerGeometryAdmission P2OriginalFourthCapProducerInterface

def originalFourthLiteral : ByteLiteral :=
  include_original_fourth_bytes% "../proof-continuation-data/fourth-original/FourthRows17LE.bin"

def originalFourthBytes : List Nat := originalFourthLiteral.bytes

/-- The length of the balanced byte literal. -/
theorem originalFourthLiteral_length :
    originalFourthLiteral.byteLength = 62885159 := by decide

theorem originalFourthBytes_length : originalFourthBytes.length = 62885159 := by
  rw [originalFourthBytes, ByteLiteral.bytes_length, originalFourthLiteral_length]

theorem originalFourthBytes_valid : ValidBytes originalFourthBytes :=
  originalFourthLiteral.bytes_bound

theorem originalFourth_parse_exists :
    ∃ rows : List FourthWireRow, decodeWireRows originalFourthBytes = some rows := by
  apply decodeWireRows_complete
  rw [originalFourthBytes_length]
  exact ⟨3699127, by norm_num⟩

/-- There is no empty-bank fallback on a failed parse. -/
def originalFourthWireRows : List FourthWireRow :=
  Classical.choose originalFourth_parse_exists

theorem originalFourth_parse :
    decodeWireRows originalFourthBytes = some originalFourthWireRows :=
  Classical.choose_spec originalFourth_parse_exists

theorem originalFourth_wire_source :
    (∀ r ∈ originalFourthWireRows, UnsignedRow r) ∧
      originalFourthWireRows.length = 3699127 ∧
      encodeRows originalFourthWireRows = originalFourthBytes := by
  obtain ⟨hu, hl, he⟩ := decodeWireRows_sound _ _ originalFourthBytes_valid originalFourth_parse
  rw [originalFourthBytes_length] at hl
  exact ⟨hu, by omega, he⟩

def originalRows4 : Finset ProducerRow :=
  (originalFourthWireRows.map FourthWireRow.toProducerRow).toFinset

/-- Original integer geometry is an explicit test, not an arbitrary licence. -/
def originalAdmission4 (r : ProducerRow) : Prop :=
  ∃ raw ∈ originalFourthWireRows,
    raw.toProducerRow = r ∧ integerGeometryAccept (toCommonRow raw) = true

theorem originalRows4_source (r : ProducerRow) :
    r ∈ originalRows4 ↔ ∃ raw ∈ originalFourthWireRows, raw.toProducerRow = r := by
  simp only [originalRows4, List.mem_toFinset, List.mem_map]

theorem originalAdmission4_geometry (r : ProducerRow) (hr : originalAdmission4 r) :
    r.Geometry := by
  obtain ⟨raw, _, rfl, hg⟩ := hr
  simpa only [toCommonRow_producer] using
    integerGeometryAccept_geometry (toCommonRow raw) hg

theorem originalAdmission4_mem (r : ProducerRow) (hr : originalAdmission4 r) :
    r ∈ originalRows4 := by
  obtain ⟨raw, hm, he, _⟩ := hr
  exact (originalRows4_source r).mpr ⟨raw, hm, he⟩

end
end ImbalancedChen.P1OriginalFourthArchiveWireSource
