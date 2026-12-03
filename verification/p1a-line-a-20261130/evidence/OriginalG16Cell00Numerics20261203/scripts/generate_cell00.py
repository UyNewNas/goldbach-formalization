from pathlib import Path
from fractions import Fraction as Q
import hashlib
import json

ROOT = Path('/workspace/p1a-g16-cell00-20261203')
SOURCE = Path('/workspace/goldbach-research/eighth-prefix-family-20261009-cell-00.witness.json')
EXPECTED = '360a9ef6bbe76fe38fc8146a16e821f43ade93e9e41911bc3a2dfd8b49067ee6'
raw = SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest() == EXPECTED
data = json.loads(raw)
assert data['cell_id'] == 0 and data['dimension'] == 8 and data['physical_jacobian'] == 1
assert len(data['vertices']) == 16 and len(data['simplices']) == 8

def rat(x):
    x = Q(x)
    return str(x.numerator) if x.denominator == 1 else f'({x.numerator} / {x.denominator})'

def arr(xs):
    return '#[' + ', '.join(xs) + ']'

def vec(xs):
    return '![' + ', '.join(xs) + ']'

def matrix(xs):
    return vec([vec([rat(x) for x in row]) for row in xs])

def lu(a):
    u = [row[:] for row in a]
    lower = [[Q(int(i == j)) for j in range(8)] for i in range(8)]
    perm = list(range(8))
    for k in range(8):
        p = next(i for i in range(k, 8) if u[i][k])
        if p != k:
            u[k], u[p] = u[p], u[k]
            perm[k], perm[p] = perm[p], perm[k]
            for j in range(k):
                lower[k][j], lower[p][j] = lower[p][j], lower[k][j]
        for i in range(k + 1, 8):
            lower[i][k] = u[i][k] / u[k][k]
            for j in range(k, 8):
                u[i][j] -= lower[i][k] * u[k][j]
    for i in range(8):
        for j in range(8):
            assert a[perm[i]][j] == sum(lower[i][k] * u[k][j] for k in range(8))
    return perm, lower, u

records = []
certificates = []
for ordinal, row in enumerate(data['simplices']):
    assert row['simplex_id'] == ordinal and len(row['vertex_ids']) == 9
    records.append('  { simplexId := %d\n    vertexIds := %s\n    physicalVolume := %s\n    meanGap := %s\n    factorMaxima := %s\n    gapWeightedMeans := %s\n    maxBound := %s\n    jensenBound := %s\n    maxFloor := %s\n    jensenFloor := %s }' % (
        ordinal, arr(map(str, row['vertex_ids'])), rat(row['physical_volume']), rat(row['mean_gap']),
        arr(map(rat, row['factor_maxima'])), arr(map(rat, row['gap_weighted_means'])),
        rat(row['max_bound']), rat(row['jensen_bound']), row['max_floor_Q96'], row['jensen_floor_Q96']))
    vertices = [[Q(x) for x in data['vertices'][i]] for i in row['vertex_ids']]
    # Existing LU supplier uses column edges; the original G16 matrix uses row edges.
    edge = [[vertices[j + 1][i] - vertices[0][i] for j in range(8)] for i in range(8)]
    perm, lower, upper = lu(edge)
    certificates.append('  { (default : LU.Certificate) with\n    geometry := { (default : P2OriginalSaving19Archive.GeometryRow) with\n      physicalVolume := %s }\n    perm := %s\n    lower := %s\n    upper := %s }' % (
        rat(row['physical_volume']), vec(map(str, perm)), matrix(lower), matrix(upper)))

source = '''import ImbalancedChen.P2OriginalSaving16ArchiveData
import ImbalancedChen.P2OriginalSaving19RowCertificate

/-! Exactly the original G16 cell00, source rows 0..7. The raw source is
parsed by the existing pure decoder. The literal vertex/row bank is bound
to that parse inside Lean. LU witnesses are untrusted proposals checked
with the existing matrix-only lu_sound theorem. The G16 formulas and
simplexValid are the original definitions, with no G19 integral input.
The full G16 endpoint is unchanged and is not asserted in this file. -/
namespace ImbalancedChen.P2OriginalSaving16Cell00Numerics
open P2OriginalSaving16OriginalArchive
open P2OriginalSaving16JensenFloor (q96Floor)
open P2OriginalSaving19Archive (SourceJson)
open scoped BigOperators
namespace LU := P2OriginalSaving19RowCertificate

noncomputable section

def rawText : String := ''' + json.dumps(raw.decode('utf-8'), ensure_ascii=False) + '''

def literalVertices : Array (Array ℚ) := ''' + arr([arr(map(rat, row)) for row in data['vertices']]) + '''

def literalRows : Array SimplexRecord := #[
''' + ',\n'.join(records) + '''
]

def literalCell : CellRecord :=
  { (default : CellRecord) with
    cellId := 0
    dimension := 8
    physicalJacobian := 1
    vertices := literalVertices
    simplices := literalRows }

def parsedOriginal : Except String CellRecord := do
  decodeCell (← SourceJson.parse rawText)

def originalCell : CellRecord := parsedOriginal.toOption.getD default

def originalFields : Except String
    (Nat × Nat × Nat × Array (Array ℚ) × Array SimplexRecord) := do
  let c ← parsedOriginal
  return (c.cellId, c.dimension, c.physicalJacobian, c.vertices, c.simplices)

theorem original_fields_checked :
    originalFields = .ok (0, 8, 1, literalVertices, literalRows) := by
  have hc : (match originalFields with
      | .ok x => decide (x = (0, 8, 1, literalVertices, literalRows))
      | .error _ => false) = true := by
    decide +kernel
  cases hp : originalFields with
  | error message => simp [hp] at hc
  | ok x =>
      have hx : x = (0, 8, 1, literalVertices, literalRows) :=
        of_decide_eq_true (by simpa [hp] using hc)
      exact congrArg Except.ok hx

#check original_fields_checked

theorem original_fields :
    originalCell.cellId = 0 ∧ originalCell.dimension = 8 ∧
    originalCell.physicalJacobian = 1 ∧
    originalCell.vertices = literalVertices ∧ originalCell.simplices = literalRows := by
  have h := original_fields_checked
  cases hp : parsedOriginal with
  | error message => simp [originalFields, hp] at h
  | ok c =>
      simpa [originalFields, originalCell, hp, Except.toOption, Option.getD] using h

theorem original_parse_success : parsedOriginal = .ok originalCell := by
  have h := original_fields_checked
  cases hp : parsedOriginal with
  | error message => simp [originalFields, hp] at h
  | ok c => simp [originalCell, hp, Except.toOption, Option.getD]

def rowVertices (s : Fin 8) : Fin 9 → QPoint :=
  simplexVertices literalCell literalRows[s]

def certificate : Fin 8 → LU.Certificate := ![
''' + ',\n'.join(certificates) + '''
]

theorem original_lu_checked :
    ∀ s : Fin 8, LU.LUCheck (rowVertices s) (certificate s) := by
  decide +kernel

#check original_lu_checked

theorem original_volume_binding (s : Fin 8) :
    physicalVolumeQ (rowVertices s) = literalRows[s].physicalVolume := by
  have h := (LU.lu_sound (rowVertices s) (certificate s) (original_lu_checked s)).2
  have he : P2OriginalSaving19RowNumerics.edgeOf (rowVertices s) =
      (edgeMatrix (rowVertices s)).transpose := rfl
  rw [he, Matrix.det_transpose] at h
  have hc : (certificate s).geometry.physicalVolume = literalRows[s].physicalVolume := by
    fin_cases s <;> rfl
  rw [hc] at h
  exact h.symm

theorem literal_simplex_operations :
    ∀ s : Fin literalCell.simplices.size, simplexValid literalCell s := by
  change ∀ s : Fin 8, simplexValid literalCell s
  intro s
  unfold simplexValid
  change _ ∧ _ ∧ _ ∧ 0 < physicalVolumeQ (rowVertices s) ∧ _ ∧
    literalRows[s].physicalVolume = physicalVolumeQ (rowVertices s) ∧ _
  rw [original_volume_binding s]
  have hj : jensenQ (rowVertices s) =
      4 * literalRows[s].physicalVolume * (gapTotalQ (rowVertices s) / 9) /
        ∏ j : Fin 10, meansQ (rowVertices s) j := by
    rw [jensenQ, original_volume_binding s]
  erw [hj]
  fin_cases s <;> decide +kernel

#check literal_simplex_operations

theorem original_simplex_operations :
    ∀ s : Fin originalCell.simplices.size, simplexValid originalCell s := by
  have hv := original_fields.2.2.2.1
  have hs := original_fields.2.2.2.2
  simpa only [simplexValid, simplexVertices, point, hv, hs, literalCell] using
    literal_simplex_operations

theorem original_counts :
    originalCell.vertices.size = 16 ∧ originalCell.simplices.size = 8 := by
  rw [original_fields.2.2.2.1, original_fields.2.2.2.2]
  decide

theorem literal_floor_total :
    (∑ s : Fin 8, literalRows[s].jensenFloor) = 13236428172062120 := by
  decide +kernel

theorem original_q96_aggregate :
    (∑ s : Fin originalCell.simplices.size,
      q96Floor (jensenQ
        (simplexVertices originalCell originalCell.simplices[s]))) =
      13236428172062120 := by
  have hf (s : Fin originalCell.simplices.size) :
      q96Floor (jensenQ (simplexVertices originalCell originalCell.simplices[s])) =
        originalCell.simplices[s].jensenFloor :=
    (original_simplex_operations s).2.2.2.2.2.2.2.2.2.2.symm
  simp_rw [hf]
  simpa only [original_fields.2.2.2.2] using literal_floor_total

#print axioms original_fields_checked
#print axioms original_simplex_operations
#print axioms original_q96_aggregate
end
end ImbalancedChen.P2OriginalSaving16Cell00Numerics
'''
source = source.replace('namespace LU := P2OriginalSaving19RowCertificate\n', '')
source = source.replace('LU.', 'P2OriginalSaving19RowCertificate.')
embedded = source.split('def rawText : String := ', 1)[1].split('\n', 1)[0]
assert json.loads(embedded).encode('utf-8') == raw
raw_start = source.index('def rawText : String := ')
bank_start = source.index('def literalVertices :')
parse_start = source.index('def parsedOriginal :')
numeric_start = source.index('def rowVertices (')
transport_start = source.index('theorem original_simplex_operations :')
total_start = source.index('theorem literal_floor_total :')
aggregate_start = source.index('theorem original_q96_aggregate :')
prints_start = source.index('#print axioms original_fields_checked')
binding = '''import ImbalancedChen.P2OriginalSaving16Cell00Numerics

/-! SOURCE_ONLY / NOT ACCEPTED. This is the existing pure-JSON connection
to the parsed original cell. Bounded checks of the same source exhausted
12 GB and then 21 GB; no theorem in this file has been accepted. The
independently accepted literal arithmetic does not discharge this bridge. -/
namespace ImbalancedChen.P2OriginalSaving16Cell00ParsedBinding
open P2OriginalSaving16OriginalArchive
open P2OriginalSaving16Cell00Numerics
open P2OriginalSaving16JensenFloor (q96Floor)
open P2OriginalSaving19Archive (SourceJson)
open scoped BigOperators
noncomputable section

''' + source[raw_start:bank_start] + source[parse_start:numeric_start] + source[transport_start:total_start] + source[aggregate_start:prints_start] + '''
end
end ImbalancedChen.P2OriginalSaving16Cell00ParsedBinding
'''
literal_aggregate = '''theorem literal_counts :
    literalCell.vertices.size = 16 ∧ literalCell.simplices.size = 8 := by
  decide

theorem literal_q96_aggregate :
    (∑ s : Fin literalCell.simplices.size,
      q96Floor (jensenQ
        (simplexVertices literalCell literalCell.simplices[s]))) =
      13236428172062120 := by
  have hf (s : Fin literalCell.simplices.size) :
      q96Floor (jensenQ (simplexVertices literalCell literalCell.simplices[s])) =
        literalCell.simplices[s].jensenFloor :=
    (literal_simplex_operations s).2.2.2.2.2.2.2.2.2.2.symm
  simp_rw [hf]
  change (∑ s : Fin 8, literalRows[s].jensenFloor) = 13236428172062120
  exact literal_floor_total

#print axioms original_lu_checked
#print axioms original_volume_binding
#print axioms literal_simplex_operations
#print axioms literal_q96_aggregate
end
end ImbalancedChen.P2OriginalSaving16Cell00Numerics
'''
source = (source[:raw_start] + source[bank_start:parse_start] +
          source[numeric_start:transport_start] + source[total_start:aggregate_start] +
          literal_aggregate)
source = source.replace('The raw source is\nparsed by the existing pure decoder. The literal vertex/row bank is bound\nto that parse inside Lean.',
    'The literal vertex/row bank is\ncompared independently, field by field, with the frozen original witness.\nThe pure-JSON connection is retained separately as an unaccepted source\ncandidate; no parser identity is claimed here.')
(ROOT / 'src/ImbalancedChen/P2OriginalSaving16Cell00ParsedBinding.lean').write_bytes(binding.encode('utf-8'))
out = ROOT / 'src/ImbalancedChen/P2OriginalSaving16Cell00Numerics.lean'
out.write_bytes(source.encode('utf-8'))
(ROOT / 'evidence/cell00.witness.json').write_bytes(raw)
manifest = {
    'source_file': str(SOURCE), 'source_sha256': EXPECTED, 'source_bytes': len(raw),
    'cell_id': 0, 'original_row_ids': list(range(8)), 'vertices': 16,
    'original_floor_total': str(sum(int(r['jensen_floor_Q96']) for r in data['simplices'])),
    'full_g16_endpoint_unchanged': '1222997719565324892497827 / 2^96',
    'full_g16_rows': 39741, 'remaining_literal_numeric_rows': 39733,
    'remaining_archive_binding_rows': 39741,
    'generated_source_sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    'generator_is_untrusted': True,
    'normal_and_kernel_status': 'PENDING',
    'kernel_archive_binding': 'OPEN_RESOURCE_BLOCKED',
    'source_provenance': 'PENDING_INDEPENDENT_EXTERNAL_FIELD_AUDIT',
    'verified_archive_coverage': 0
}
(ROOT / 'evidence/INPUT_MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest), flush=True)
