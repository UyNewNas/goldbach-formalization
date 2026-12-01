import ImbalancedChen.P1OriginalFourthQ80Prefix64Table
import ImbalancedChen.P1OriginalFourthRowQ80PrefixLeaves

/-!
Row literals are checked against the corresponding contiguous archive slice.
Their four exact floors use the shared checked sparse derivative lookup.
-/
namespace ImbalancedChen.P1OriginalFourthQ80Prefix64

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthManifestSegments (archiveBlockBytes decode_archiveBlock)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow encodeRows decodeWireRows_encodeRows)
open P1OriginalFourthRowQ80Integer (rowMeshIndex)
open P1OriginalFourthRowQ80PrefixLeaves (packedRowUnitsInt)
open P1OriginalFourthQ80SparseLookup (rowUnitsInt_sparse_eq)
open P1OriginalFourthQ80Prefix64Table (requests requests_checked)

private def r48 : FourthWireRow :=
  ⟨![14848, 14336, 13824, 13312], ![15104, 14592, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q48 : packedRowUnitsInt r48 = 3369510998241502 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r48) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r48) hidx]
  decide +kernel

#print axioms q48

private def r49 : FourthWireRow :=
  ⟨![14848, 14336, 13824, 13568], ![15104, 14592, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q49 : packedRowUnitsInt r49 = 3578048107553351 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r49) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r49) hidx]
  decide +kernel

private def r50 : FourthWireRow :=
  ⟨![14848, 14336, 14080, 12800], ![15104, 14592, 14336, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q50 : packedRowUnitsInt r50 = 1135665398847062 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r50) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r50) hidx]
  decide +kernel

private def r51 : FourthWireRow :=
  ⟨![14848, 14336, 14080, 12928], ![15104, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q51 : packedRowUnitsInt r51 = 1527411458625143 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r51) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r51) hidx]
  decide +kernel

private def r52 : FourthWireRow :=
  ⟨![14848, 14336, 14080, 13056], ![15104, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q52 : packedRowUnitsInt r52 = 3110279169757868 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r52) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r52) hidx]
  decide +kernel

private def r53 : FourthWireRow :=
  ⟨![14848, 14336, 14080, 13312], ![15104, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q53 : packedRowUnitsInt r53 = 3408509727292396 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r53) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r53) hidx]
  decide +kernel

private def r54 : FourthWireRow :=
  ⟨![14848, 14336, 14080, 13568], ![15104, 14592, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q54 : packedRowUnitsInt r54 = 3525995564703096 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r54) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r54) hidx]
  decide +kernel

private def r55 : FourthWireRow :=
  ⟨![14848, 14336, 14080, 13824], ![15104, 14592, 14336, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q55 : packedRowUnitsInt r55 = 3381778831495847 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r55) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r55) hidx]
  decide +kernel

private def r56 : FourthWireRow :=
  ⟨![14848, 14592, 13184, 12800], ![15104, 14848, 13312, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q56 : packedRowUnitsInt r56 = 237846909128519 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r56) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r56) hidx]
  decide +kernel

private def r57 : FourthWireRow :=
  ⟨![14848, 14592, 13184, 13056], ![15104, 14848, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q57 : packedRowUnitsInt r57 = 627587140838489 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r57) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r57) hidx]
  decide +kernel

private def r58 : FourthWireRow :=
  ⟨![14848, 14592, 13312, 12800], ![15104, 14848, 13568, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q58 : packedRowUnitsInt r58 = 426114038272028 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r58) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r58) hidx]
  decide +kernel

private def r59 : FourthWireRow :=
  ⟨![14848, 14592, 13312, 12928], ![15104, 14848, 13568, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q59 : packedRowUnitsInt r59 = 379675492113552 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r59) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r59) hidx]
  decide +kernel

private def r60 : FourthWireRow :=
  ⟨![14848, 14592, 13312, 13056], ![15104, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q60 : packedRowUnitsInt r60 = 2754807896036893 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r60) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r60) hidx]
  decide +kernel

private def r61 : FourthWireRow :=
  ⟨![14848, 14592, 13568, 12800], ![15104, 14848, 13824, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q61 : packedRowUnitsInt r61 = 603909195588699 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r61) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r61) hidx]
  decide +kernel

private def r62 : FourthWireRow :=
  ⟨![14848, 14592, 13568, 12928], ![15104, 14848, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q62 : packedRowUnitsInt r62 = 1294062877781469 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r62) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r62) hidx]
  decide +kernel

private def r63 : FourthWireRow :=
  ⟨![14848, 14592, 13568, 13056], ![15104, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q63 : packedRowUnitsInt r63 = 2941770037424225 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r63) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r63) hidx]
  decide +kernel

#print axioms q63

private def archivedRows : List FourthWireRow := [r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 48 16 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 48).take 16 := by
  have h := decode_archiveBlock 48 16
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block48_units :
    (((originalFourthWireRows.drop 48).take 16).map packedRowUnitsInt).sum = 32302972843700139 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80Prefix64
