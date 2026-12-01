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

private def r16 : FourthWireRow :=
  ⟨![14592, 14336, 13568, 13312], ![14848, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q16 : packedRowUnitsInt r16 = 2463593742586091 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r16) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r16) hidx]
  decide +kernel

#print axioms q16

private def r17 : FourthWireRow :=
  ⟨![14592, 14336, 13824, 12928], ![14848, 14592, 14080, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q17 : packedRowUnitsInt r17 = 777504602176348 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r17) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r17) hidx]
  decide +kernel

private def r18 : FourthWireRow :=
  ⟨![14592, 14336, 13824, 13056], ![14848, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q18 : packedRowUnitsInt r18 = 2490187193966908 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r18) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r18) hidx]
  decide +kernel

private def r19 : FourthWireRow :=
  ⟨![14592, 14336, 13824, 13312], ![14848, 14592, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q19 : packedRowUnitsInt r19 = 2733784840880565 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r19) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r19) hidx]
  decide +kernel

private def r20 : FourthWireRow :=
  ⟨![14592, 14336, 13824, 13568], ![14848, 14592, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q20 : packedRowUnitsInt r20 = 2819440022883592 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r20) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r20) hidx]
  decide +kernel

private def r21 : FourthWireRow :=
  ⟨![14592, 14336, 14080, 13312], ![14848, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q21 : packedRowUnitsInt r21 = 2953803854956765 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r21) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r21) hidx]
  decide +kernel

private def r22 : FourthWireRow :=
  ⟨![14592, 14336, 14080, 13568], ![14848, 14592, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q22 : packedRowUnitsInt r22 = 3007737287599718 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r22) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r22) hidx]
  decide +kernel

private def r23 : FourthWireRow :=
  ⟨![14592, 14336, 14080, 13824], ![14848, 14592, 14336, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q23 : packedRowUnitsInt r23 = 2802732059187439 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r23) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r23) hidx]
  decide +kernel

private def r24 : FourthWireRow :=
  ⟨![14848, 13824, 13568, 13056], ![15104, 14080, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q24 : packedRowUnitsInt r24 = 625082982461875 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r24) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r24) hidx]
  decide +kernel

private def r25 : FourthWireRow :=
  ⟨![14848, 13824, 13568, 13184], ![15104, 14080, 13824, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q25 : packedRowUnitsInt r25 = 610732781412484 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r25) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r25) hidx]
  decide +kernel

private def r26 : FourthWireRow :=
  ⟨![14848, 13824, 13568, 13312], ![15360, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q26 : packedRowUnitsInt r26 = 2846814581801734 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r26) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r26) hidx]
  decide +kernel

private def r27 : FourthWireRow :=
  ⟨![14848, 13824, 13568, 13440], ![15360, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q27 : packedRowUnitsInt r27 = 3021979576200453 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r27) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r27) hidx]
  decide +kernel

private def r28 : FourthWireRow :=
  ⟨![14848, 14080, 13440, 13056], ![15104, 14336, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q28 : packedRowUnitsInt r28 = 777125959786815 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r28) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r28) hidx]
  decide +kernel

private def r29 : FourthWireRow :=
  ⟨![14848, 14080, 13568, 12928], ![15104, 14336, 13824, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q29 : packedRowUnitsInt r29 = 534316144005847 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r29) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r29) hidx]
  decide +kernel

private def r30 : FourthWireRow :=
  ⟨![14848, 14080, 13568, 13056], ![15104, 14336, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q30 : packedRowUnitsInt r30 = 872552171637524 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r30) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r30) hidx]
  decide +kernel

private def r31 : FourthWireRow :=
  ⟨![14848, 14080, 13568, 13184], ![15104, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q31 : packedRowUnitsInt r31 = 1400925395586246 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r31) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r31) hidx]
  decide +kernel

#print axioms q31

private def archivedRows : List FourthWireRow := [r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 16 16 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 16).take 16 := by
  have h := decode_archiveBlock 16 16
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block16_units :
    (((originalFourthWireRows.drop 16).take 16).map packedRowUnitsInt).sum = 30738313197130404 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80Prefix64
