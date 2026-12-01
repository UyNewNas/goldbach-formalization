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

private def r32 : FourthWireRow :=
  ⟨![14848, 14080, 13568, 13312], ![15360, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q32 : packedRowUnitsInt r32 = 3145923190744520 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r32) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r32) hidx]
  decide +kernel

#print axioms q32

private def r33 : FourthWireRow :=
  ⟨![14848, 14080, 13568, 13440], ![15360, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q33 : packedRowUnitsInt r33 = 3328127336448773 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r33) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r33) hidx]
  decide +kernel

private def r34 : FourthWireRow :=
  ⟨![14848, 14080, 13824, 12928], ![15104, 14336, 14080, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q34 : packedRowUnitsInt r34 = 941978274959940 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r34) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r34) hidx]
  decide +kernel

private def r35 : FourthWireRow :=
  ⟨![14848, 14080, 13824, 13056], ![15104, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q35 : packedRowUnitsInt r35 = 2782567186993671 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r35) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r35) hidx]
  decide +kernel

private def r36 : FourthWireRow :=
  ⟨![14848, 14080, 13824, 13312], ![15360, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q36 : packedRowUnitsInt r36 = 3405898215432740 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r36) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r36) hidx]
  decide +kernel

private def r37 : FourthWireRow :=
  ⟨![14848, 14080, 13824, 13440], ![15360, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q37 : packedRowUnitsInt r37 = 3584216447369148 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r37) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r37) hidx]
  decide +kernel

private def r38 : FourthWireRow :=
  ⟨![14848, 14080, 13824, 13568], ![15360, 14336, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q38 : packedRowUnitsInt r38 = 3726010170680616 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r38) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r38) hidx]
  decide +kernel

private def r39 : FourthWireRow :=
  ⟨![14848, 14080, 13824, 13696], ![15360, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q39 : packedRowUnitsInt r39 = 3822705271225705 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r39) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r39) hidx]
  decide +kernel

private def r40 : FourthWireRow :=
  ⟨![14848, 14336, 13312, 13056], ![15104, 14592, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q40 : packedRowUnitsInt r40 = 2009454919451999 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r40) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r40) hidx]
  decide +kernel

private def r41 : FourthWireRow :=
  ⟨![14848, 14336, 13312, 13184], ![15104, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q41 : packedRowUnitsInt r41 = 2735703566516266 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r41) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r41) hidx]
  decide +kernel

private def r42 : FourthWireRow :=
  ⟨![14848, 14336, 13568, 12800], ![15104, 14592, 13824, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q42 : packedRowUnitsInt r42 = 1098364280137975 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r42) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r42) hidx]
  decide +kernel

private def r43 : FourthWireRow :=
  ⟨![14848, 14336, 13568, 13312], ![15360, 14592, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q43 : packedRowUnitsInt r43 = 3342988129325555 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r43) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r43) hidx]
  decide +kernel

private def r44 : FourthWireRow :=
  ⟨![14848, 14336, 13568, 13440], ![15360, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q44 : packedRowUnitsInt r44 = 3512340985909728 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r44) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r44) hidx]
  decide +kernel

private def r45 : FourthWireRow :=
  ⟨![14848, 14336, 13824, 12800], ![15104, 14592, 14080, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q45 : packedRowUnitsInt r45 = 809987662060331 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r45) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r45) hidx]
  decide +kernel

private def r46 : FourthWireRow :=
  ⟨![14848, 14336, 13824, 12928], ![15104, 14592, 14080, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q46 : packedRowUnitsInt r46 = 1174824157368379 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r46) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r46) hidx]
  decide +kernel

private def r47 : FourthWireRow :=
  ⟨![14848, 14336, 13824, 13056], ![15104, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q47 : packedRowUnitsInt r47 = 3012890919975657 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r47) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r47) hidx]
  decide +kernel

#print axioms q47

private def archivedRows : List FourthWireRow := [r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 32 16 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 32).take 16 := by
  have h := decode_archiveBlock 32 16
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block32_units :
    (((originalFourthWireRows.drop 32).take 16).map packedRowUnitsInt).sum = 42433980714601003 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80Prefix64
