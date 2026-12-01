import ImbalancedChen.P1OriginalFourthQ80SparseLookup
import ImbalancedChen.P1OriginalFourthRowQ80PrefixLeaves
import ImbalancedChen.P1OriginalFourthManifestSegments
import ImbalancedChen.P1OriginalFourthQ80PairedCorners

/-!
The checked sparse lookup is reused by all rows in this byte-bound block.
-/
namespace ImbalancedChen.P1OriginalFourthQ80PrefixBlocks

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthManifestSegments (archiveBlockBytes decode_archiveBlock)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow encodeRows decodeWireRows_encodeRows)
open P1OriginalFourthRowQ80Integer (rowMeshIndex)
open P1OriginalFourthRowQ80PrefixLeaves (packedRowUnitsInt)
open P1OriginalFourthQ80SparseLookup (checkSparse rowUnitsInt_sparse_eq sparseLookup)
open P1OriginalFourthQ80PairedCorners (rowUnitsIntPaired_eq)

private def requests : List (ℕ × ℕ) := [
  (0, 1208925819614629174706176), (5760, 134460522813820485830084), (5888, 126921769468557635924236), (6016, 119721649177575942866132),
  (6100, 115175060009842315455101), (6144, 112848685607236742176147), (6274, 106191892956583638214137), (6335, 103177593426436160884815),
  (6448, 97773285344604995574557), (6526, 94175980162614881268149), (6575, 91970587408858055194510), (6622, 89894103952538821340691),
  (6717, 85811352173798663643696), (6783, 83063436927754954106011), (6810, 81959875964106992604859), (6907, 78092268502805719963493),
  (6991, 74863530813634185267649), (7025, 73587896313341842207656), (7039, 73067809369857099272515), (7112, 70404338799567331430376),
  (7184, 67855890530303888325343), (7199, 67334651319285731931726), (7231, 66233729711394711721652), (7240, 65926795393673010955170),
  (7251, 65553256249873065498913), (7273, 64811448950277285294879), (7313, 63480606297815861950419), (7315, 63414667204778638892737),
  (7375, 61462978180454868124612), (7419, 60064036464111070798476), (7440, 59405895871652457633926), (7455, 58939543466738065480215),
  (7461, 58753874058424239757673), (7463, 58692094722326023687220), (7469, 58507087737235633217753), (7482, 58107939757197209373911),
  (7503, 57468061899719340970369), (7512, 57195674888462612504557), (7515, 57105124740957753283321), (7524, 56834209615152667265091),
  (7545, 56206352228524875193271), (7554, 55939098103882874447142), (7567, 55554993564166540727620), (7585, 55026908325259924941724),
  (7607, 54387362405098883155438), (7617, 54098793491380869386296), (7649, 53184288772705273229963), (7675, 52451202894759498697931),
  (7691, 52004480439537162722409), (7717, 51285679384537322940286), (7733, 50847703300065893202379), (7758, 50169985002566476949716),
  (7760, 50116115067874877974654), (7781, 49553577315722383123236), (7795, 49181684330091386925237), (7802, 48996674349803692231816),
  (7837, 48080947916171009380618), (7858, 47538933551810014977503), (7879, 47002451349198054706025), (7881, 46951645325340557761537),
  (7900, 46471473723391429888348), (7921, 45945973259906796498740), (7923, 45896210259907509239923), (7942, 45425922713422705253308),
  (7966, 44838217872208622112063), (7976, 44595421737605609768999), (7984, 44402063228271873813924), (7987, 44329754753798482521988),
  (8025, 43423298930362304030105), (8067, 42441677373368872587721), (8087, 41981653488216006411494), (8109, 41481116250597534503981),
  (8129, 41031048258371141936901), (8171, 40101198879717338494515) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1472 : FourthWireRow := ⟨![20480, 20224, 20096, 19712], ![20736, 20480, 20224, 19968], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1472 : packedRowUnitsInt r1472 = 4586331742650634 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1472) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1472) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1472)]
  decide +kernel

private def r1473 : FourthWireRow := ⟨![20480, 20288, 19968, 18944], ![20736, 20352, 20096, 19456], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1473 : packedRowUnitsInt r1473 = 1205397152922321 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1473) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1473) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1473)]
  decide +kernel

private def r1474 : FourthWireRow := ⟨![20480, 20352, 19840, 19456], ![20736, 20480, 19968, 19712], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1474 : packedRowUnitsInt r1474 = 1264627825214700 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1474) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1474) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1474)]
  decide +kernel

private def r1475 : FourthWireRow := ⟨![20480, 20352, 19968, 18688], ![20736, 20480, 20096, 18944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1475 : packedRowUnitsInt r1475 = 1400692785344562 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1475) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1475) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1475)]
  decide +kernel

private def r1476 : FourthWireRow := ⟨![20480, 20352, 19968, 18944], ![20736, 20480, 20224, 19200], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1476 : packedRowUnitsInt r1476 = 4388301596011530 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1476) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1476) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1476)]
  decide +kernel

private def r1477 : FourthWireRow := ⟨![20480, 20352, 19968, 19200], ![20736, 20480, 20224, 19456], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1477 : packedRowUnitsInt r1477 = 4607201671395668 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1477) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1477) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1477)]
  decide +kernel

private def r1478 : FourthWireRow := ⟨![20480, 20352, 19968, 19456], ![20736, 20480, 20224, 19712], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1478 : packedRowUnitsInt r1478 = 4589236580308795 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1478) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1478) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1478)]
  decide +kernel

private def r1479 : FourthWireRow := ⟨![20480, 20352, 20096, 18432], ![20736, 20480, 20224, 18944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1479 : packedRowUnitsInt r1479 = 3717146932815814 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1479) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1479) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1479)]
  decide +kernel

private def r1480 : FourthWireRow := ⟨![20736, 13056, 12800, 12544], ![20992, 13312, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1480 : packedRowUnitsInt r1480 = 2313785600299945 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1480) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1480) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1480)]
  decide +kernel

private def r1481 : FourthWireRow := ⟨![20736, 13312, 12800, 12544], ![20992, 13568, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1481 : packedRowUnitsInt r1481 = 4697195319167925 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1481) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1481) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1481)]
  decide +kernel

private def r1482 : FourthWireRow := ⟨![20736, 13568, 12800, 12544], ![20992, 13824, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1482 : packedRowUnitsInt r1482 = 4734894923465703 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1482) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1482) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1482)]
  decide +kernel

private def r1483 : FourthWireRow := ⟨![20736, 13568, 13312, 12416], ![20992, 13824, 13568, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1483 : packedRowUnitsInt r1483 = 1168109892854236 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1483) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1483) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1483)]
  decide +kernel

private def r1484 : FourthWireRow := ⟨![20736, 13568, 13312, 12544], ![20992, 13824, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1484 : packedRowUnitsInt r1484 = 2653441800118802 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1484) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1484) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1484)]
  decide +kernel

private def r1485 : FourthWireRow := ⟨![20736, 13824, 12800, 12544], ![20992, 14336, 13312, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1485 : packedRowUnitsInt r1485 = 4424308309090012 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1485) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1485) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1485)]
  decide +kernel

private def r1486 : FourthWireRow := ⟨![20736, 13824, 12800, 12672], ![20992, 14336, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1486 : packedRowUnitsInt r1486 = 2602373129570389 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1486) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1486) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1486)]
  decide +kernel

private def r1487 : FourthWireRow := ⟨![20736, 13824, 13056, 12416], ![20992, 14336, 13312, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1487 : packedRowUnitsInt r1487 = 2097537704197971 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1487) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1487) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1487)]
  decide +kernel

private def r1488 : FourthWireRow := ⟨![20736, 13824, 13056, 12672], ![20992, 14336, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1488 : packedRowUnitsInt r1488 = 2575806864976068 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1488) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1488) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1488)]
  decide +kernel

private def r1489 : FourthWireRow := ⟨![20736, 13824, 13312, 12416], ![20992, 14080, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1489 : packedRowUnitsInt r1489 = 2137357122930443 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1489) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1489) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1489)]
  decide +kernel

private def r1490 : FourthWireRow := ⟨![20736, 13824, 13312, 12544], ![20992, 14080, 13824, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1490 : packedRowUnitsInt r1490 = 2322632117341671 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1490) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1490) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1490)]
  decide +kernel

private def r1491 : FourthWireRow := ⟨![20736, 13824, 13312, 12672], ![20992, 14080, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1491 : packedRowUnitsInt r1491 = 2473325044638585 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1491) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1491) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1491)]
  decide +kernel

private def r1492 : FourthWireRow := ⟨![20736, 13824, 13312, 12800], ![20992, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1492 : packedRowUnitsInt r1492 = 4407307214197075 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1492) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1492) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1492)]
  decide +kernel

private def r1493 : FourthWireRow := ⟨![20736, 13824, 13312, 12928], ![20992, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1493 : packedRowUnitsInt r1493 = 4461392053493108 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1493) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1493) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1493)]
  decide +kernel

private def r1494 : FourthWireRow := ⟨![20736, 13824, 13312, 13056], ![20992, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1494 : packedRowUnitsInt r1494 = 4445801347972373 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1494) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1494) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1494)]
  decide +kernel

private def r1495 : FourthWireRow := ⟨![20736, 13824, 13312, 13184], ![20992, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1495 : packedRowUnitsInt r1495 = 4319909324287567 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1495) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1495) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1495)]
  decide +kernel

private def r1496 : FourthWireRow := ⟨![20736, 13824, 13568, 13312], ![20992, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1496 : packedRowUnitsInt r1496 = 2158783150820636 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1496) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1496) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1496)]
  decide +kernel

private def r1497 : FourthWireRow := ⟨![20736, 14080, 12800, 12416], ![20992, 14336, 13056, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1497 : packedRowUnitsInt r1497 = 1027933827548472 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1497) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1497) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1497)]
  decide +kernel

private def r1498 : FourthWireRow := ⟨![20736, 14080, 13312, 12416], ![20992, 14336, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1498 : packedRowUnitsInt r1498 = 1861050054532394 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1498) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1498) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1498)]
  decide +kernel

private def r1499 : FourthWireRow := ⟨![20736, 14080, 13312, 12544], ![20992, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1499 : packedRowUnitsInt r1499 = 3650890162514790 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1499) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1499) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1499)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1472, r1473, r1474, r1475, r1476, r1477, r1478, r1479, r1480, r1481, r1482, r1483, r1484, r1485, r1486, r1487, r1488, r1489, r1490, r1491, r1492, r1493, r1494, r1495, r1496, r1497, r1498, r1499]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1472 28 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1472).take 28 := by
  have h := decode_archiveBlock 1472 28
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1472_1500 :
    (((originalFourthWireRows.drop 1472).take 28).map packedRowUnitsInt).sum = 86292771250682189 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1472, q1473, q1474, q1475, q1476, q1477, q1478, q1479, q1480, q1481, q1482, q1483, q1484, q1485, q1486, q1487, q1488, q1489, q1490, q1491, q1492, q1493, q1494, q1495, q1496, q1497, q1498, q1499]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
