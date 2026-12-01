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
  (0, 1208925819614629174706176), (5810, 131474639771111151676770), (5948, 123505260595673913896567), (6085, 115976758648401566173385),
  (6149, 112586696718936612816184), (6223, 108765243878673304406483), (6229, 108459958579486593744339), (6333, 103275334480486327267024),
  (6385, 100757818026286151948293), (6453, 97539461211471385872916), (6456, 97399380248283833277406), (6515, 94676810096717513935044),
  (6517, 94585592730990339512014), (6564, 92462054451688488049887), (6575, 91970587408858055194510), (6586, 91481206006275221659548),
  (6595, 91082350215483384034304), (6626, 89719125373059657951214), (6656, 88415442776377413124320), (6676, 87554768940992138301794),
  (6677, 87511911882719919164184), (6687, 87084264076153423577550), (6697, 86658291040548877304078), (6701, 86488369802871680370534),
  (6702, 86445931223649214098922), (6707, 86233988495361412433733), (6708, 86191649953425262719121), (6718, 85769180020079242232175),
  (6743, 84720265183235388209778), (6748, 84511722557096634791586), (6759, 84054379047269381572482), (6787, 82899196636651239278252),
  (6788, 82858177388678001900891), (6800, 82367218313091321438847), (6820, 81554156678197044865319), (6831, 81109735190528939522876),
  (6841, 80707410957952862025976), (6844, 80587027891833233997385), (6861, 79907589464313875782599), (6864, 79788169797240789223388),
  (6890, 78759223415638559498787), (6892, 78680519937258207261316), (6900, 78366341583283314353311), (6902, 78287955724255831201440),
  (6905, 78170495852627524769934), (6910, 77975046245012153917723), (6918, 77663149562318748389550), (6923, 77468727538963541571870),
  (6925, 77391069169450602079709), (6933, 77081065981302510611925), (6964, 75889296169822486350453), (6966, 75812924218405315040038),
  (6988, 74976945135326342134263), (7005, 74336107452711244722494), (7006, 74298550366034736674795), (7015, 73961231253854694394077),
  (7046, 72808892592592377333325), (7062, 72219894695340663996802), (7064, 72146544460750184109690), (7070, 71926859029264001920752),
  (7072, 71853752208190129204084), (7077, 71671250990349959288872), (7087, 71307386236542030118021), (7091, 71162264398773063349385),
  (7107, 70584194233235305814045), (7127, 69867027156530303890511), (7128, 69831326419333451992682), (7133, 69653047414618225058079),
  (7143, 69297611322307613053266), (7148, 69120453305466132958851), (7153, 68943668023206861935192), (7158, 68767255012710251542013),
  (7163, 68591213811875657079223), (7168, 68415543959319955961856), (7184, 67855890530303888325343), (7189, 67681775318352966933298),
  (7210, 66954515159711832639436), (7224, 66473274190907742170774), (7230, 66267906505146186383686), (7231, 66233729711394711721652),
  (7236, 66063064756804479713033), (7272, 64845015398283299389390), (7273, 64811448950277285294879), (7280, 64576888356475705632395),
  (7283, 64476578910939708393081), (7294, 64109887180785090071838), (7312, 63513597312593430665641), (7313, 63480606297815861950419),
  (7315, 63414667204778638892737), (7322, 63184330843147664169017), (7325, 63085829555360617175145), (7353, 62172665229921171982929),
  (7355, 62107865313783667423737), (7357, 62043122063272738624972), (7361, 61913805447946962205529), (7363, 61849232027582840826139),
  (7367, 61720254822706459912684), (7373, 61527212689293883275776), (7375, 61462978180454868124612), (7382, 61238601276801850704101),
  (7388, 61046827106105796417102), (7398, 60728327303584477624751), (7402, 60601320076464482053764), (7419, 60064036464111070798476),
  (7430, 59718531114297150235107), (7437, 59499540605389490462918), (7440, 59405895871652457633926), (7442, 59343535428533818856021),
  (7445, 59250098765195325906113), (7467, 58568701588622535723832), (7469, 58507087737235633217753), (7472, 58414770278919089629891),
  (7474, 58353294146733645958100), (7490, 57863464305302219945652), (7499, 57589477897990208869964), (7503, 57468061899719340970369),
  (7506, 57377143378290550278734), (7510, 57256109815591354176412), (7513, 57165477876849149389993), (7522, 56894317734784828793446),
  (7524, 56834209615152667265091), (7531, 56624259229039843833653), (7533, 56564395590622528144973), (7536, 56474701855975817075050),
  (7537, 56444831057388640896313), (7545, 56206352228524875193271), (7554, 55939098103882874447142), (7555, 55909470720960179881387),
  (7556, 55879856829998023902611), (7560, 55761536120360587396745), (7563, 55672937093564544552847), (7566, 55584459259195459811365),
  (7578, 55231758085931294989111), (7585, 55026908325259924941724), (7586, 54997697676781078864992), (7587, 54968500419336276044280),
  (7595, 54735404048406696494355), (7607, 54387362405098883155438), (7616, 54127590520034786501097), (7638, 53497121185002393606480),
  (7639, 53468615819347547991180), (7648, 53212662075242442168498), (7649, 53184288772705273229963), (7659, 52901280607351029547626),
  (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7675, 52451202894759498697931), (7680, 52311242306580915984101),
  (7691, 52004480439537162722409), (7702, 51699298361038515353938), (7712, 51423227487504155493032), (7717, 51285679384537322940286),
  (7722, 51148455650912512339586), (7723, 51121049794251700164039), (7733, 50847703300065893202379), (7739, 50684316004210444204966),
  (7754, 50277879070274735391099), (7758, 50169985002566476949716), (7760, 50116115067874877974654), (7764, 50008529273740986936835),
  (7766, 49954813365112330714433), (7775, 49713726171009053092788), (7781, 49553577315722383123236), (7785, 49447066998191251182373),
  (7787, 49393888441881629818270), (7799, 49075888000966833232493), (7806, 48891234119815547374353), (7819, 48549955841596415293708),
  (7830, 48262853532718932553388), (7840, 48003177538774790106708), (7841, 47977279280602309844534), (7851, 47718988954803307240993),
  (7869, 47257230864035714321893), (7876, 47078754007421785777042), (7881, 46951645325340557761537), (7902, 46421190512493211614386),
  (7910, 46220553990583053960174), (7915, 46095558947165155116476), (7926, 45821658394030207618790), (7942, 45425922713422705253308),
  (7944, 45376677338305370465087), (7952, 45180187238098190003202), (7955, 45106705945103781862159), (7966, 44838217872208622112063),
  (7968, 44789560922252016261028), (7976, 44595421737605609768999), (7979, 44522820890560400812273), (7984, 44402063228271873813924),
  (8025, 43423298930362304030105), (8064, 42511092299684281623817), (8067, 42441677373368872587721), (8087, 41981653488216006411494),
  (8109, 41481116250597534503981), (8151, 40541408632440187575255), (8171, 40101198879717338494515), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1408 : FourthWireRow := ⟨![20224, 14592, 13312, 12800], ![20480, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1408 : packedRowUnitsInt r1408 = 1223939649532645 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1408) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1408) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1408)]
  decide +kernel

private def r1409 : FourthWireRow := ⟨![20224, 14592, 13824, 12288], ![20480, 14848, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1409 : packedRowUnitsInt r1409 = 813512580285033 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1409) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1409) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1409)]
  decide +kernel

private def r1410 : FourthWireRow := ⟨![20224, 14848, 12800, 12416], ![20480, 15360, 13056, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1410 : packedRowUnitsInt r1410 = 1317281472629756 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1410) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1410) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1410)]
  decide +kernel

private def r1411 : FourthWireRow := ⟨![20224, 14848, 13056, 12544], ![20480, 15104, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1411 : packedRowUnitsInt r1411 = 1204260954846095 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1411) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1411) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1411)]
  decide +kernel

private def r1412 : FourthWireRow := ⟨![20224, 14848, 13312, 12288], ![20480, 15104, 13568, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1412 : packedRowUnitsInt r1412 = 969464887480551 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1412) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1412) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1412)]
  decide +kernel

private def r1413 : FourthWireRow := ⟨![20224, 15104, 13056, 12288], ![20480, 15360, 13312, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1413 : packedRowUnitsInt r1413 = 847539418222820 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1413) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1413) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1413)]
  decide +kernel

private def r1414 : FourthWireRow := ⟨![20480, 13056, 12928, 12544], ![20736, 13312, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1414 : packedRowUnitsInt r1414 = 1222358571844663 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1414) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1414) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1414)]
  decide +kernel

private def r1415 : FourthWireRow := ⟨![20480, 13312, 12800, 12544], ![20736, 13568, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1415 : packedRowUnitsInt r1415 = 4800442692496315 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1415) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1415) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1415)]
  decide +kernel

private def r1416 : FourthWireRow := ⟨![20480, 13312, 13056, 12800], ![20992, 13824, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1416 : packedRowUnitsInt r1416 = 6330900844671926 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1416) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1416) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1416)]
  decide +kernel

private def r1417 : FourthWireRow := ⟨![20480, 13312, 13056, 12928], ![20992, 13568, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1417 : packedRowUnitsInt r1417 = 3701548205382197 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1417) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1417) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1417)]
  decide +kernel

private def r1418 : FourthWireRow := ⟨![20480, 13568, 12800, 12544], ![20736, 13824, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1418 : packedRowUnitsInt r1418 = 4839283934961047 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1418) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1418) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1418)]
  decide +kernel

private def r1419 : FourthWireRow := ⟨![20480, 13568, 13056, 12928], ![20992, 13824, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1419 : packedRowUnitsInt r1419 = 3635593211415061 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1419) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1419) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1419)]
  decide +kernel

private def r1420 : FourthWireRow := ⟨![20480, 13568, 13312, 12544], ![20736, 13824, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1420 : packedRowUnitsInt r1420 = 2705918092978759 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1420) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1420) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1420)]
  decide +kernel

private def r1421 : FourthWireRow := ⟨![20480, 13568, 13312, 12800], ![20992, 13824, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1421 : packedRowUnitsInt r1421 = 3283494594384626 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1421) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1421) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1421)]
  decide +kernel

private def r1422 : FourthWireRow := ⟨![20480, 13568, 13312, 12928], ![20992, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1422 : packedRowUnitsInt r1422 = 3518022016269270 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1422) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1422) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1422)]
  decide +kernel

private def r1423 : FourthWireRow := ⟨![20480, 13568, 13312, 13056], ![20992, 13824, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1423 : packedRowUnitsInt r1423 = 3673331540611937 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1423) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1423) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1423)]
  decide +kernel

private def r1424 : FourthWireRow := ⟨![20480, 13568, 13312, 13184], ![20992, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1424 : packedRowUnitsInt r1424 = 3802012269382936 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1424) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1424) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1424)]
  decide +kernel

private def r1425 : FourthWireRow := ⟨![20480, 13824, 12800, 12544], ![20736, 14336, 13312, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1425 : packedRowUnitsInt r1425 = 4537314675802482 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1425) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1425) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1425)]
  decide +kernel

private def r1426 : FourthWireRow := ⟨![20480, 13824, 12800, 12672], ![20736, 14336, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1426 : packedRowUnitsInt r1426 = 2667831500516682 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1426) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1426) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1426)]
  decide +kernel

private def r1427 : FourthWireRow := ⟨![20480, 13824, 13056, 12672], ![20736, 14336, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1427 : packedRowUnitsInt r1427 = 2645645109600953 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1427) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1427) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1427)]
  decide +kernel

private def r1428 : FourthWireRow := ⟨![20480, 13824, 13056, 12800], ![20992, 14080, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1428 : packedRowUnitsInt r1428 = 3091530372424619 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1428) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1428) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1428)]
  decide +kernel

private def r1429 : FourthWireRow := ⟨![20480, 13824, 13056, 12928], ![20992, 14080, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1429 : packedRowUnitsInt r1429 = 3306975981768078 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1429) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1429) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1429)]
  decide +kernel

private def r1430 : FourthWireRow := ⟨![20480, 13824, 13312, 12544], ![20736, 14080, 13824, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1430 : packedRowUnitsInt r1430 = 2384067364841332 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1430) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1430) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1430)]
  decide +kernel

private def r1431 : FourthWireRow := ⟨![20480, 13824, 13312, 12672], ![20736, 14080, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1431 : packedRowUnitsInt r1431 = 2547973243251016 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1431) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1431) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1431)]
  decide +kernel

private def r1432 : FourthWireRow := ⟨![20480, 13824, 13312, 12800], ![20736, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1432 : packedRowUnitsInt r1432 = 2585793210323707 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1432) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1432) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1432)]
  decide +kernel

private def r1433 : FourthWireRow := ⟨![20480, 13824, 13312, 12928], ![20736, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1433 : packedRowUnitsInt r1433 = 2665800261258572 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1433) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1433) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1433)]
  decide +kernel

private def r1434 : FourthWireRow := ⟨![20480, 13824, 13312, 13056], ![20736, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1434 : packedRowUnitsInt r1434 = 4738694407743141 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1434) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1434) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1434)]
  decide +kernel

private def r1435 : FourthWireRow := ⟨![20480, 13824, 13312, 13184], ![20736, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1435 : packedRowUnitsInt r1435 = 4673880130325834 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1435) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1435) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1435)]
  decide +kernel

private def r1436 : FourthWireRow := ⟨![20480, 13824, 13568, 12416], ![20736, 14080, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1436 : packedRowUnitsInt r1436 = 1137388521347544 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1436) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1436) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1436)]
  decide +kernel

private def r1437 : FourthWireRow := ⟨![20480, 13824, 13568, 12800], ![20736, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1437 : packedRowUnitsInt r1437 = 2256325737785456 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1437) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1437) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1437)]
  decide +kernel

private def r1438 : FourthWireRow := ⟨![20480, 13824, 13568, 12928], ![20736, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1438 : packedRowUnitsInt r1438 = 2281811670310796 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1438) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1438) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1438)]
  decide +kernel

private def r1439 : FourthWireRow := ⟨![20480, 13824, 13568, 13312], ![20736, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1439 : packedRowUnitsInt r1439 = 2390374820083055 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1439) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1439) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1439)]
  decide +kernel

private def r1440 : FourthWireRow := ⟨![20480, 14080, 13056, 12800], ![20992, 14336, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1440 : packedRowUnitsInt r1440 = 2655006373173725 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1440) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1440) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1440)]
  decide +kernel

private def r1441 : FourthWireRow := ⟨![20480, 14080, 13056, 12928], ![20992, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1441 : packedRowUnitsInt r1441 = 2745883419240825 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1441) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1441) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1441)]
  decide +kernel

private def r1442 : FourthWireRow := ⟨![20480, 14080, 13312, 12416], ![20736, 14336, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1442 : packedRowUnitsInt r1442 = 1920870056393494 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1442) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1442) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1442)]
  decide +kernel

private def r1443 : FourthWireRow := ⟨![20480, 14080, 13312, 12544], ![20736, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1443 : packedRowUnitsInt r1443 = 3802160912319545 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1443) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1443) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1443)]
  decide +kernel

private def r1444 : FourthWireRow := ⟨![20480, 14080, 13824, 12416], ![20736, 14336, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1444 : packedRowUnitsInt r1444 = 836273005616637 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1444) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1444) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1444)]
  decide +kernel

private def r1445 : FourthWireRow := ⟨![20480, 14080, 13824, 12544], ![20736, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1445 : packedRowUnitsInt r1445 = 1576231586331358 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1445) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1445) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1445)]
  decide +kernel

private def r1446 : FourthWireRow := ⟨![20480, 14080, 13824, 12800], ![20736, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1446 : packedRowUnitsInt r1446 = 1477594877083728 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1446) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1446) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1446)]
  decide +kernel

private def r1447 : FourthWireRow := ⟨![20480, 14336, 12800, 12544], ![20992, 14848, 13056, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1447 : packedRowUnitsInt r1447 = 3877666513922304 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1447) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1447) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1447)]
  decide +kernel

private def r1448 : FourthWireRow := ⟨![20480, 14336, 12800, 12672], ![20992, 14848, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1448 : packedRowUnitsInt r1448 = 4106983091097622 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1448) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1448) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1448)]
  decide +kernel

private def r1449 : FourthWireRow := ⟨![20480, 14336, 13056, 12416], ![20992, 14848, 13312, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1449 : packedRowUnitsInt r1449 = 3311363870120214 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1449) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1449) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1449)]
  decide +kernel

private def r1450 : FourthWireRow := ⟨![20480, 14336, 13056, 12544], ![20992, 14848, 13312, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1450 : packedRowUnitsInt r1450 = 3443842502164923 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1450) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1450) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1450)]
  decide +kernel

private def r1451 : FourthWireRow := ⟨![20480, 14336, 13056, 12672], ![20992, 14848, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1451 : packedRowUnitsInt r1451 = 3522696520037901 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1451) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1451) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1451)]
  decide +kernel

private def r1452 : FourthWireRow := ⟨![20480, 14336, 13056, 12800], ![20992, 14848, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1452 : packedRowUnitsInt r1452 = 3548995178742190 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1452) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1452) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1452)]
  decide +kernel

private def r1453 : FourthWireRow := ⟨![20480, 14336, 13056, 12928], ![20992, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1453 : packedRowUnitsInt r1453 = 3485455208007140 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1453) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1453) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1453)]
  decide +kernel

private def r1454 : FourthWireRow := ⟨![20480, 14336, 13312, 12416], ![20736, 14592, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1454 : packedRowUnitsInt r1454 = 1557167672514193 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1454) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1454) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1454)]
  decide +kernel

private def r1455 : FourthWireRow := ⟨![20480, 14336, 13312, 12544], ![20736, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1455 : packedRowUnitsInt r1455 = 2966103829064465 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1455) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1455) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1455)]
  decide +kernel

private def r1456 : FourthWireRow := ⟨![20480, 14336, 13312, 12800], ![20736, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1456 : packedRowUnitsInt r1456 = 2844722725830853 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1456) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1456) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1456)]
  decide +kernel

private def r1457 : FourthWireRow := ⟨![20480, 14336, 13568, 12800], ![20736, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1457 : packedRowUnitsInt r1457 = 1268238532330415 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1457) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1457) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1457)]
  decide +kernel

private def r1458 : FourthWireRow := ⟨![20480, 14336, 13824, 12288], ![20736, 14592, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1458 : packedRowUnitsInt r1458 = 1881658942058677 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1458) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1458) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1458)]
  decide +kernel

private def r1459 : FourthWireRow := ⟨![20480, 14336, 14080, 12288], ![20736, 14592, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1459 : packedRowUnitsInt r1459 = 847325528094769 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1459) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1459) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1459)]
  decide +kernel

private def r1460 : FourthWireRow := ⟨![20480, 14592, 12800, 12416], ![20736, 14848, 13056, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1460 : packedRowUnitsInt r1460 = 930662707219195 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1460) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1460) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1460)]
  decide +kernel

private def r1461 : FourthWireRow := ⟨![20480, 14592, 13312, 12544], ![20736, 14848, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1461 : packedRowUnitsInt r1461 = 1250576941735010 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1461) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1461) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1461)]
  decide +kernel

private def r1462 : FourthWireRow := ⟨![20480, 14592, 13568, 12288], ![20736, 14848, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1462 : packedRowUnitsInt r1462 = 1009351603598647 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1462) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1462) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1462)]
  decide +kernel

private def r1463 : FourthWireRow := ⟨![20480, 14848, 12800, 12416], ![20736, 15360, 13056, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1463 : packedRowUnitsInt r1463 = 1241608331579403 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1463) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1463) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1463)]
  decide +kernel

private def r1464 : FourthWireRow := ⟨![20480, 14848, 12800, 12544], ![20736, 15360, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1464 : packedRowUnitsInt r1464 = 2254160358464809 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1464) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1464) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1464)]
  decide +kernel

private def r1465 : FourthWireRow := ⟨![20480, 14848, 13056, 12544], ![20736, 15104, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1465 : packedRowUnitsInt r1465 = 1093542104531510 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1465) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1465) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1465)]
  decide +kernel

private def r1466 : FourthWireRow := ⟨![20480, 14848, 13312, 12288], ![20736, 15104, 13568, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1466 : packedRowUnitsInt r1466 = 881871467685497 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1466) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1466) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1466)]
  decide +kernel

private def r1467 : FourthWireRow := ⟨![20480, 15104, 13056, 12288], ![20736, 15360, 13312, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1467 : packedRowUnitsInt r1467 = 757322620886925 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1467) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1467) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1467)]
  decide +kernel

private def r1468 : FourthWireRow := ⟨![20480, 20224, 19968, 19456], ![20736, 20352, 20224, 19712], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1468 : packedRowUnitsInt r1468 = 3431951908498002 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1468) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1468) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1468)]
  decide +kernel

private def r1469 : FourthWireRow := ⟨![20480, 20224, 19968, 19712], ![20736, 20480, 20096, 19968], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1469 : packedRowUnitsInt r1469 = 3429859113547761 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1469) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1469) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1469)]
  decide +kernel

private def r1470 : FourthWireRow := ⟨![20480, 20224, 20096, 18688], ![20736, 20352, 20224, 18944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1470 : packedRowUnitsInt r1470 = 1400581274096625 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1470) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1470) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1470)]
  decide +kernel

private def r1471 : FourthWireRow := ⟨![20480, 20224, 20096, 18944], ![20736, 20352, 20224, 19456], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1471 : packedRowUnitsInt r1471 = 3440366065968376 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1471) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1471) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1471)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1408, r1409, r1410, r1411, r1412, r1413, r1414, r1415, r1416, r1417, r1418, r1419, r1420, r1421, r1422, r1423, r1424, r1425, r1426, r1427, r1428, r1429, r1430, r1431, r1432, r1433, r1434, r1435, r1436, r1437, r1438, r1439, r1440, r1441, r1442, r1443, r1444, r1445, r1446, r1447, r1448, r1449, r1450, r1451, r1452, r1453, r1454, r1455, r1456, r1457, r1458, r1459, r1460, r1461, r1462, r1463, r1464, r1465, r1466, r1467, r1468, r1469, r1470, r1471]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1408 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1408).take 64 := by
  have h := decode_archiveBlock 1408 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1408_1472 :
    (((originalFourthWireRows.drop 1408).take 64).map packedRowUnitsInt).sum = 164598406786735642 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1408, q1409, q1410, q1411, q1412, q1413, q1414, q1415, q1416, q1417, q1418, q1419, q1420, q1421, q1422, q1423, q1424, q1425, q1426, q1427, q1428, q1429, q1430, q1431, q1432, q1433, q1434, q1435, q1436, q1437, q1438, q1439, q1440, q1441, q1442, q1443, q1444, q1445, q1446, q1447, q1448, q1449, q1450, q1451, q1452, q1453, q1454, q1455, q1456, q1457, q1458, q1459, q1460, q1461, q1462, q1463, q1464, q1465, q1466, q1467, q1468, q1469, q1470, q1471]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
