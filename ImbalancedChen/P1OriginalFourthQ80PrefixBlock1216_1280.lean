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
  (5779, 133319625037070612337349), (5820, 130883818637852822595211), (5928, 124635904602655385932548), (5940, 123956539716707389890802),
  (6007, 120217083724649905757319), (6036, 118626467856554866751880), (6101, 115121769806736764001976), (6144, 112848685607236742176147),
  (6184, 110766227403728348138317), (6239, 107952658456736424699052), (6262, 106793000609986448346324), (6285, 105643236153104833510827),
  (6345, 102689988183243589484706), (6348, 102544063650954229398001), (6361, 101913623910379440250691), (6395, 100279314379999918222370),
  (6426, 98807409841116375277112), (6428, 98713040960000644992856), (6433, 98477432032415334084199), (6466, 96933598450481510381203),
  (6476, 96469589649783931974603), (6526, 94175980162614881268149), (6538, 93632028993026903675543), (6566, 92372541410339886866095),
  (6572, 92104416785714986791448), (6586, 91481206006275221659548), (6627, 89675423268679253326745), (6656, 88415442776377413124320),
  (6687, 87084264076153423577550), (6691, 86913674129415379200082), (6707, 86233988495361412433733), (6717, 85811352173798663643696),
  (6738, 84929220553213050710503), (6747, 84553398088074996626393), (6769, 83640338835595384608532), (6778, 83269105026563108928123),
  (6787, 82899196636651239278252), (6796, 82530610634637652320406), (6800, 82367218313091321438847), (6820, 81554156678197044865319),
  (6821, 81513673859528964291375), (6827, 81271116696410006290857), (6829, 81190393638379863386001), (6831, 81109735190528939522876),
  (6859, 79987282679501110475089), (6861, 79907589464313875782599), (6878, 79232781436146931809388), (6880, 79153695753863892294141),
  (6882, 79074673852755800623320), (6897, 78484039368820650427759), (6907, 78092268502805719963493), (6910, 77975046245012153917723),
  (6912, 77896977204504847539986), (6923, 77468727538963541571870), (6928, 77274699844176007658381), (6943, 76694977768604161092927),
  (6945, 76617948578974246410098), (6953, 76310458943302259430853), (6955, 76233743157342688617250), (6964, 75889296169822486350453),
  (6984, 75128381491461465040157), (6986, 75052632263184537929901), (6991, 74863530813634185267649), (7005, 74336107452711244722494),
  (7019, 73811712542892719267092), (7025, 73587896313341842207656), (7046, 72808892592592377333325), (7066, 72073255125151473409554),
  (7068, 72000026658123434320287), (7087, 71307386236542030118021), (7097, 70945035241063802651190), (7105, 70656241816386378249560),
  (7107, 70584194233235305814045), (7108, 70548193036952954270898), (7112, 70404338799567331430376), (7117, 70224859454130169671853),
  (7127, 69867027156530303890511), (7138, 69475142537271139221492), (7148, 69120453305466132958851), (7168, 68415543959319955961856),
  (7174, 68205229667412482699923), (7189, 67681775318352966933298), (7194, 67508029067001957962533), (7199, 67334651319285731931726),
  (7209, 66988999510434095158999), (7218, 66679168595093313734098), (7220, 66610478554492326746658), (7225, 66439009686722353324225),
  (7250, 65587141613240041390348), (7272, 64845015398283299389390), (7273, 64811448950277285294879), (7291, 64209721252434710094962),
  (7302, 63844295469721084139646), (7304, 63778041134108936543094), (7309, 63612656272225719710375), (7315, 63414667204778638892737),
  (7332, 62856492544535517132589), (7336, 62725756327204038026010), (7346, 62399911579976517695454), (7353, 62172665229921171982929),
  (7356, 62075486607062790709996), (7357, 62043122063272738624972), (7362, 61881511666714978736013), (7367, 61720254822706459912684),
  (7373, 61527212689293883275776), (7388, 61046827106105796417102), (7394, 60855558817346974350113), (7398, 60728327303584477624751),
  (7402, 60601320076464482053764), (7417, 60127036785099266693097), (7419, 60064036464111070798476), (7427, 59812592751644416110688),
  (7432, 59655892905064274108570), (7440, 59405895871652457633926), (7445, 59250098765195325906113), (7448, 59156786822268658952821),
  (7451, 59063599508485262585086), (7455, 58939543466738065480215), (7461, 58753874058424239757673), (7470, 58476301478651702474758),
  (7476, 58291873055269839984067), (7477, 58261183141430027165033), (7480, 58169195887286452745098), (7482, 58107939757197209373911),
  (7496, 57680683490336524153662), (7503, 57468061899719340970369), (7508, 57316599303355941998589), (7510, 57256109815591354176412),
  (7524, 56834209615152667265091), (7533, 56564395590622528144973), (7545, 56206352228524875193271), (7563, 55672937093564544552847),
  (7566, 55584459259195459811365), (7586, 54997697676781078864992), (7593, 54793597905009928534299), (7595, 54735404048406696494355),
  (7599, 54619176652265464988488), (7604, 54474192735189224838793), (7607, 54387362405098883155438), (7608, 54358445612426330220695),
  (7609, 54329542139732428329716), (7618, 54070009753772799239058), (7619, 54041239304000650698428), (7628, 53782902679507400832570),
  (7633, 53639846434698179579815), (7638, 53497121185002393606480), (7639, 53468615819347547991180), (7640, 53440123674342512784513),
  (7649, 53184288772705273229963), (7650, 53155928658973115912062), (7654, 53042620028524337143620), (7658, 52929522164789016430461),
  (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7680, 52311242306580915984101), (7686, 52143721558983999611557),
  (7691, 52004480439537162722409), (7701, 51726977015654611068931), (7702, 51699298361038515353938), (7712, 51423227487504155493032),
  (7717, 51285679384537322940286), (7722, 51148455650912512339586), (7723, 51121049794251700164039), (7732, 50874979735602218336186),
  (7766, 49954813365112330714433), (7767, 49927974647155259340438), (7775, 49713726171009053092788), (7785, 49447066998191251182373),
  (7795, 49181684330091386925237), (7799, 49075888000966833232493), (7806, 48891234119815547374353), (7818, 48576131961611957365800),
  (7828, 48314940177887255885889), (7840, 48003177538774790106708), (7851, 47718988954803307240993), (7865, 47359492832041765839450),
  (7869, 47257230864035714321893), (7874, 47129684895853990840218), (7877, 47053307301062166446504), (7879, 47002451349198054706025),
  (7884, 46875529852621806974401), (7889, 46748920035226947945335), (7894, 46622621526661980171269), (7900, 46471473723391429888348),
  (7902, 46421190512493211614386), (7906, 46320773034355658909927), (7936, 45573954051860253193747), (7979, 44522820890560400812273),
  (7984, 44402063228271873813924), (7988, 44305676265518691679879), (8002, 43969853287694303191314), (8087, 41981653488216006411494),
  (8088, 41958777250075662683484), (8107, 41526382759044619725603), (8109, 41481116250597534503981) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1216 : FourthWireRow := ⟨![19200, 14336, 13824, 12800], ![19456, 14592, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1216 : packedRowUnitsInt r1216 = 1566169437023500 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1216) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1216) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1216)]
  decide +kernel

private def r1217 : FourthWireRow := ⟨![19200, 14336, 14080, 12544], ![19456, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1217 : packedRowUnitsInt r1217 = 1283579652380818 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1217) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1217) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1217)]
  decide +kernel

private def r1218 : FourthWireRow := ⟨![19200, 14592, 13184, 12544], ![19456, 14848, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1218 : packedRowUnitsInt r1218 = 974656445611338 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1218) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1218) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1218)]
  decide +kernel

private def r1219 : FourthWireRow := ⟨![19200, 14592, 13312, 12544], ![19456, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1219 : packedRowUnitsInt r1219 = 3004301725868696 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1219) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1219) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1219)]
  decide +kernel

private def r1220 : FourthWireRow := ⟨![19200, 14592, 13312, 12800], ![19456, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1220 : packedRowUnitsInt r1220 = 2992074483369946 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1220) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1220) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1220)]
  decide +kernel

private def r1221 : FourthWireRow := ⟨![19200, 14592, 13312, 13056], ![19456, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1221 : packedRowUnitsInt r1221 = 1648198927211568 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1221) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1221) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1221)]
  decide +kernel

private def r1222 : FourthWireRow := ⟨![19200, 14592, 13568, 12416], ![19456, 14848, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1222 : packedRowUnitsInt r1222 = 766703494543277 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1222) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1222) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1222)]
  decide +kernel

private def r1223 : FourthWireRow := ⟨![19200, 14592, 14080, 12288], ![19456, 14848, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1223 : packedRowUnitsInt r1223 = 904874977458420 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1223) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1223) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1223)]
  decide +kernel

private def r1224 : FourthWireRow := ⟨![19200, 14848, 12928, 12544], ![19456, 15104, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1224 : packedRowUnitsInt r1224 = 904487093123603 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1224) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1224) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1224)]
  decide +kernel

private def r1225 : FourthWireRow := ⟨![19200, 14848, 13056, 12544], ![19456, 15104, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1225 : packedRowUnitsInt r1225 = 1579423200941996 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1225) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1225) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1225)]
  decide +kernel

private def r1226 : FourthWireRow := ⟨![19200, 14848, 13056, 12800], ![19456, 15104, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1226 : packedRowUnitsInt r1226 = 1595143296377996 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1226) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1226) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1226)]
  decide +kernel

private def r1227 : FourthWireRow := ⟨![19200, 14848, 13312, 12544], ![19456, 15104, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1227 : packedRowUnitsInt r1227 = 1299170420929982 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1227) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1227) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1227)]
  decide +kernel

private def r1228 : FourthWireRow := ⟨![19200, 14848, 13312, 12800], ![19456, 15104, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1228 : packedRowUnitsInt r1228 = 1175790093757202 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1228) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1228) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1228)]
  decide +kernel

private def r1229 : FourthWireRow := ⟨![19200, 14848, 13568, 12544], ![19456, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1229 : packedRowUnitsInt r1229 = 962215831465586 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1229) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1229) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1229)]
  decide +kernel

private def r1230 : FourthWireRow := ⟨![19200, 14848, 13824, 12288], ![19456, 15104, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1230 : packedRowUnitsInt r1230 = 776054548497866 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1230) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1230) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1230)]
  decide +kernel

private def r1231 : FourthWireRow := ⟨![19200, 15104, 12800, 12544], ![19456, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1231 : packedRowUnitsInt r1231 = 2456427482757635 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1231) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1231) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1231)]
  decide +kernel

private def r1232 : FourthWireRow := ⟨![19200, 15360, 12800, 12544], ![19456, 15616, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1232 : packedRowUnitsInt r1232 = 1008215299373570 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1232) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1232) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1232)]
  decide +kernel

private def r1233 : FourthWireRow := ⟨![19456, 13312, 13056, 12800], ![19968, 13824, 13312, 12864], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1233 : packedRowUnitsInt r1233 = 3401337099747339 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1233) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1233) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1233)]
  decide +kernel

private def r1234 : FourthWireRow := ⟨![19456, 13312, 13056, 12864], ![19968, 13824, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1234 : packedRowUnitsInt r1234 = 3616891456776150 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1234) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1234) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1234)]
  decide +kernel

private def r1235 : FourthWireRow := ⟨![19456, 13312, 13056, 12928], ![19968, 13824, 13312, 12992], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1235 : packedRowUnitsInt r1235 = 3821828469409442 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1235) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1235) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1235)]
  decide +kernel

private def r1236 : FourthWireRow := ⟨![19456, 13312, 13056, 12992], ![19968, 13824, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1236 : packedRowUnitsInt r1236 = 4034802172858601 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1236) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1236) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1236)]
  decide +kernel

private def r1237 : FourthWireRow := ⟨![19456, 13568, 13312, 12800], ![19968, 13824, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1237 : packedRowUnitsInt r1237 = 3518554169226873 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1237) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1237) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1237)]
  decide +kernel

private def r1238 : FourthWireRow := ⟨![19456, 13568, 13312, 12928], ![19968, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1238 : packedRowUnitsInt r1238 = 3807248441670237 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1238) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1238) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1238)]
  decide +kernel

private def r1239 : FourthWireRow := ⟨![19456, 13568, 13312, 13056], ![19968, 13824, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1239 : packedRowUnitsInt r1239 = 4031373628979203 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1239) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1239) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1239)]
  decide +kernel

private def r1240 : FourthWireRow := ⟨![19456, 13568, 13312, 13184], ![19968, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1240 : packedRowUnitsInt r1240 = 4247164462494800 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1240) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1240) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1240)]
  decide +kernel

private def r1241 : FourthWireRow := ⟨![19456, 13824, 13056, 12800], ![19968, 14080, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1241 : packedRowUnitsInt r1241 = 3338886142014551 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1241) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1241) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1241)]
  decide +kernel

private def r1242 : FourthWireRow := ⟨![19456, 13824, 13056, 12928], ![19968, 14080, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1242 : packedRowUnitsInt r1242 = 3609704026909882 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1242) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1242) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1242)]
  decide +kernel

private def r1243 : FourthWireRow := ⟨![19456, 13824, 13312, 12800], ![19712, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1243 : packedRowUnitsInt r1243 = 2896583000657102 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1243) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1243) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1243)]
  decide +kernel

private def r1244 : FourthWireRow := ⟨![19456, 13824, 13312, 12928], ![19712, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1244 : packedRowUnitsInt r1244 = 3053306026854876 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1244) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1244) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1244)]
  decide +kernel

private def r1245 : FourthWireRow := ⟨![19456, 13824, 13312, 13056], ![19712, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1245 : packedRowUnitsInt r1245 = 3205690418075109 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1245) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1245) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1245)]
  decide +kernel

private def r1246 : FourthWireRow := ⟨![19456, 13824, 13312, 13184], ![19712, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1246 : packedRowUnitsInt r1246 = 3321791371695953 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1246) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1246) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1246)]
  decide +kernel

private def r1247 : FourthWireRow := ⟨![19456, 13824, 13568, 12800], ![19712, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1247 : packedRowUnitsInt r1247 = 2638754927087799 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1247) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1247) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1247)]
  decide +kernel

private def r1248 : FourthWireRow := ⟨![19456, 13824, 13568, 12928], ![19712, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1248 : packedRowUnitsInt r1248 = 2758782820944754 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1248) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1248) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1248)]
  decide +kernel

private def r1249 : FourthWireRow := ⟨![19456, 13824, 13568, 13056], ![19712, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1249 : packedRowUnitsInt r1249 = 2841987253072679 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1249) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1249) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1249)]
  decide +kernel

private def r1250 : FourthWireRow := ⟨![19456, 13824, 13568, 13184], ![19712, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1250 : packedRowUnitsInt r1250 = 2879140361880423 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1250) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1250) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1250)]
  decide +kernel

private def r1251 : FourthWireRow := ⟨![19456, 13824, 13568, 13312], ![19968, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1251 : packedRowUnitsInt r1251 = 5399464912930797 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1251) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1251) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1251)]
  decide +kernel

private def r1252 : FourthWireRow := ⟨![19456, 13824, 13568, 13440], ![19968, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1252 : packedRowUnitsInt r1252 = 5207052193540400 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1252) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1252) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1252)]
  decide +kernel

private def r1253 : FourthWireRow := ⟨![19456, 14080, 13056, 12800], ![19968, 14336, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1253 : packedRowUnitsInt r1253 = 2952961729086914 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1253) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1253) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1253)]
  decide +kernel

private def r1254 : FourthWireRow := ⟨![19456, 14080, 13056, 12928], ![19968, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1254 : packedRowUnitsInt r1254 = 3119520226306289 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1254) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1254) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1254)]
  decide +kernel

private def r1255 : FourthWireRow := ⟨![19456, 14080, 13568, 12544], ![19712, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1255 : packedRowUnitsInt r1255 = 2165857171935542 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1255) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1255) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1255)]
  decide +kernel

private def r1256 : FourthWireRow := ⟨![19456, 14080, 13824, 12544], ![19712, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1256 : packedRowUnitsInt r1256 = 1942599883535032 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1256) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1256) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1256)]
  decide +kernel

private def r1257 : FourthWireRow := ⟨![19456, 14080, 13824, 12800], ![19968, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1257 : packedRowUnitsInt r1257 = 3850744647594066 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1257) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1257) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1257)]
  decide +kernel

private def r1258 : FourthWireRow := ⟨![19456, 14080, 13824, 13056], ![19968, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1258 : packedRowUnitsInt r1258 = 3620191192285536 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1258) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1258) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1258)]
  decide +kernel

private def r1259 : FourthWireRow := ⟨![19456, 14080, 13824, 13312], ![19712, 14336, 13952, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1259 : packedRowUnitsInt r1259 = 914744723075765 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1259) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1259) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1259)]
  decide +kernel

private def r1260 : FourthWireRow := ⟨![19456, 14336, 13056, 12800], ![19968, 14848, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1260 : packedRowUnitsInt r1260 = 4368370548397796 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1260) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1260) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1260)]
  decide +kernel

private def r1261 : FourthWireRow := ⟨![19456, 14336, 13056, 12928], ![19968, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1261 : packedRowUnitsInt r1261 = 4496576516693503 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1261) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1261) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1261)]
  decide +kernel

private def r1262 : FourthWireRow := ⟨![19456, 14336, 13312, 12544], ![19712, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1262 : packedRowUnitsInt r1262 = 3605924173801301 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1262) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1262) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1262)]
  decide +kernel

private def r1263 : FourthWireRow := ⟨![19456, 14336, 13312, 12800], ![19712, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1263 : packedRowUnitsInt r1263 = 3837044825432585 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1263) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1263) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1263)]
  decide +kernel

private def r1264 : FourthWireRow := ⟨![19456, 14336, 13312, 13056], ![19712, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1264 : packedRowUnitsInt r1264 = 3740906130697687 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1264) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1264) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1264)]
  decide +kernel

private def r1265 : FourthWireRow := ⟨![19456, 14336, 13824, 12416], ![19712, 14848, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1265 : packedRowUnitsInt r1265 = 1322050504115706 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1265) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1265) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1265)]
  decide +kernel

private def r1266 : FourthWireRow := ⟨![19456, 14336, 13824, 12544], ![19712, 14848, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1266 : packedRowUnitsInt r1266 = 2396959835309726 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1266) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1266) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1266)]
  decide +kernel

private def r1267 : FourthWireRow := ⟨![19456, 14336, 13824, 12800], ![19712, 14592, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1267 : packedRowUnitsInt r1267 = 1418423032810378 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1267) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1267) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1267)]
  decide +kernel

private def r1268 : FourthWireRow := ⟨![19456, 14336, 14080, 12288], ![19712, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1268 : packedRowUnitsInt r1268 = 2039266070034775 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1268) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1268) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1268)]
  decide +kernel

private def r1269 : FourthWireRow := ⟨![19456, 14592, 13056, 12544], ![19712, 14848, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1269 : packedRowUnitsInt r1269 = 1879324689399813 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1269) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1269) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1269)]
  decide +kernel

private def r1270 : FourthWireRow := ⟨![19456, 14592, 13312, 12544], ![19712, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1270 : packedRowUnitsInt r1270 = 2833057192878907 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1270) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1270) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1270)]
  decide +kernel

private def r1271 : FourthWireRow := ⟨![19456, 14592, 13312, 12800], ![19712, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1271 : packedRowUnitsInt r1271 = 2730886074113590 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1271) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1271) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1271)]
  decide +kernel

private def r1272 : FourthWireRow := ⟨![19456, 14592, 13312, 13056], ![19712, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1272 : packedRowUnitsInt r1272 = 1463558203179323 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1272) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1272) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1272)]
  decide +kernel

private def r1273 : FourthWireRow := ⟨![19456, 14592, 13568, 12416], ![19712, 14848, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1273 : packedRowUnitsInt r1273 = 727523196628012 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1273) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1273) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1273)]
  decide +kernel

private def r1274 : FourthWireRow := ⟨![19456, 14592, 14080, 12288], ![19712, 14848, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1274 : packedRowUnitsInt r1274 = 807809169611093 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1274) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1274) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1274)]
  decide +kernel

private def r1275 : FourthWireRow := ⟨![19456, 14848, 12800, 12544], ![19968, 15360, 13056, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1275 : packedRowUnitsInt r1275 = 3003661672954204 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1275) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1275) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1275)]
  decide +kernel

private def r1276 : FourthWireRow := ⟨![19456, 14848, 12800, 12672], ![19968, 15360, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1276 : packedRowUnitsInt r1276 = 3067603133160210 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1276) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1276) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1276)]
  decide +kernel

private def r1277 : FourthWireRow := ⟨![19456, 14848, 13056, 12544], ![19968, 15360, 13312, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1277 : packedRowUnitsInt r1277 = 2485561580527139 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1277) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1277) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1277)]
  decide +kernel

private def r1278 : FourthWireRow := ⟨![19456, 14848, 13056, 12672], ![19968, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1278 : packedRowUnitsInt r1278 = 2428824805066523 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1278) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1278) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1278)]
  decide +kernel

private def r1279 : FourthWireRow := ⟨![19456, 14848, 13056, 12800], ![19712, 15104, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1279 : packedRowUnitsInt r1279 = 1465591769429391 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1279) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1279) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1279)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1216, r1217, r1218, r1219, r1220, r1221, r1222, r1223, r1224, r1225, r1226, r1227, r1228, r1229, r1230, r1231, r1232, r1233, r1234, r1235, r1236, r1237, r1238, r1239, r1240, r1241, r1242, r1243, r1244, r1245, r1246, r1247, r1248, r1249, r1250, r1251, r1252, r1253, r1254, r1255, r1256, r1257, r1258, r1259, r1260, r1261, r1262, r1263, r1264, r1265, r1266, r1267, r1268, r1269, r1270, r1271, r1272, r1273, r1274, r1275, r1276, r1277, r1278, r1279]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1216 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1216).take 64 := by
  have h := decode_archiveBlock 1216 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1216_1280 :
    (((originalFourthWireRows.drop 1216).take 64).map packedRowUnitsInt).sum = 165213372465580775 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1216, q1217, q1218, q1219, q1220, q1221, q1222, q1223, q1224, q1225, q1226, q1227, q1228, q1229, q1230, q1231, q1232, q1233, q1234, q1235, q1236, q1237, q1238, q1239, q1240, q1241, q1242, q1243, q1244, q1245, q1246, q1247, q1248, q1249, q1250, q1251, q1252, q1253, q1254, q1255, q1256, q1257, q1258, q1259, q1260, q1261, q1262, q1263, q1264, q1265, q1266, q1267, q1268, q1269, q1270, q1271, q1272, q1273, q1274, q1275, q1276, q1277, q1278, q1279]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
