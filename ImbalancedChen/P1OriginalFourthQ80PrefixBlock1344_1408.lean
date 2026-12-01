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
  (5780, 133259791004701375092298), (5859, 128599677419200644431800), (5888, 126921769468557635924236), (5997, 120769468039588595575969),
  (6007, 120217083724649905757319), (6090, 115709036626011590222360), (6105, 114908804113206513271110), (6154, 112325189567075707399056),
  (6199, 109993198233391920359548), (6254, 107195234680229791866831), (6302, 104799733883962172766482), (6325, 103667033330841880669324),
  (6393, 100374870471331695268598), (6418, 99185602356592390686151), (6436, 98336281306742009797525), (6466, 96933598450481510381203),
  (6506, 95088155315391083301891), (6565, 92417289290409128945058), (6582, 91658921939412493022378), (6587, 91436820003737553097244),
  (6606, 90596745768322688912388), (6616, 90157082789133037931696), (6646, 88848309725271695773689), (6667, 87941238754600732722786),
  (6677, 87511911882719919164184), (6687, 87084264076153423577550), (6728, 85348371632705158137823), (6747, 84553398088074996626393),
  (6758, 84095873433379371536796), (6759, 84054379047269381572482), (6763, 83888565886426580424040), (6779, 83227938697070690376510),
  (6781, 83145655111004118892957), (6810, 81959875964106992604859), (6820, 81554156678197044865319), (6857, 80067040015591014478718),
  (6861, 79907589464313875782599), (6864, 79788169797240789223388), (6867, 79668894219743825096578), (6882, 79074673852755800623320),
  (6902, 78287955724255831201440), (6905, 78170495852627524769934), (6912, 77896977204504847539986), (6923, 77468727538963541571870),
  (6961, 76003971190469449993845), (6974, 75508060231627875173050), (6984, 75128381491461465040157), (6986, 75052632263184537929901),
  (6994, 74750256042612051530630), (7005, 74336107452711244722494), (7025, 73587896313341842207656), (7046, 72808892592592377333325),
  (7052, 72587560419242162464553), (7068, 72000026658123434320287), (7087, 71307386236542030118021), (7091, 71162264398773063349385),
  (7116, 70260725258635405871262), (7122, 70045755728887088913042), (7128, 69831326419333451992682), (7133, 69653047414618225058079),
  (7143, 69297611322307613053266), (7148, 69120453305466132958851), (7158, 68767255012710251542013), (7168, 68415543959319955961856),
  (7179, 68030375160528878501715), (7205, 67127083804463408076596), (7214, 66816724538901345778910), (7231, 66233729711394711721652),
  (7239, 65960840865498111040007), (7240, 65926795393673010955170), (7246, 65722828476062405184249), (7250, 65587141613240041390348),
  (7256, 65384047367603610159489), (7263, 65147764496808540681067), (7293, 64143150819500672613098), (7294, 64109887180785090071838),
  (7313, 63480606297815861950419), (7315, 63414667204778638892737), (7332, 62856492544535517132589), (7336, 62725756327204038026010),
  (7357, 62043122063272738624972), (7361, 61913805447946962205529), (7374, 61495088384598125103453), (7375, 61462978180454868124612),
  (7377, 61398800060005325908306), (7384, 61174620298236145278738), (7388, 61046827106105796417102), (7398, 60728327303584477624751),
  (7417, 60127036785099266693097), (7419, 60064036464111070798476), (7427, 59812592751644416110688), (7435, 59562039846786747151147),
  (7438, 59468311813752223117482), (7440, 59405895871652457633926), (7442, 59343535428533818856021), (7455, 58939543466738065480215),
  (7458, 58846646599823314902439), (7459, 58815708609901778436881), (7461, 58753874058424239757673), (7463, 58692094722326023687220),
  (7472, 58414770278919089629891), (7479, 58199844560786437140985), (7482, 58107939757197209373911), (7488, 57924500861462626957542),
  (7490, 57863464305302219945652), (7492, 57802482575844611235433), (7498, 57619866080975852103557), (7520, 56954480256184871891597),
  (7522, 56894317734784828793446), (7524, 56834209615152667265091), (7529, 56684177150452197790462), (7536, 56474701855975817075050),
  (7537, 56444831057388640896313), (7545, 56206352228524875193271), (7552, 55998393358696619559217), (7554, 55939098103882874447142),
  (7566, 55584459259195459811365), (7570, 55466677182727571725867), (7574, 55349110194395929014380), (7576, 55290407293187251428526),
  (7606, 54416292520969680376605), (7607, 54387362405098883155438), (7608, 54358445612426330220695), (7612, 54242911609341220421375),
  (7619, 54041239304000650698428), (7628, 53782902679507400832570), (7629, 53754264931760655331926), (7633, 53639846434698179579815),
  (7634, 53611274917929033499225), (7638, 53497121185002393606480), (7649, 53184288772705273229963), (7654, 53042620028524337143620),
  (7659, 52901280607351029547626), (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7675, 52451202894759498697931),
  (7680, 52311242306580915984101), (7691, 52004480439537162722409), (7701, 51726977015654611068931), (7702, 51699298361038515353938),
  (7712, 51423227487504155493032), (7717, 51285679384537322940286), (7722, 51148455650912512339586), (7723, 51121049794251700164039),
  (7733, 50847703300065893202379), (7734, 50820439789569694434298), (7739, 50684316004210444204966), (7743, 50575649310655546769157),
  (7754, 50277879070274735391099), (7758, 50169985002566476949716), (7760, 50116115067874877974654), (7765, 49981664906283924030265),
  (7786, 49420471339042963555025), (7787, 49393888441881629818270), (7795, 49181684330091386925237), (7798, 49102317992068830782023),
  (7808, 48838590223695935717594), (7830, 48262853532718932553388), (7837, 48080947916171009380618), (7839, 48029088395424087135198),
  (7841, 47977279280602309844534), (7849, 47770546400171449226547), (7851, 47718988954803307240993), (7858, 47538933551810014977503),
  (7860, 47487602096766479653990), (7869, 47257230864035714321893), (7872, 47180665771724175339836), (7879, 47002451349198054706025),
  (7882, 46926261028992493719509), (7894, 46622621526661980171269), (7900, 46471473723391429888348), (7924, 45871347289662878076839),
  (7931, 45697652113280500970142), (7936, 45573954051860253193747), (7942, 45425922713422705253308), (7944, 45376677338305370465087),
  (7947, 45302901449567874076544), (7955, 45106705945103781862159), (7957, 45057779715467342358798), (7960, 44984482261495965222306),
  (7966, 44838217872208622112063), (7968, 44789560922252016261028), (7990, 44257555776518084463055), (8000, 44017682335721967021381),
  (8011, 43755222344392823424845), (8025, 43423298930362304030105), (8045, 42953220298946461234222), (8064, 42511092299684281623817),
  (8067, 42441677373368872587721), (8109, 41481116250597534503981), (8150, 40563541847968928410550), (8151, 40541408632440187575255),
  (8171, 40101198879717338494515), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1344 : FourthWireRow := ⟨![19968, 14080, 13056, 12928], ![20480, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1344 : packedRowUnitsInt r1344 = 2946162229254713 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1344) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1344) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1344)]
  decide +kernel

private def r1345 : FourthWireRow := ⟨![19968, 14080, 13312, 12544], ![20224, 14336, 13824, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1345 : packedRowUnitsInt r1345 = 2147579896223007 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1345) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1345) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1345)]
  decide +kernel

private def r1346 : FourthWireRow := ⟨![19968, 14080, 13312, 12672], ![20224, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1346 : packedRowUnitsInt r1346 = 2255769049704573 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1346) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1346) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1346)]
  decide +kernel

private def r1347 : FourthWireRow := ⟨![19968, 14080, 13824, 12416], ![20224, 14336, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1347 : packedRowUnitsInt r1347 = 912130866132927 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1347) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1347) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1347)]
  decide +kernel

private def r1348 : FourthWireRow := ⟨![19968, 14080, 13824, 12544], ![20224, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1348 : packedRowUnitsInt r1348 = 1772380014172212 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1348) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1348) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1348)]
  decide +kernel

private def r1349 : FourthWireRow := ⟨![19968, 14080, 13824, 12800], ![20224, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1349 : packedRowUnitsInt r1349 = 2932376180903518 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1349) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1349) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1349)]
  decide +kernel

private def r1350 : FourthWireRow := ⟨![19968, 14336, 12800, 12544], ![20224, 14848, 13312, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1350 : packedRowUnitsInt r1350 = 3894177112826079 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1350) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1350) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1350)]
  decide +kernel

private def r1351 : FourthWireRow := ⟨![19968, 14336, 12800, 12672], ![20224, 14848, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1351 : packedRowUnitsInt r1351 = 4115340111700396 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1351) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1351) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1351)]
  decide +kernel

private def r1352 : FourthWireRow := ⟨![19968, 14336, 13056, 12800], ![20480, 14848, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1352 : packedRowUnitsInt r1352 = 3986109619885537 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1352) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1352) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1352)]
  decide +kernel

private def r1353 : FourthWireRow := ⟨![19968, 14336, 13056, 12928], ![20480, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1353 : packedRowUnitsInt r1353 = 4022894472658567 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1353) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1353) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1353)]
  decide +kernel

private def r1354 : FourthWireRow := ⟨![19968, 14336, 13312, 12544], ![20224, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1354 : packedRowUnitsInt r1354 = 3308527892612369 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1354) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1354) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1354)]
  decide +kernel

private def r1355 : FourthWireRow := ⟨![19968, 14336, 13312, 12800], ![20224, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1355 : packedRowUnitsInt r1355 = 3373153627007312 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1355) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1355) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1355)]
  decide +kernel

private def r1356 : FourthWireRow := ⟨![19968, 14336, 13312, 13056], ![20224, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1356 : packedRowUnitsInt r1356 = 1890918724039876 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1356) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1356) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1356)]
  decide +kernel

private def r1357 : FourthWireRow := ⟨![19968, 14336, 13568, 12416], ![20224, 14592, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1357 : packedRowUnitsInt r1357 = 841073045960932 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1357) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1357) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1357)]
  decide +kernel

private def r1358 : FourthWireRow := ⟨![19968, 14336, 13824, 12288], ![20224, 14592, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1358 : packedRowUnitsInt r1358 = 2213764782535778 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1358) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1358) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1358)]
  decide +kernel

private def r1359 : FourthWireRow := ⟨![19968, 14336, 14080, 12288], ![20224, 14592, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1359 : packedRowUnitsInt r1359 = 1043405194383774 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1359) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1359) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1359)]
  decide +kernel

private def r1360 : FourthWireRow := ⟨![19968, 14592, 13312, 12416], ![20224, 14848, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1360 : packedRowUnitsInt r1360 = 1337134262599931 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1360) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1360) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1360)]
  decide +kernel

private def r1361 : FourthWireRow := ⟨![19968, 14592, 13312, 12544], ![20224, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1361 : packedRowUnitsInt r1361 = 2454468886404564 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1361) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1361) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1361)]
  decide +kernel

private def r1362 : FourthWireRow := ⟨![19968, 14592, 13312, 12800], ![20224, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1362 : packedRowUnitsInt r1362 = 1375430283517645 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1362) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1362) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1362)]
  decide +kernel

private def r1363 : FourthWireRow := ⟨![19968, 14592, 13824, 12288], ![20224, 14848, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1363 : packedRowUnitsInt r1363 = 910771282024713 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1363) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1363) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1363)]
  decide +kernel

private def r1364 : FourthWireRow := ⟨![19968, 14848, 12800, 12544], ![20480, 15360, 13056, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1364 : packedRowUnitsInt r1364 = 2683370326602335 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1364) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1364) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1364)]
  decide +kernel

private def r1365 : FourthWireRow := ⟨![19968, 14848, 12800, 12672], ![20480, 15360, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1365 : packedRowUnitsInt r1365 = 2667502278918648 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1365) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1365) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1365)]
  decide +kernel

private def r1366 : FourthWireRow := ⟨![19968, 14848, 13056, 12544], ![20224, 15104, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1366 : packedRowUnitsInt r1366 = 1307731036367761 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1366) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1366) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1366)]
  decide +kernel

private def r1367 : FourthWireRow := ⟨![19968, 14848, 13056, 12800], ![20224, 15104, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1367 : packedRowUnitsInt r1367 = 1181809192489448 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1367) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1367) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1367)]
  decide +kernel

private def r1368 : FourthWireRow := ⟨![19968, 14848, 13312, 12288], ![20224, 15104, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1368 : packedRowUnitsInt r1368 = 1734448478619430 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1368) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1368) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1368)]
  decide +kernel

private def r1369 : FourthWireRow := ⟨![19968, 14848, 13568, 12288], ![20224, 15104, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1369 : packedRowUnitsInt r1369 = 781488095946360 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1369) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1369) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1369)]
  decide +kernel

private def r1370 : FourthWireRow := ⟨![19968, 15104, 13056, 12288], ![20224, 15360, 13312, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1370 : packedRowUnitsInt r1370 = 931619501181120 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1370) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1370) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1370)]
  decide +kernel

private def r1371 : FourthWireRow := ⟨![19968, 15360, 12800, 12288], ![20224, 15616, 13056, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1371 : packedRowUnitsInt r1371 = 814949553971284 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1371) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1371) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1371)]
  decide +kernel

private def r1372 : FourthWireRow := ⟨![20224, 13312, 13184, 12544], ![20480, 13568, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1372 : packedRowUnitsInt r1372 = 1342199628700342 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1372) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1372) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1372)]
  decide +kernel

private def r1373 : FourthWireRow := ⟨![20224, 13568, 12928, 12544], ![20480, 13824, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1373 : packedRowUnitsInt r1373 = 1266751162285312 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1373) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1373) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1373)]
  decide +kernel

private def r1374 : FourthWireRow := ⟨![20224, 13568, 13056, 12544], ![20480, 13824, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1374 : packedRowUnitsInt r1374 = 2624314533006336 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1374) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1374) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1374)]
  decide +kernel

private def r1375 : FourthWireRow := ⟨![20224, 13568, 13312, 12544], ![20480, 13824, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1375 : packedRowUnitsInt r1375 = 2752823321727655 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1375) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1375) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1375)]
  decide +kernel

private def r1376 : FourthWireRow := ⟨![20224, 13824, 12800, 12544], ![20480, 14080, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1376 : packedRowUnitsInt r1376 = 4885648513141603 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1376) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1376) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1376)]
  decide +kernel

private def r1377 : FourthWireRow := ⟨![20224, 13824, 13312, 12544], ![20480, 14080, 13824, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1377 : packedRowUnitsInt r1377 = 2440894905795857 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1377) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1377) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1377)]
  decide +kernel

private def r1378 : FourthWireRow := ⟨![20224, 13824, 13312, 12672], ![20480, 14080, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1378 : packedRowUnitsInt r1378 = 2617007589832089 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1378) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1378) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1378)]
  decide +kernel

private def r1379 : FourthWireRow := ⟨![20224, 13824, 13312, 12800], ![20480, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1379 : packedRowUnitsInt r1379 = 2672821961251982 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1379) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1379) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1379)]
  decide +kernel

private def r1380 : FourthWireRow := ⟨![20224, 13824, 13312, 12928], ![20480, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1380 : packedRowUnitsInt r1380 = 2772947258551482 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1380) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1380) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1380)]
  decide +kernel

private def r1381 : FourthWireRow := ⟨![20224, 13824, 13312, 13056], ![20480, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1381 : packedRowUnitsInt r1381 = 2854947232468286 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1381) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1381) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1381)]
  decide +kernel

private def r1382 : FourthWireRow := ⟨![20224, 13824, 13312, 13184], ![20480, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1382 : packedRowUnitsInt r1382 = 2890535941082519 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1382) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1382) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1382)]
  decide +kernel

private def r1383 : FourthWireRow := ⟨![20224, 13824, 13568, 12800], ![20480, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1383 : packedRowUnitsInt r1383 = 2362357100820771 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1383) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1383) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1383)]
  decide +kernel

private def r1384 : FourthWireRow := ⟨![20224, 13824, 13568, 12928], ![20480, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1384 : packedRowUnitsInt r1384 = 2412997835631296 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1384) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1384) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1384)]
  decide +kernel

private def r1385 : FourthWireRow := ⟨![20224, 13824, 13568, 13056], ![20480, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1385 : packedRowUnitsInt r1385 = 2416980714245271 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1385) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1385) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1385)]
  decide +kernel

private def r1386 : FourthWireRow := ⟨![20224, 13824, 13568, 13184], ![20480, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1386 : packedRowUnitsInt r1386 = 2364986009651801 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1386) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1386) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1386)]
  decide +kernel

private def r1387 : FourthWireRow := ⟨![20224, 13824, 13568, 13312], ![20480, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1387 : packedRowUnitsInt r1387 = 2610905046685458 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1387) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1387) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1387)]
  decide +kernel

private def r1388 : FourthWireRow := ⟨![20224, 14080, 12800, 12544], ![20480, 14336, 13312, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1388 : packedRowUnitsInt r1388 = 2368400638328286 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1388) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1388) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1388)]
  decide +kernel

private def r1389 : FourthWireRow := ⟨![20224, 14080, 12800, 12672], ![20480, 14336, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1389 : packedRowUnitsInt r1389 = 2610523890815693 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1389) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1389) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1389)]
  decide +kernel

private def r1390 : FourthWireRow := ⟨![20224, 14080, 13312, 12544], ![20480, 14336, 13824, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1390 : packedRowUnitsInt r1390 = 2084923611698984 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1390) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1390) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1390)]
  decide +kernel

private def r1391 : FourthWireRow := ⟨![20224, 14080, 13312, 12672], ![20480, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1391 : packedRowUnitsInt r1391 = 2176887791497986 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1391) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1391) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1391)]
  decide +kernel

private def r1392 : FourthWireRow := ⟨![20224, 14080, 13568, 12416], ![20480, 14336, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1392 : packedRowUnitsInt r1392 = 984152982358596 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1392) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1392) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1392)]
  decide +kernel

private def r1393 : FourthWireRow := ⟨![20224, 14080, 13568, 13312], ![20480, 14336, 13696, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1393 : packedRowUnitsInt r1393 = 917189149701621 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1393) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1393) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1393)]
  decide +kernel

private def r1394 : FourthWireRow := ⟨![20224, 14080, 13824, 12416], ![20480, 14336, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1394 : packedRowUnitsInt r1394 = 875714706480402 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1394) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1394) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1394)]
  decide +kernel

private def r1395 : FourthWireRow := ⟨![20224, 14080, 13824, 12544], ![20480, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1395 : packedRowUnitsInt r1395 = 1677736355620845 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1395) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1395) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1395)]
  decide +kernel

private def r1396 : FourthWireRow := ⟨![20224, 14080, 13824, 12800], ![20480, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1396 : packedRowUnitsInt r1396 = 1630783844861773 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1396) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1396) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1396)]
  decide +kernel

private def r1397 : FourthWireRow := ⟨![20224, 14336, 12800, 12544], ![20480, 14848, 13312, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1397 : packedRowUnitsInt r1397 = 3769680987893589 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1397) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1397) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1397)]
  decide +kernel

private def r1398 : FourthWireRow := ⟨![20224, 14336, 12800, 12672], ![20480, 14848, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1398 : packedRowUnitsInt r1398 = 3963617476846700 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1398) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1398) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1398)]
  decide +kernel

private def r1399 : FourthWireRow := ⟨![20224, 14336, 13312, 12416], ![20480, 14592, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1399 : packedRowUnitsInt r1399 = 1625572122350911 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1399) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1399) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1399)]
  decide +kernel

private def r1400 : FourthWireRow := ⟨![20224, 14336, 13312, 12544], ![20480, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1400 : packedRowUnitsInt r1400 = 3143200452301446 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1400) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1400) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1400)]
  decide +kernel

private def r1401 : FourthWireRow := ⟨![20224, 14336, 13312, 12800], ![20480, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1401 : packedRowUnitsInt r1401 = 3115425546561763 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1401) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1401) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1401)]
  decide +kernel

private def r1402 : FourthWireRow := ⟨![20224, 14336, 13568, 12800], ![20480, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1402 : packedRowUnitsInt r1402 = 1425309460733844 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1402) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1402) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1402)]
  decide +kernel

private def r1403 : FourthWireRow := ⟨![20224, 14336, 13824, 12288], ![20480, 14592, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1403 : packedRowUnitsInt r1403 = 2053716252826959 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1403) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1403) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1403)]
  decide +kernel

private def r1404 : FourthWireRow := ⟨![20224, 14336, 14080, 12288], ![20480, 14592, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1404 : packedRowUnitsInt r1404 = 948764388158766 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1404) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1404) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1404)]
  decide +kernel

private def r1405 : FourthWireRow := ⟨![20224, 14592, 13056, 12416], ![20480, 14848, 13312, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1405 : packedRowUnitsInt r1405 = 848536991718303 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1405) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1405) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1405)]
  decide +kernel

private def r1406 : FourthWireRow := ⟨![20224, 14592, 13312, 12416], ![20480, 14848, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1406 : packedRowUnitsInt r1406 = 1254739517504824 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1406) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1406) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1406)]
  decide +kernel

private def r1407 : FourthWireRow := ⟨![20224, 14592, 13312, 12544], ![20480, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1407 : packedRowUnitsInt r1407 = 2245230914750850 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1407) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1407) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1407)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1344, r1345, r1346, r1347, r1348, r1349, r1350, r1351, r1352, r1353, r1354, r1355, r1356, r1357, r1358, r1359, r1360, r1361, r1362, r1363, r1364, r1365, r1366, r1367, r1368, r1369, r1370, r1371, r1372, r1373, r1374, r1375, r1376, r1377, r1378, r1379, r1380, r1381, r1382, r1383, r1384, r1385, r1386, r1387, r1388, r1389, r1390, r1391, r1392, r1393, r1394, r1395, r1396, r1397, r1398, r1399, r1400, r1401, r1402, r1403, r1404, r1405, r1406, r1407]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1344 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1344).take 64 := by
  have h := decode_archiveBlock 1344 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1344_1408 :
    (((originalFourthWireRows.drop 1344).take 64).map packedRowUnitsInt).sum = 140845711836535010 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1344, q1345, q1346, q1347, q1348, q1349, q1350, q1351, q1352, q1353, q1354, q1355, q1356, q1357, q1358, q1359, q1360, q1361, q1362, q1363, q1364, q1365, q1366, q1367, q1368, q1369, q1370, q1371, q1372, q1373, q1374, q1375, q1376, q1377, q1378, q1379, q1380, q1381, q1382, q1383, q1384, q1385, q1386, q1387, q1388, q1389, q1390, q1391, q1392, q1393, q1394, q1395, q1396, q1397, q1398, q1399, q1400, q1401, q1402, q1403, q1404, q1405, q1406, q1407]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
