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
  (5908, 125774726134277731287614), (6066, 116998576827214121781193), (6140, 113058623998307694425069), (6189, 110508074570672057382034),
  (6223, 108765243878673304406483), (6249, 107447239911276867001309), (6299, 104948197913888581746773), (6314, 104207542009688088877700),
  (6328, 103520008433753372128120), (6373, 101334413088675340131834), (6375, 101238132483269497172431), (6381, 100949726246781821532324),
  (6426, 98807409841116375277112), (6453, 97539461211471385872916), (6486, 96007349247188284804618), (6487, 95961222292211565742152),
  (6512, 94813767451935139459302), (6526, 94175980162614881268149), (6536, 93722513289484170874852), (6556, 92820798401087778607134),
  (6557, 92775894829416929638788), (6566, 92372541410339886866095), (6572, 92104416785714986791448), (6616, 90157082789133037931696),
  (6626, 89719125373059657951214), (6636, 89282869140317850809646), (6656, 88415442776377413124320), (6661, 88199642620719236208905),
  (6667, 87941238754600732722786), (6677, 87511911882719919164184), (6707, 86233988495361412433733), (6726, 85432400590126485587477),
  (6727, 85390377822766033268448), (6741, 84803797772484263869154), (6757, 84137384266227274725643), (6759, 84054379047269381572482),
  (6767, 83723015538423389242540), (6778, 83269105026563108928123), (6779, 83227938697070690376510), (6807, 82081908059597462399260),
  (6809, 82000537093153681052897), (6810, 81959875964106992604859), (6816, 81716249888654429321500), (6824, 81392322499263875629006),
  (6827, 81271116696410006290857), (6849, 80386711218754789913560), (6860, 79947428058823439431384), (6861, 79907589464313875782599),
  (6882, 79074673852755800623320), (6885, 78956260520283735598909), (6890, 78759223415638559498787), (6912, 77896977204504847539986),
  (6923, 77468727538963541571870), (6928, 77274699844176007658381), (6940, 76810639266909520474726), (6943, 76694977768604161092927),
  (6948, 76502522429388514772429), (6964, 75889296169822486350453), (6966, 75812924218405315040038), (6994, 74750256042612051530630),
  (6998, 74599439911877068631356), (7003, 74411267983723799341401), (7005, 74336107452711244722494), (7015, 73961231253854694394077),
  (7027, 73513413936641152041264), (7028, 73476195799677258128703), (7032, 73327476837968379106597), (7035, 73216098774509636614407),
  (7046, 72808892592592377333325), (7047, 72771965685813353270376), (7058, 72366777983276573451729), (7059, 72330034299428980119013),
  (7066, 72073255125151473409554), (7076, 71707720867961876014997), (7087, 71307386236542030118021), (7103, 70728349678682776329253),
  (7117, 70224859454130169671853), (7128, 69831326419333451992682), (7137, 69510693604880786012217), (7148, 69120453305466132958851),
  (7194, 67508029067001957962533), (7200, 67300019950015564394435), (7204, 67161641618946827384329), (7209, 66988999510434095158999),
  (7221, 66576155504328138589428), (7229, 66302097908267177412341), (7230, 66267906505146186383686), (7236, 66063064756804479713033),
  (7239, 65960840865498111040007), (7240, 65926795393673010955170), (7246, 65722828476062405184249), (7250, 65587141613240041390348),
  (7252, 65519385420260669315250), (7271, 64878596304917513978535), (7275, 64744359415889649441483), (7283, 64476578910939708393081),
  (7285, 64409778050524584562825), (7294, 64109887180785090071838), (7309, 63612656272225719710375), (7312, 63513597312593430665641),
  (7315, 63414667204778638892737), (7321, 63217193164461376485064), (7326, 63053024339783531984178), (7336, 62725756327204038026010),
  (7353, 62172665229921171982929), (7362, 61881511666714978736013), (7366, 61752477928109704724716), (7367, 61720254822706459912684),
  (7384, 61174620298236145278738), (7393, 60887401766315319799083), (7395, 60823729900023529352665), (7398, 60728327303584477624751),
  (7414, 60221641922011255796296), (7419, 60064036464111070798476), (7424, 59906779658768948975450), (7430, 59718531114297150235107),
  (7435, 59562039846786747151147), (7437, 59499540605389490462918), (7440, 59405895871652457633926), (7442, 59343535428533818856021),
  (7451, 59063599508485262585086), (7455, 58939543466738065480215), (7456, 58908564024871921945646), (7461, 58753874058424239757673),
  (7465, 58630370574691784963342), (7466, 58599529188142084774587), (7472, 58414770278919089629891), (7477, 58261183141430027165033),
  (7479, 58199844560786437140985), (7480, 58169195887286452745098), (7496, 57680683490336524153662), (7498, 57619866080975852103557),
  (7499, 57589477897990208869964), (7506, 57377143378290550278734), (7512, 57195674888462612504557), (7523, 56864256876399508051369),
  (7527, 56744149381225611869234), (7537, 56444831057388640896313), (7542, 56295680263670472631622), (7543, 56265890721766292921833),
  (7545, 56206352228524875193271), (7564, 55643431020633376275561), (7566, 55584459259195459811365), (7570, 55466677182727571725867),
  (7574, 55349110194395929014380), (7575, 55319752030422235964009), (7586, 54997697676781078864992), (7588, 54939316549685503288279),
  (7604, 54474192735189224838793), (7606, 54416292520969680376605), (7607, 54387362405098883155438), (7618, 54070009753772799239058),
  (7619, 54041239304000650698428), (7639, 53468615819347547991180), (7659, 52901280607351029547626), (7660, 52873052206968633639263),
  (7670, 52591491144335931923578), (7680, 52311242306580915984101), (7691, 52004480439537162722409), (7696, 51865565722494475380514),
  (7701, 51726977015654611068931), (7702, 51699298361038515353938), (7714, 51368169297065537912388), (7717, 51285679384537322940286),
  (7722, 51148455650912512339586), (7723, 51121049794251700164039), (7739, 50684316004210444204966), (7742, 50602796635195829411361),
  (7744, 50548514880193372913963), (7753, 50304884729816099605540), (7760, 50116115067874877974654), (7783, 49500296614660561959590),
  (7795, 49181684330091386925237), (7806, 48891234119815547374353), (7808, 48838590223695935717594), (7816, 48628522198995526782640),
  (7824, 48419265107388308395743), (7830, 48262853532718932553388), (7862, 47436320796036393483026), (7872, 47180665771724175339836),
  (7874, 47129684895853990840218), (7883, 46900889205741680097061), (7884, 46875529852621806974401), (7895, 46597399149456077823665),
  (7905, 46345858793303223506128), (7910, 46220553990583053960174), (7913, 46145519816949706977039), (7918, 46020710452666971336430),
  (7921, 45945973259906796498740), (7923, 45896210259907509239923), (7924, 45871347289662878076839), (7926, 45821658394030207618790),
  (7934, 45623396313497479469017), (7936, 45573954051860253193747), (7944, 45376677338305370465087), (7947, 45302901449567874076544),
  (7958, 45033334981647324113316), (7965, 44862564686162076439068), (7968, 44789560922252016261028), (8006, 43874340648343993631742),
  (8022, 43494226158718900035954), (8025, 43423298930362304030105), (8107, 41526382759044619725603), (8129, 41031048258371141936901),
  (8130, 41008668588056709476997), (8151, 40541408632440187575255), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1280 : FourthWireRow := ⟨![19456, 14848, 13312, 12544], ![19712, 15104, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1280 : packedRowUnitsInt r1280 = 1195888177889704 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1280) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1280) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1280)]
  decide +kernel

private def r1281 : FourthWireRow := ⟨![19456, 14848, 13568, 12288], ![19712, 15104, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1281 : packedRowUnitsInt r1281 = 961965838071669 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1281) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1281) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1281)]
  decide +kernel

private def r1282 : FourthWireRow := ⟨![19456, 15104, 13312, 12288], ![19712, 15360, 13568, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1282 : packedRowUnitsInt r1282 = 840657440332057 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1282) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1282) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1282)]
  decide +kernel

private def r1283 : FourthWireRow := ⟨![19456, 15360, 12800, 12544], ![19712, 15616, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1283 : packedRowUnitsInt r1283 = 899114313448222 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1283) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1283) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1283)]
  decide +kernel

private def r1284 : FourthWireRow := ⟨![19712, 13824, 13312, 12672], ![19968, 14080, 13440, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1284 : packedRowUnitsInt r1284 = 776447893176902 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1284) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1284) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1284)]
  decide +kernel

private def r1285 : FourthWireRow := ⟨![19712, 13824, 13312, 12800], ![19968, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1285 : packedRowUnitsInt r1285 = 2827655055813050 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1285) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1285) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1285)]
  decide +kernel

private def r1286 : FourthWireRow := ⟨![19712, 13824, 13312, 12928], ![19968, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1286 : packedRowUnitsInt r1286 = 2966373229881299 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1286) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1286) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1286)]
  decide +kernel

private def r1287 : FourthWireRow := ⟨![19712, 13824, 13312, 13056], ![19968, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1287 : packedRowUnitsInt r1287 = 3095996640063920 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1287) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1287) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1287)]
  decide +kernel

private def r1288 : FourthWireRow := ⟨![19712, 13824, 13312, 13184], ![19968, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1288 : packedRowUnitsInt r1288 = 3186431295981781 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1288) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1288) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1288)]
  decide +kernel

private def r1289 : FourthWireRow := ⟨![19712, 13824, 13568, 12800], ![19968, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1289 : packedRowUnitsInt r1289 = 2553114606584754 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1289) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1289) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1289)]
  decide +kernel

private def r1290 : FourthWireRow := ⟨![19712, 13824, 13568, 12928], ![19968, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1290 : packedRowUnitsInt r1290 = 2650441500568640 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1290) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1290) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1290)]
  decide +kernel

private def r1291 : FourthWireRow := ⟨![19712, 13824, 13568, 13056], ![19968, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1291 : packedRowUnitsInt r1291 = 2708820351339939 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1291) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1291) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1291)]
  decide +kernel

private def r1292 : FourthWireRow := ⟨![19712, 13824, 13568, 13184], ![19968, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1292 : packedRowUnitsInt r1292 = 2717691390478378 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1292) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1292) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1292)]
  decide +kernel

private def r1293 : FourthWireRow := ⟨![19712, 13824, 13696, 12544], ![19968, 14080, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1293 : packedRowUnitsInt r1293 = 1233605776125838 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1293) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1293) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1293)]
  decide +kernel

private def r1294 : FourthWireRow := ⟨![19712, 14080, 13440, 12544], ![19968, 14336, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1294 : packedRowUnitsInt r1294 = 1158413219625302 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1294) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1294) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1294)]
  decide +kernel

private def r1295 : FourthWireRow := ⟨![19712, 14080, 13568, 12544], ![19968, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1295 : packedRowUnitsInt r1295 = 2101082071153447 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1295) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1295) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1295)]
  decide +kernel

private def r1296 : FourthWireRow := ⟨![19712, 14080, 13824, 12416], ![19968, 14336, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1296 : packedRowUnitsInt r1296 = 945899452021568 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1296) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1296) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1296)]
  decide +kernel

private def r1297 : FourthWireRow := ⟨![19712, 14080, 13824, 12544], ![19968, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1297 : packedRowUnitsInt r1297 = 1860670562777401 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1297) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1297) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1297)]
  decide +kernel

private def r1298 : FourthWireRow := ⟨![19712, 14336, 13184, 12544], ![19968, 14592, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1298 : packedRowUnitsInt r1298 = 1085348469338055 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1298) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1298) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1298)]
  decide +kernel

private def r1299 : FourthWireRow := ⟨![19712, 14336, 13312, 12544], ![19968, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1299 : packedRowUnitsInt r1299 = 3463118803135789 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1299) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1299) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1299)]
  decide +kernel

private def r1300 : FourthWireRow := ⟨![19712, 14336, 13312, 12800], ![19968, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1300 : packedRowUnitsInt r1300 = 3612270066888617 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1300) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1300) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1300)]
  decide +kernel

private def r1301 : FourthWireRow := ⟨![19712, 14336, 13312, 13056], ![19968, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1301 : packedRowUnitsInt r1301 = 3408294866694887 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1301) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1301) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1301)]
  decide +kernel

private def r1302 : FourthWireRow := ⟨![19712, 14336, 13568, 12416], ![19968, 14592, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1302 : packedRowUnitsInt r1302 = 876159818646529 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1302) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1302) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1302)]
  decide +kernel

private def r1303 : FourthWireRow := ⟨![19712, 14336, 13824, 12416], ![19968, 14592, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1303 : packedRowUnitsInt r1303 = 756922424269728 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1303) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1303) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1303)]
  decide +kernel

private def r1304 : FourthWireRow := ⟨![19712, 14336, 13824, 12544], ![19968, 14592, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1304 : packedRowUnitsInt r1304 = 1402055860023565 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1304) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1304) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1304)]
  decide +kernel

private def r1305 : FourthWireRow := ⟨![19712, 14336, 13824, 12800], ![19968, 14592, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1305 : packedRowUnitsInt r1305 = 1261645937491618 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1305) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1305) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1305)]
  decide +kernel

private def r1306 : FourthWireRow := ⟨![19712, 14336, 14080, 12288], ![19968, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1306 : packedRowUnitsInt r1306 = 1867413026213628 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1306) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1306) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1306)]
  decide +kernel

private def r1307 : FourthWireRow := ⟨![19712, 14592, 12928, 12544], ![19968, 14848, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1307 : packedRowUnitsInt r1307 = 1014496322966883 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1307) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1307) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1307)]
  decide +kernel

private def r1308 : FourthWireRow := ⟨![19712, 14592, 13056, 12544], ![19968, 14848, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1308 : packedRowUnitsInt r1308 = 1809508066889765 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1308) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1308) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1308)]
  decide +kernel

private def r1309 : FourthWireRow := ⟨![19712, 14592, 13312, 12416], ![19968, 14848, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1309 : packedRowUnitsInt r1309 = 1413578157854700 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1309) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1309) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1309)]
  decide +kernel

private def r1310 : FourthWireRow := ⟨![19712, 14592, 13312, 12544], ![19968, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1310 : packedRowUnitsInt r1310 = 2650515173618244 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1310) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1310) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1310)]
  decide +kernel

private def r1311 : FourthWireRow := ⟨![19712, 14592, 13312, 12800], ![19968, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1311 : packedRowUnitsInt r1311 = 1518022846045765 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1311) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1311) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1311)]
  decide +kernel

private def r1312 : FourthWireRow := ⟨![19712, 14592, 13824, 12288], ![19968, 14848, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1312 : packedRowUnitsInt r1312 = 1001483231141390 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1312) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1312) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1312)]
  decide +kernel

private def r1313 : FourthWireRow := ⟨![19712, 14848, 13056, 12416], ![19968, 15360, 13312, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1313 : packedRowUnitsInt r1313 = 1230950582591755 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1313) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1313) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1313)]
  decide +kernel

private def r1314 : FourthWireRow := ⟨![19712, 14848, 13056, 12800], ![19968, 15104, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1314 : packedRowUnitsInt r1314 = 1328151896150816 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1314) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1314) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1314)]
  decide +kernel

private def r1315 : FourthWireRow := ⟨![19712, 14848, 13312, 12544], ![19968, 15104, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1315 : packedRowUnitsInt r1315 = 1085505941591249 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1315) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1315) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1315)]
  decide +kernel

private def r1316 : FourthWireRow := ⟨![19712, 14848, 13568, 12288], ![19968, 15104, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1316 : packedRowUnitsInt r1316 = 874686612783041 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1316) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1316) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1316)]
  decide +kernel

private def r1317 : FourthWireRow := ⟨![19968, 13312, 13056, 12800], ![20480, 13824, 13312, 12864], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1317 : packedRowUnitsInt r1317 = 3302358912328401 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1317) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1317) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1317)]
  decide +kernel

private def r1318 : FourthWireRow := ⟨![19968, 13312, 13056, 12864], ![20480, 13824, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1318 : packedRowUnitsInt r1318 = 3508983869472426 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1318) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1318) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1318)]
  decide +kernel

private def r1319 : FourthWireRow := ⟨![19968, 13312, 13056, 12928], ![20480, 13568, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1319 : packedRowUnitsInt r1319 = 3839025637842778 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1319) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1319) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1319)]
  decide +kernel

private def r1320 : FourthWireRow := ⟨![19968, 13568, 13056, 12928], ![20480, 13824, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1320 : packedRowUnitsInt r1320 = 3780284761473656 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1320) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1320) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1320)]
  decide +kernel

private def r1321 : FourthWireRow := ⟨![19968, 13568, 13312, 12672], ![20224, 13824, 13440, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1321 : packedRowUnitsInt r1321 = 809463244887954 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1321) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1321) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1321)]
  decide +kernel

private def r1322 : FourthWireRow := ⟨![19968, 13568, 13312, 12800], ![20480, 13824, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1322 : packedRowUnitsInt r1322 = 3412262067370983 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1322) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1322) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1322)]
  decide +kernel

private def r1323 : FourthWireRow := ⟨![19968, 13568, 13312, 12928], ![20480, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1323 : packedRowUnitsInt r1323 = 3675238945378756 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1323) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1323) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1323)]
  decide +kernel

private def r1324 : FourthWireRow := ⟨![19968, 13568, 13312, 13056], ![20480, 13824, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1324 : packedRowUnitsInt r1324 = 3866583065005580 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1324) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1324) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1324)]
  decide +kernel

private def r1325 : FourthWireRow := ⟨![19968, 13568, 13312, 13184], ![20480, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1325 : packedRowUnitsInt r1325 = 4040061563405643 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1325) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1325) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1325)]
  decide +kernel

private def r1326 : FourthWireRow := ⟨![19968, 13568, 13440, 12544], ![20224, 13824, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1326 : packedRowUnitsInt r1326 = 1432283650432300 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1326) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1326) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1326)]
  decide +kernel

private def r1327 : FourthWireRow := ⟨![19968, 13824, 13056, 12800], ![20480, 14080, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1327 : packedRowUnitsInt r1327 = 3226879203789358 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1327) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1327) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1327)]
  decide +kernel

private def r1328 : FourthWireRow := ⟨![19968, 13824, 13056, 12928], ![20480, 14080, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1328 : packedRowUnitsInt r1328 = 3470556286340317 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1328) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1328) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1328)]
  decide +kernel

private def r1329 : FourthWireRow := ⟨![19968, 13824, 13184, 12544], ![20224, 14080, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1329 : packedRowUnitsInt r1329 = 1355830724746580 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1329) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1329) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1329)]
  decide +kernel

private def r1330 : FourthWireRow := ⟨![19968, 13824, 13312, 12544], ![20224, 14080, 13824, 12672], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1330 : packedRowUnitsInt r1330 = 2491825331215165 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1330) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1330) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1330)]
  decide +kernel

private def r1331 : FourthWireRow := ⟨![19968, 13824, 13312, 12672], ![20224, 14080, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1331 : packedRowUnitsInt r1331 = 2680878030056825 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1331) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1331) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1331)]
  decide +kernel

private def r1332 : FourthWireRow := ⟨![19968, 13824, 13312, 12800], ![20224, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1332 : packedRowUnitsInt r1332 = 2753401198828855 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1332) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1332) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1332)]
  decide +kernel

private def r1333 : FourthWireRow := ⟨![19968, 13824, 13312, 12928], ![20224, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1333 : packedRowUnitsInt r1333 = 2873307217671611 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1333) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1333) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1333)]
  decide +kernel

private def r1334 : FourthWireRow := ⟨![19968, 13824, 13312, 13056], ![20224, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1334 : packedRowUnitsInt r1334 = 2979174792104897 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1334) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1334) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1334)]
  decide +kernel

private def r1335 : FourthWireRow := ⟨![19968, 13824, 13312, 13184], ![20224, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1335 : packedRowUnitsInt r1335 = 3043021444941278 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1335) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1335) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1335)]
  decide +kernel

private def r1336 : FourthWireRow := ⟨![19968, 13824, 13568, 12800], ![20224, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1336 : packedRowUnitsInt r1336 = 2460956564314556 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1336) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1336) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1336)]
  decide +kernel

private def r1337 : FourthWireRow := ⟨![19968, 13824, 13568, 12928], ![20224, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1337 : packedRowUnitsInt r1337 = 2535739818373302 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1337) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1337) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1337)]
  decide +kernel

private def r1338 : FourthWireRow := ⟨![19968, 13824, 13568, 13056], ![20224, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1338 : packedRowUnitsInt r1338 = 2567314375652028 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1338) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1338) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1338)]
  decide +kernel

private def r1339 : FourthWireRow := ⟨![19968, 13824, 13568, 13184], ![20224, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1339 : packedRowUnitsInt r1339 = 2546155303873727 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1339) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1339) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1339)]
  decide +kernel

private def r1340 : FourthWireRow := ⟨![19968, 13824, 13568, 13312], ![20224, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1340 : packedRowUnitsInt r1340 = 4484652139033874 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1340) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1340) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1340)]
  decide +kernel

private def r1341 : FourthWireRow := ⟨![19968, 14080, 12928, 12544], ![20224, 14336, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1341 : packedRowUnitsInt r1341 = 1281447131528529 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1341) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1341) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1341)]
  decide +kernel

private def r1342 : FourthWireRow := ⟨![19968, 14080, 13056, 12544], ![20224, 14336, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1342 : packedRowUnitsInt r1342 = 2471744278832292 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1342) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1342) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1342)]
  decide +kernel

private def r1343 : FourthWireRow := ⟨![19968, 14080, 13056, 12800], ![20480, 14336, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1343 : packedRowUnitsInt r1343 = 2816380382694227 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1343) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1343) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1343)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1280, r1281, r1282, r1283, r1284, r1285, r1286, r1287, r1288, r1289, r1290, r1291, r1292, r1293, r1294, r1295, r1296, r1297, r1298, r1299, r1300, r1301, r1302, r1303, r1304, r1305, r1306, r1307, r1308, r1309, r1310, r1311, r1312, r1313, r1314, r1315, r1316, r1317, r1318, r1319, r1320, r1321, r1322, r1323, r1324, r1325, r1326, r1327, r1328, r1329, r1330, r1331, r1332, r1333, r1334, r1335, r1336, r1337, r1338, r1339, r1340, r1341, r1342, r1343]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1280 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1280).take 64 := by
  have h := decode_archiveBlock 1280 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1280_1344 :
    (((originalFourthWireRows.drop 1280).take 64).map packedRowUnitsInt).sum = 144046206861265793 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1280, q1281, q1282, q1283, q1284, q1285, q1286, q1287, q1288, q1289, q1290, q1291, q1292, q1293, q1294, q1295, q1296, q1297, q1298, q1299, q1300, q1301, q1302, q1303, q1304, q1305, q1306, q1307, q1308, q1309, q1310, q1311, q1312, q1313, q1314, q1315, q1316, q1317, q1318, q1319, q1320, q1321, q1322, q1323, q1324, q1325, q1326, q1327, q1328, q1329, q1330, q1331, q1332, q1333, q1334, q1335, q1336, q1337, q1338, q1339, q1340, q1341, q1342, q1343]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
