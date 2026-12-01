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
  (5468, 152990684042678295242885), (5565, 146623478375541961299123), (5661, 140531103223023486295561), (5758, 134581065973805156965459),
  (5798, 132186411892388646418902), (5869, 128019116683780617266249), (5876, 127613960468033831204723), (5898, 126347217296840067095632),
  (5918, 125204290417619901210417), (5940, 123956539716707389890802), (5948, 123505260595673913896567), (5987, 121323859116977932226462),
  (6007, 120217083724649905757319), (6026, 119173062909227451660503), (6046, 118081858694010948972454), (6057, 117485075984330382026699),
  (6066, 116998576827214121781193), (6081, 116191289044487382589641), (6105, 114908804113206513271110), (6115, 114377753893923758589603),
  (6174, 111283965557112362048342), (6184, 110766227403728348138317), (6223, 108765243878673304406483), (6237, 108053967796178489965814),
  (6289, 105444282603431195727516), (6302, 104799733883962172766482), (6338, 103031119432835251862084), (6341, 102884810428839137450231),
  (6385, 100757818026286151948293), (6398, 100136115687697687244466), (6418, 99185602356592390686151), (6446, 97866939657287020151241),
  (6476, 96469589649783931974603), (6492, 95730851929164495510878), (6499, 95409072942484037675774), (6526, 94175980162614881268149),
  (6546, 93270787533990815724935), (6552, 93000585946612625027253), (6576, 91926012095864959882814), (6586, 91481206006275221659548),
  (6632, 89457167771131755493092), (6636, 89282869140317850809646), (6646, 88848309725271695773689), (6677, 87511911882719919164184),
  (6696, 86700813101519538807149), (6707, 86233988495361412433733), (6727, 85390377822766033268448), (6747, 84553398088074996626393),
  (6766, 83764378501361208531575), (6768, 83681668984560797401788), (6790, 82776187853430241497658), (6798, 82448881913513763458595),
  (6800, 82367218313091321438847), (6807, 82081908059597462399260), (6817, 81675702287451253655068), (6819, 81594655686333751756852),
  (6851, 80306697074113813706824), (6865, 79748395266857056640059), (6867, 79668894219743825096578), (6872, 79470421492723318315084),
  (6880, 79153695753863892294141), (6887, 78877397931120648848326), (6900, 78366341583283314353311), (6923, 77468727538963541571870),
  (6933, 77081065981302510611925), (6943, 76694977768604161092927), (6961, 76003971190469449993845), (6964, 75889296169822486350453),
  (6966, 75812924218405315040038), (6968, 75736614680239428563226), (6980, 75280066374069764177897), (6984, 75128381491461465040157),
  (6986, 75052632263184537929901), (6988, 74976945135326342134263), (7006, 74298550366034736674795), (7015, 73961231253854694394077),
  (7038, 73104858731108068633006), (7046, 72808892592592377333325), (7066, 72073255125151473409554), (7067, 72036633284966694876175),
  (7068, 72000026658123434320287), (7097, 70945035241063802651190), (7099, 70872746360940732748223), (7107, 70584194233235305814045),
  (7108, 70548193036952954270898), (7117, 70224859454130169671853), (7128, 69831326419333451992682), (7138, 69475142537271139221492),
  (7148, 69120453305466132958851), (7163, 68591213811875657079223), (7168, 68415543959319955961856), (7174, 68205229667412482699923),
  (7189, 67681775318352966933298), (7199, 67334651319285731931726), (7210, 66954515159711832639436), (7229, 66302097908267177412341),
  (7230, 66267906505146186383686), (7242, 65858748166325779126939), (7245, 65756786562068478664784), (7250, 65587141613240041390348),
  (7261, 65215201380968929617558), (7269, 64945801508337347732020), (7271, 64878596304917513978535), (7281, 64543437449235753285804),
  (7291, 64209721252434710094962), (7294, 64109887180785090071838), (7316, 63381719119478812419083), (7325, 63085829555360617175145),
  (7336, 62725756327204038026010), (7357, 62043122063272738624972), (7361, 61913805447946962205529), (7373, 61527212689293883275776),
  (7377, 61398800060005325908306), (7383, 61206603752773028510918), (7389, 61014913947361165481425), (7394, 60855558817346974350113),
  (7409, 60379596458888708607433), (7414, 60221641922011255796296), (7417, 60127036785099266693097), (7419, 60064036464111070798476),
  (7435, 59562039846786747151147), (7440, 59405895871652457633926), (7445, 59250098765195325906113), (7455, 58939543466738065480215),
  (7466, 58599529188142084774587), (7472, 58414770278919089629891), (7476, 58291873055269839984067), (7482, 58107939757197209373911),
  (7483, 58077332293917839338476), (7498, 57619866080975852103557), (7501, 57528742558771591052505), (7503, 57468061899719340970369),
  (7513, 57165477876849149389993), (7524, 56834209615152667265091), (7527, 56744149381225611869234), (7529, 56684177150452197790462),
  (7545, 56206352228524875193271), (7554, 55939098103882874447142), (7564, 55643431020633376275561), (7566, 55584459259195459811365),
  (7578, 55231758085931294989111), (7585, 55026908325259924941724), (7597, 54677263639440557890285), (7607, 54387362405098883155438),
  (7616, 54127590520034786501097), (7617, 54098793491380869386296), (7618, 54070009753772799239058), (7619, 54041239304000650698428),
  (7628, 53782902679507400832570), (7639, 53468615819347547991180), (7648, 53212662075242442168498), (7649, 53184288772705273229963),
  (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7680, 52311242306580915984101), (7686, 52143721558983999611557),
  (7691, 52004480439537162722409), (7696, 51865565722494475380514), (7701, 51726977015654611068931), (7712, 51423227487504155493032),
  (7722, 51148455650912512339586), (7743, 50575649310655546769157), (7752, 50331903252565678809162), (7760, 50116115067874877974654),
  (7764, 50008529273740986936835), (7766, 49954813365112330714433), (7767, 49927974647155259340438), (7775, 49713726171009053092788),
  (7781, 49553577315722383123236), (7783, 49500296614660561959590), (7787, 49393888441881629818270), (7802, 48996674349803692231816),
  (7837, 48080947916171009380618), (7848, 47796343978575675301348), (7853, 47667481771390865357331), (7858, 47538933551810014977503),
  (7863, 47410698946075331894732), (7865, 47359492832041765839450), (7869, 47257230864035714321893), (7879, 47002451349198054706025),
  (7892, 46673103596708159005155), (7915, 46095558947165155116476), (7926, 45821658394030207618790), (7936, 45573954051860253193747),
  (7947, 45302901449567874076544), (7957, 45057779715467342358798), (7966, 44838217872208622112063), (7976, 44595421737605609768999),
  (7984, 44402063228271873813924), (7987, 44329754753798482521988), (8029, 43328898086404247721831), (8064, 42511092299684281623817),
  (8067, 42441677373368872587721), (8087, 41981653488216006411494), (8088, 41958777250075662683484), (8171, 40101198879717338494515),
  (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1152 : FourthWireRow := ⟨![18944, 13824, 13568, 12928], ![19200, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1152 : packedRowUnitsInt r1152 = 2953123866080842 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1152) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1152) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1152)]
  decide +kernel

private def r1153 : FourthWireRow := ⟨![18944, 13824, 13568, 13056], ![19200, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1153 : packedRowUnitsInt r1153 = 3084778836489908 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1153) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1153) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1153)]
  decide +kernel

private def r1154 : FourthWireRow := ⟨![18944, 13824, 13568, 13184], ![19200, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1154 : packedRowUnitsInt r1154 = 3176835580951010 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1154) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1154) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1154)]
  decide +kernel

private def r1155 : FourthWireRow := ⟨![18944, 13824, 13568, 13312], ![19456, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1155 : packedRowUnitsInt r1155 = 3602459854474274 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1155) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1155) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1155)]
  decide +kernel

private def r1156 : FourthWireRow := ⟨![18944, 13824, 13568, 13440], ![19456, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1156 : packedRowUnitsInt r1156 = 3633774251390370 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1156) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1156) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1156)]
  decide +kernel

private def r1157 : FourthWireRow := ⟨![18944, 14080, 13056, 12800], ![19456, 14336, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1157 : packedRowUnitsInt r1157 = 3068909589446649 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1157) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1157) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1157)]
  decide +kernel

private def r1158 : FourthWireRow := ⟨![18944, 14080, 13056, 12928], ![19456, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1158 : packedRowUnitsInt r1158 = 3267793835309125 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1158) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1158) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1158)]
  decide +kernel

private def r1159 : FourthWireRow := ⟨![18944, 14080, 13568, 13312], ![19456, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1159 : packedRowUnitsInt r1159 = 2780476790488640 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1159) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1159) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1159)]
  decide +kernel

private def r1160 : FourthWireRow := ⟨![18944, 14080, 13568, 13440], ![19456, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1160 : packedRowUnitsInt r1160 = 2681498649103279 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1160) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1160) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1160)]
  decide +kernel

private def r1161 : FourthWireRow := ⟨![18944, 14080, 13696, 12544], ![19200, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1161 : packedRowUnitsInt r1161 = 1151492251221205 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1161) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1161) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1161)]
  decide +kernel

private def r1162 : FourthWireRow := ⟨![18944, 14080, 13824, 12544], ![19200, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1162 : packedRowUnitsInt r1162 = 2089743633561145 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1162) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1162) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1162)]
  decide +kernel

private def r1163 : FourthWireRow := ⟨![18944, 14080, 13824, 12800], ![19456, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1163 : packedRowUnitsInt r1163 = 4315670919598684 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1163) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1163) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1163)]
  decide +kernel

private def r1164 : FourthWireRow := ⟨![18944, 14080, 13824, 13056], ![19456, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1164 : packedRowUnitsInt r1164 = 4310285323708241 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1164) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1164) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1164)]
  decide +kernel

private def r1165 : FourthWireRow := ⟨![18944, 14080, 13824, 13312], ![19200, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1165 : packedRowUnitsInt r1165 = 2080415051997556 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1165) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1165) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1165)]
  decide +kernel

private def r1166 : FourthWireRow := ⟨![18944, 14080, 13824, 13568], ![19200, 14208, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1166 : packedRowUnitsInt r1166 = 959004621014341 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1166) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1166) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1166)]
  decide +kernel

private def r1167 : FourthWireRow := ⟨![18944, 14336, 13056, 12800], ![19456, 14592, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1167 : packedRowUnitsInt r1167 = 2676573225998950 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1167) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1167) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1167)]
  decide +kernel

private def r1168 : FourthWireRow := ⟨![18944, 14336, 13056, 12928], ![19456, 14592, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1168 : packedRowUnitsInt r1168 = 2826956175715344 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1168) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1168) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1168)]
  decide +kernel

private def r1169 : FourthWireRow := ⟨![18944, 14336, 13312, 12800], ![19200, 14592, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1169 : packedRowUnitsInt r1169 = 2257951743255975 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1169) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1169) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1169)]
  decide +kernel

private def r1170 : FourthWireRow := ⟨![18944, 14336, 13312, 12928], ![19200, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1170 : packedRowUnitsInt r1170 = 2323811939474730 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1170) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1170) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1170)]
  decide +kernel

private def r1171 : FourthWireRow := ⟨![18944, 14336, 13312, 13056], ![19200, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1171 : packedRowUnitsInt r1171 = 4352815500552993 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1171) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1171) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1171)]
  decide +kernel

private def r1172 : FourthWireRow := ⟨![18944, 14336, 13440, 12544], ![19200, 14592, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1172 : packedRowUnitsInt r1172 = 1078586422899688 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1172) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1172) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1172)]
  decide +kernel

private def r1173 : FourthWireRow := ⟨![18944, 14336, 13568, 12544], ![19200, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1173 : packedRowUnitsInt r1173 = 1941411697256175 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1173) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1173) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1173)]
  decide +kernel

private def r1174 : FourthWireRow := ⟨![18944, 14336, 13568, 13312], ![19200, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1174 : packedRowUnitsInt r1174 = 1787068513999655 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1174) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1174) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1174)]
  decide +kernel

private def r1175 : FourthWireRow := ⟨![18944, 14336, 13824, 12416], ![19200, 14592, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1175 : packedRowUnitsInt r1175 = 1536461957743935 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1175) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1175) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1175)]
  decide +kernel

private def r1176 : FourthWireRow := ⟨![18944, 14336, 13824, 12544], ![19200, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1176 : packedRowUnitsInt r1176 = 2930507612995278 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1176) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1176) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1176)]
  decide +kernel

private def r1177 : FourthWireRow := ⟨![18944, 14336, 13824, 12800], ![19200, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1177 : packedRowUnitsInt r1177 = 2816731632132478 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1177) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1177) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1177)]
  decide +kernel

private def r1178 : FourthWireRow := ⟨![18944, 14336, 14080, 12800], ![19200, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1178 : packedRowUnitsInt r1178 = 1257273344248404 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1178) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1178) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1178)]
  decide +kernel

private def r1179 : FourthWireRow := ⟨![18944, 14592, 13056, 12800], ![19456, 14848, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1179 : packedRowUnitsInt r1179 = 2249263297613449 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1179) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1179) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1179)]
  decide +kernel

private def r1180 : FourthWireRow := ⟨![18944, 14592, 13056, 12928], ![19456, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1180 : packedRowUnitsInt r1180 = 2315614235912833 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1180) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1180) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1180)]
  decide +kernel

private def r1181 : FourthWireRow := ⟨![18944, 14592, 13184, 12544], ![19200, 14848, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1181 : packedRowUnitsInt r1181 = 1007509764886229 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1181) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1181) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1181)]
  decide +kernel

private def r1182 : FourthWireRow := ⟨![18944, 14592, 13312, 12544], ![19200, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1182 : packedRowUnitsInt r1182 = 3164032206106722 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1182) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1182) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1182)]
  decide +kernel

private def r1183 : FourthWireRow := ⟨![18944, 14592, 13312, 12800], ![19200, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1183 : packedRowUnitsInt r1183 = 3237966643356696 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1183) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1183) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1183)]
  decide +kernel

private def r1184 : FourthWireRow := ⟨![18944, 14592, 13312, 13056], ![19200, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1184 : packedRowUnitsInt r1184 = 1822751424500226 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1184) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1184) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1184)]
  decide +kernel

private def r1185 : FourthWireRow := ⟨![18944, 14592, 13568, 12416], ![19200, 14848, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1185 : packedRowUnitsInt r1185 = 803233505769182 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1185) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1185) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1185)]
  decide +kernel

private def r1186 : FourthWireRow := ⟨![18944, 14592, 13824, 12544], ![19200, 14848, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1186 : packedRowUnitsInt r1186 = 1235418218421842 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1186) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1186) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1186)]
  decide +kernel

private def r1187 : FourthWireRow := ⟨![18944, 14592, 14080, 12288], ![19200, 14848, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1187 : packedRowUnitsInt r1187 = 995571987898747 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1187) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1187) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1187)]
  decide +kernel

private def r1188 : FourthWireRow := ⟨![18944, 14848, 12928, 12544], ![19200, 15104, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1188 : packedRowUnitsInt r1188 = 938694428772910 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1188) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1188) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1188)]
  decide +kernel

private def r1189 : FourthWireRow := ⟨![18944, 14848, 13056, 12544], ![19200, 15104, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1189 : packedRowUnitsInt r1189 = 1657663466501340 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1189) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1189) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1189)]
  decide +kernel

private def r1190 : FourthWireRow := ⟨![18944, 14848, 13056, 12800], ![19200, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1190 : packedRowUnitsInt r1190 = 2733137312308507 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1190) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1190) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1190)]
  decide +kernel

private def r1191 : FourthWireRow := ⟨![18944, 14848, 13312, 12416], ![19200, 15360, 13568, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1191 : packedRowUnitsInt r1191 = 1222612784654438 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1191) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1191) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1191)]
  decide +kernel

private def r1192 : FourthWireRow := ⟨![18944, 14848, 13312, 12544], ![19200, 15360, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1192 : packedRowUnitsInt r1192 = 2222195105209237 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1192) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1192) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1192)]
  decide +kernel

private def r1193 : FourthWireRow := ⟨![18944, 14848, 13312, 12800], ![19200, 15104, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1193 : packedRowUnitsInt r1193 = 1321759170532668 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1193) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1193) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1193)]
  decide +kernel

private def r1194 : FourthWireRow := ⟨![18944, 14848, 13568, 12544], ![19200, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1194 : packedRowUnitsInt r1194 = 1079595282707552 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1194) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1194) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1194)]
  decide +kernel

private def r1195 : FourthWireRow := ⟨![18944, 14848, 13824, 12288], ![19200, 15104, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1195 : packedRowUnitsInt r1195 = 869217622140385 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1195) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1195) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1195)]
  decide +kernel

private def r1196 : FourthWireRow := ⟨![18944, 15104, 12800, 12544], ![19200, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1196 : packedRowUnitsInt r1196 = 2626363969919786 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1196) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1196) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1196)]
  decide +kernel

private def r1197 : FourthWireRow := ⟨![18944, 15360, 12800, 12544], ![19200, 15616, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1197 : packedRowUnitsInt r1197 = 1110677891468141 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1197) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1197) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1197)]
  decide +kernel

private def r1198 : FourthWireRow := ⟨![19200, 13824, 13312, 12800], ![19456, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1198 : packedRowUnitsInt r1198 = 2960063119382797 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1198) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1198) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1198)]
  decide +kernel

private def r1199 : FourthWireRow := ⟨![19200, 13824, 13312, 12928], ![19456, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1199 : packedRowUnitsInt r1199 = 3133296162615966 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1199) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1199) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1199)]
  decide +kernel

private def r1200 : FourthWireRow := ⟨![19200, 13824, 13312, 13056], ![19456, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1200 : packedRowUnitsInt r1200 = 3308286717493800 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1200) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1200) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1200)]
  decide +kernel

private def r1201 : FourthWireRow := ⟨![19200, 13824, 13312, 13184], ![19456, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1201 : packedRowUnitsInt r1201 = 3448653120924302 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1201) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1201) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1201)]
  decide +kernel

private def r1202 : FourthWireRow := ⟨![19200, 13824, 13568, 12800], ![19456, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1202 : packedRowUnitsInt r1202 = 2718009523797519 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1202) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1202) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1202)]
  decide +kernel

private def r1203 : FourthWireRow := ⟨![19200, 13824, 13568, 12928], ![19456, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1203 : packedRowUnitsInt r1203 = 2859317503283526 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1203) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1203) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1203)]
  decide +kernel

private def r1204 : FourthWireRow := ⟨![19200, 13824, 13568, 13056], ![19456, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1204 : packedRowUnitsInt r1204 = 2966877622548143 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1204) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1204) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1204)]
  decide +kernel

private def r1205 : FourthWireRow := ⟨![19200, 13824, 13568, 13184], ![19456, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1205 : packedRowUnitsInt r1205 = 3032591050109377 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1205) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1205) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1205)]
  decide +kernel

private def r1206 : FourthWireRow := ⟨![19200, 14080, 13696, 12544], ![19456, 14336, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1206 : packedRowUnitsInt r1206 = 1121108581461394 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1206) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1206) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1206)]
  decide +kernel

private def r1207 : FourthWireRow := ⟨![19200, 14080, 13824, 12544], ![19456, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1207 : packedRowUnitsInt r1207 = 2018674483811958 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1207) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1207) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1207)]
  decide +kernel

private def r1208 : FourthWireRow := ⟨![19200, 14080, 13824, 13312], ![19456, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1208 : packedRowUnitsInt r1208 = 1843688173073029 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1208) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1208) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1208)]
  decide +kernel

private def r1209 : FourthWireRow := ⟨![19200, 14336, 13312, 12800], ![19456, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1209 : packedRowUnitsInt r1209 = 4047602170063042 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1209) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1209) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1209)]
  decide +kernel

private def r1210 : FourthWireRow := ⟨![19200, 14336, 13312, 13056], ![19456, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1210 : packedRowUnitsInt r1210 = 4055558380449439 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1210) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1210) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1210)]
  decide +kernel

private def r1211 : FourthWireRow := ⟨![19200, 14336, 13440, 12544], ![19456, 14592, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1211 : packedRowUnitsInt r1211 = 1046886576598412 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1211) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1211) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1211)]
  decide +kernel

private def r1212 : FourthWireRow := ⟨![19200, 14336, 13568, 12544], ![19456, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1212 : packedRowUnitsInt r1212 = 1867752264232587 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1212) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1212) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1212)]
  decide +kernel

private def r1213 : FourthWireRow := ⟨![19200, 14336, 13568, 13312], ![19456, 14592, 13696, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1213 : packedRowUnitsInt r1213 = 886929915929027 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1213) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1213) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1213)]
  decide +kernel

private def r1214 : FourthWireRow := ⟨![19200, 14336, 13824, 12416], ![19456, 14848, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1214 : packedRowUnitsInt r1214 = 1403540893466937 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1214) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1214) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1214)]
  decide +kernel

private def r1215 : FourthWireRow := ⟨![19200, 14336, 13824, 12544], ![19456, 14848, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1215 : packedRowUnitsInt r1215 = 2604421430544454 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1215) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1215) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1215)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1152, r1153, r1154, r1155, r1156, r1157, r1158, r1159, r1160, r1161, r1162, r1163, r1164, r1165, r1166, r1167, r1168, r1169, r1170, r1171, r1172, r1173, r1174, r1175, r1176, r1177, r1178, r1179, r1180, r1181, r1182, r1183, r1184, r1185, r1186, r1187, r1188, r1189, r1190, r1191, r1192, r1193, r1194, r1195, r1196, r1197, r1198, r1199, r1200, r1201, r1202, r1203, r1204, r1205, r1206, r1207, r1208, r1209, r1210, r1211, r1212, r1213, r1214, r1215]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1152 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1152).take 64 := by
  have h := decode_archiveBlock 1152 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1152_1216 :
    (((originalFourthWireRows.drop 1152).take 64).map packedRowUnitsInt).sum = 148878948829575473 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1152, q1153, q1154, q1155, q1156, q1157, q1158, q1159, q1160, q1161, q1162, q1163, q1164, q1165, q1166, q1167, q1168, q1169, q1170, q1171, q1172, q1173, q1174, q1175, q1176, q1177, q1178, q1179, q1180, q1181, q1182, q1183, q1184, q1185, q1186, q1187, q1188, q1189, q1190, q1191, q1192, q1193, q1194, q1195, q1196, q1197, q1198, q1199, q1200, q1201, q1202, q1203, q1204, q1205, q1206, q1207, q1208, q1209, q1210, q1211, q1212, q1213, q1214, q1215]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
