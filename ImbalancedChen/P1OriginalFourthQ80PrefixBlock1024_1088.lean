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
  (5565, 146623478375541961299123), (5681, 139287541989237173732012), (5797, 132245863749341362901740), (5896, 126461962672091127970265),
  (5913, 125489251692169240901861), (5938, 124069563164131577842073), (5974, 122047576504444928244143), (6016, 119721649177575942866132),
  (6046, 118081858694010948972454), (6057, 117485075984330382026699), (6125, 113848648120844194392357), (6154, 112325189567075707399056),
  (6164, 111803617917146474507933), (6174, 111283965557112362048342), (6184, 110766227403728348138317), (6204, 109736473468962642596895),
  (6218, 109020167873087819769653), (6249, 107447239911276867001309), (6263, 106742805561926931220056), (6302, 104799733883962172766482),
  (6312, 104306055949619708076646), (6322, 103814223780915683873068), (6374, 101286263705858544458788), (6379, 101045789100269383697477),
  (6388, 100614077012476744816718), (6406, 99755046218949714207817), (6413, 99422555993601410946032), (6420, 99090946604319302845871),
  (6460, 97212854474546988294236), (6468, 96840654997958660044398), (6479, 96330732056065342864391), (6486, 96007349247188284804618),
  (6546, 93270787533990815724935), (6572, 92104416785714986791448), (6574, 92015179958532969774784), (6577, 91881454015108806706579),
  (6626, 89719125373059657951214), (6637, 89239336913927664513395), (6656, 88415442776377413124320), (6667, 87941238754600732722786),
  (6687, 87084264076153423577550), (6691, 86913674129415379200082), (6707, 86233988495361412433733), (6727, 85390377822766033268448),
  (6741, 84803797772484263869154), (6756, 84178911550004538214732), (6762, 83929994527472551000693), (6787, 82899196636651239278252),
  (6810, 81959875964106992604859), (6819, 81594655686333751756852), (6827, 81271116696410006290857), (6841, 80707410957952862025976),
  (6842, 80667267171209939217697), (6847, 80466789646872013537984), (6853, 80226747180393000751294), (6857, 80067040015591014478718),
  (6869, 79589457163845936233548), (6892, 78680519937258207261316), (6900, 78366341583283314353311), (6915, 77779992260946523016694),
  (6925, 77391069169450602079709), (6933, 77081065981302510611925), (6940, 76810639266909520474726), (6943, 76694977768604161092927),
  (6948, 76502522429388514772429), (6951, 76387237346914418497991), (6953, 76310458943302259430853), (6964, 75889296169822486350453),
  (6974, 75508060231627875173050), (6981, 75242121840405647223222), (6986, 75052632263184537929901), (7018, 73849069115287127254961),
  (7028, 73476195799677258128703), (7032, 73327476837968379106597), (7062, 72219894695340663996802), (7066, 72073255125151473409554),
  (7068, 72000026658123434320287), (7076, 71707720867961876014997), (7077, 71671250990349959288872), (7082, 71489129157526915171682),
  (7087, 71307386236542030118021), (7107, 70584194233235305814045), (7108, 70548193036952954270898), (7113, 70368412858409117653568),
  (7117, 70224859454130169671853), (7118, 70189008674430364085448), (7123, 70009980017125863757228), (7138, 69475142537271139221492),
  (7139, 69439606416154521001790), (7148, 69120453305466132958851), (7153, 68943668023206861935192), (7156, 68837775573887905020168),
  (7158, 68767255012710251542013), (7168, 68415543959319955961856), (7189, 67681775318352966933298), (7194, 67508029067001957962533),
  (7197, 67403958227152361882139), (7199, 67334651319285731931726), (7209, 66988999510434095158999), (7229, 66302097908267177412341),
  (7230, 66267906505146186383686), (7231, 66233729711394711721652), (7239, 65960840865498111040007), (7240, 65926795393673010955170),
  (7250, 65587141613240041390348), (7256, 65384047367603610159489), (7261, 65215201380968929617558), (7274, 64777896957334144765048),
  (7305, 63744935485689435360389), (7315, 63414667204778638892737), (7316, 63381719119478812419083), (7321, 63217193164461376485064),
  (7331, 62889212206716409112701), (7346, 62399911579976517695454), (7349, 62302435170361781174039), (7351, 62237521839502457826356),
  (7353, 62172665229921171982929), (7357, 62043122063272738624972), (7373, 61527212689293883275776), (7381, 61270612873769565579841),
  (7392, 60919258750363951303281), (7398, 60728327303584477624751), (7404, 60537900501813492395643), (7412, 60284781823383633677075),
  (7414, 60221641922011255796296), (7422, 59969640569862620249938), (7424, 59906779658768948975450), (7430, 59718531114297150235107),
  (7435, 59562039846786747151147), (7452, 59032564750159819530194), (7455, 58939543466738065480215), (7456, 58908564024871921945646),
  (7461, 58753874058424239757673), (7463, 58692094722326023687220), (7464, 58661225751632477130844), (7468, 58537887772773318155930),
  (7476, 58291873055269839984067), (7478, 58230506977718430181473), (7480, 58169195887286452745098), (7482, 58107939757197209373911),
  (7487, 57955039707898107492671), (7493, 57772012262791423678867), (7496, 57680683490336524153662), (7503, 57468061899719340970369),
  (7505, 57407435894242939082053), (7519, 56984581925809075416362), (7523, 56864256876399508051369), (7530, 56654211402724138530504),
  (7543, 56265890721766292921833), (7545, 56206352228524875193271), (7547, 56146867834162156559544), (7575, 55319752030422235964009),
  (7588, 54939316549685503288279), (7599, 54619176652265464988488), (7606, 54416292520969680376605), (7607, 54387362405098883155438),
  (7619, 54041239304000650698428), (7628, 53782902679507400832570), (7630, 53725640436604251436971), (7638, 53497121185002393606480),
  (7640, 53440123674342512784513), (7649, 53184288772705273229963), (7660, 52873052206968633639263), (7680, 52311242306580915984101),
  (7686, 52143721558983999611557), (7701, 51726977015654611068931), (7711, 51450776066706150730046), (7722, 51148455650912512339586),
  (7726, 51038909948399361751129), (7731, 50902269099279951471017), (7739, 50684316004210444204966), (7742, 50602796635195829411361),
  (7744, 50548514880193372913963), (7751, 50358934641606326465076), (7752, 50331903252565678809162), (7760, 50116115067874877974654),
  (7762, 50062296499799881521123), (7766, 49954813365112330714433), (7767, 49927974647155259340438), (7772, 49793973298168488543382),
  (7791, 49287684412082730989911), (7792, 49261165279096767668492), (7811, 48759719584854854929259), (7813, 48707202593823871893377),
  (7816, 48628522198995526782640), (7824, 48419265107388308395743), (7827, 48341002450844221662595), (7837, 48080947916171009380618),
  (7839, 48029088395424087135198), (7851, 47718988954803307240993), (7883, 46900889205741680097061), (7894, 46622621526661980171269),
  (7895, 46597399149456077823665), (7905, 46345858793303223506128), (7916, 46070597077246203858934), (7926, 45821658394030207618790),
  (7929, 45747217618788244158408), (7934, 45623396313497479469017), (7944, 45376677338305370465087), (7990, 44257555776518084463055),
  (8010, 43779021798635150179066), (8022, 43494226158718900035954), (8025, 43423298930362304030105), (8029, 43328898086404247721831),
  (8030, 43305327998217151413547), (8051, 42813133812589852355257), (8071, 42349291269798514725739), (8080, 42142120031891252229620),
  (8091, 41890219804902563364440), (8121, 41210509437415784828340), (8129, 41031048258371141936901), (8130, 41008668588056709476997),
  (8131, 40986300681220689080588) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1024 : FourthWireRow := ⟨![18432, 13312, 13056, 12928], ![18688, 13568, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1024 : packedRowUnitsInt r1024 = 1063689606689712 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1024) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1024) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1024)]
  decide +kernel

private def r1025 : FourthWireRow := ⟨![18432, 13312, 13184, 12928], ![18688, 13568, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1025 : packedRowUnitsInt r1025 = 1091290646758254 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1025) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1025) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1025)]
  decide +kernel

private def r1026 : FourthWireRow := ⟨![18432, 13312, 13184, 13056], ![18688, 13568, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1026 : packedRowUnitsInt r1026 = 1233695432916455 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1026) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1026) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1026)]
  decide +kernel

private def r1027 : FourthWireRow := ⟨![18432, 13568, 13056, 12928], ![18688, 13824, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1027 : packedRowUnitsInt r1027 = 1066598480496317 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1027) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1027) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1027)]
  decide +kernel

private def r1028 : FourthWireRow := ⟨![18432, 13568, 13184, 12928], ![18688, 13824, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1028 : packedRowUnitsInt r1028 = 1075922280918995 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1028) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1028) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1028)]
  decide +kernel

private def r1029 : FourthWireRow := ⟨![18432, 13568, 13184, 13056], ![18688, 13824, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1029 : packedRowUnitsInt r1029 = 1180213767743080 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1029) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1029) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1029)]
  decide +kernel

private def r1030 : FourthWireRow := ⟨![18432, 13568, 13312, 12864], ![18688, 13824, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1030 : packedRowUnitsInt r1030 = 1008390735075055 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1030) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1030) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1030)]
  decide +kernel

private def r1031 : FourthWireRow := ⟨![18432, 13568, 13312, 12928], ![18688, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1031 : packedRowUnitsInt r1031 = 2068117749032726 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1031) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1031) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1031)]
  decide +kernel

private def r1032 : FourthWireRow := ⟨![18432, 13568, 13312, 13056], ![18688, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1032 : packedRowUnitsInt r1032 = 4266684996296745 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1032) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1032) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1032)]
  decide +kernel

private def r1033 : FourthWireRow := ⟨![18432, 13824, 13056, 12928], ![18688, 14080, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1033 : packedRowUnitsInt r1033 = 1019184294471704 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1033) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1033) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1033)]
  decide +kernel

private def r1034 : FourthWireRow := ⟨![18432, 13824, 13184, 12928], ![18688, 14080, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1034 : packedRowUnitsInt r1034 = 991376004476757 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1034) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1034) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1034)]
  decide +kernel

private def r1035 : FourthWireRow := ⟨![18432, 13824, 13184, 13056], ![18688, 14080, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1035 : packedRowUnitsInt r1035 = 1063575055684731 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1035) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1035) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1035)]
  decide +kernel

private def r1036 : FourthWireRow := ⟨![18432, 13824, 13312, 12864], ![18688, 14080, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1036 : packedRowUnitsInt r1036 = 906458453299775 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1036) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1036) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1036)]
  decide +kernel

private def r1037 : FourthWireRow := ⟨![18432, 13824, 13312, 12928], ![18688, 14080, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1037 : packedRowUnitsInt r1037 = 1850178201904686 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1037) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1037) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1037)]
  decide +kernel

private def r1038 : FourthWireRow := ⟨![18432, 13824, 13312, 13056], ![18688, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1038 : packedRowUnitsInt r1038 = 3817007091718794 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1038) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1038) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1038)]
  decide +kernel

private def r1039 : FourthWireRow := ⟨![18432, 13824, 13568, 12800], ![18688, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1039 : packedRowUnitsInt r1039 = 5713388676191469 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1039) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1039) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1039)]
  decide +kernel

private def r1040 : FourthWireRow := ⟨![18432, 13824, 13568, 13312], ![18944, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1040 : packedRowUnitsInt r1040 = 3908126633743883 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1040) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1040) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1040)]
  decide +kernel

private def r1041 : FourthWireRow := ⟨![18432, 13824, 13568, 13440], ![18944, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1041 : packedRowUnitsInt r1041 = 4002260850988496 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1041) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1041) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1041)]
  decide +kernel

private def r1042 : FourthWireRow := ⟨![18432, 14080, 13056, 12928], ![18688, 14336, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1042 : packedRowUnitsInt r1042 = 915250140652489 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1042) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1042) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1042)]
  decide +kernel

private def r1043 : FourthWireRow := ⟨![18432, 14080, 13184, 12800], ![18688, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1043 : packedRowUnitsInt r1043 = 1583863699373202 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1043) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1043) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1043)]
  decide +kernel

private def r1044 : FourthWireRow := ⟨![18432, 14080, 13184, 13056], ![18688, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1044 : packedRowUnitsInt r1044 = 953782601527225 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1044) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1044) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1044)]
  decide +kernel

private def r1045 : FourthWireRow := ⟨![18432, 14080, 13312, 12800], ![18688, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1045 : packedRowUnitsInt r1045 = 2821720045331146 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1045) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1045) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1045)]
  decide +kernel

private def r1046 : FourthWireRow := ⟨![18432, 14080, 13312, 12928], ![18688, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1046 : packedRowUnitsInt r1046 = 3009568027871624 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1046) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1046) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1046)]
  decide +kernel

private def r1047 : FourthWireRow := ⟨![18432, 14080, 13312, 13056], ![18688, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1047 : packedRowUnitsInt r1047 = 3172970588687846 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1047) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1047) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1047)]
  decide +kernel

private def r1048 : FourthWireRow := ⟨![18432, 14080, 13312, 13184], ![18688, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1048 : packedRowUnitsInt r1048 = 3303846995829053 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1048) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1048) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1048)]
  decide +kernel

private def r1049 : FourthWireRow := ⟨![18432, 14080, 13568, 13312], ![18944, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1049 : packedRowUnitsInt r1049 = 3151598712874747 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1049) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1049) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1049)]
  decide +kernel

private def r1050 : FourthWireRow := ⟨![18432, 14080, 13568, 13440], ![18944, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1050 : packedRowUnitsInt r1050 = 3122036631726657 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1050) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1050) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1050)]
  decide +kernel

private def r1051 : FourthWireRow := ⟨![18432, 14080, 13824, 12800], ![18944, 14336, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1051 : packedRowUnitsInt r1051 = 2504943328035356 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1051) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1051) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1051)]
  decide +kernel

private def r1052 : FourthWireRow := ⟨![18432, 14080, 13824, 12928], ![18944, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1052 : packedRowUnitsInt r1052 = 2594699397327089 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1052) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1052) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1052)]
  decide +kernel

private def r1053 : FourthWireRow := ⟨![18432, 14080, 13824, 13056], ![18944, 14336, 14080, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1053 : packedRowUnitsInt r1053 = 2642476482267880 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1053) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1053) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1053)]
  decide +kernel

private def r1054 : FourthWireRow := ⟨![18432, 14080, 13824, 13184], ![18944, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1054 : packedRowUnitsInt r1054 = 2639609932188047 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1054) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1054) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1054)]
  decide +kernel

private def r1055 : FourthWireRow := ⟨![18432, 14080, 13824, 13312], ![18688, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1055 : packedRowUnitsInt r1055 = 2520696031741945 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1055) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1055) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1055)]
  decide +kernel

private def r1056 : FourthWireRow := ⟨![18432, 14080, 13824, 13568], ![18688, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1056 : packedRowUnitsInt r1056 = 2155816016753508 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1056) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1056) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1056)]
  decide +kernel

private def r1057 : FourthWireRow := ⟨![18432, 14080, 13952, 12544], ![18688, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1057 : packedRowUnitsInt r1057 = 1116010866941843 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1057) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1057) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1057)]
  decide +kernel

private def r1058 : FourthWireRow := ⟨![18432, 14336, 13056, 12800], ![18944, 14592, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1058 : packedRowUnitsInt r1058 = 2807690983084750 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1058) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1058) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1058)]
  decide +kernel

private def r1059 : FourthWireRow := ⟨![18432, 14336, 13056, 12928], ![18944, 14592, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1059 : packedRowUnitsInt r1059 = 2995972429981734 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1059) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1059) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1059)]
  decide +kernel

private def r1060 : FourthWireRow := ⟨![18432, 14336, 13312, 12800], ![18688, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1060 : packedRowUnitsInt r1060 = 4209639106106521 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1060) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1060) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1060)]
  decide +kernel

private def r1061 : FourthWireRow := ⟨![18432, 14336, 13312, 12928], ![18688, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1061 : packedRowUnitsInt r1061 = 4341211325824143 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1061) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1061) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1061)]
  decide +kernel

private def r1062 : FourthWireRow := ⟨![18432, 14336, 13312, 13056], ![18688, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1062 : packedRowUnitsInt r1062 = 4393348824072229 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1062) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1062) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1062)]
  decide +kernel

private def r1063 : FourthWireRow := ⟨![18432, 14336, 13312, 13184], ![18688, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1063 : packedRowUnitsInt r1063 = 4349814987120744 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1063) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1063) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1063)]
  decide +kernel

private def r1064 : FourthWireRow := ⟨![18432, 14336, 13568, 13312], ![18688, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1064 : packedRowUnitsInt r1064 = 2235060302461686 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1064) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1064) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1064)]
  decide +kernel

private def r1065 : FourthWireRow := ⟨![18432, 14336, 13696, 12544], ![18688, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1065 : packedRowUnitsInt r1065 = 1041721851140711 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1065) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1065) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1065)]
  decide +kernel

private def r1066 : FourthWireRow := ⟨![18432, 14336, 13824, 12544], ![18688, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1066 : packedRowUnitsInt r1066 = 3275714675420178 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1066) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1066) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1066)]
  decide +kernel

private def r1067 : FourthWireRow := ⟨![18432, 14336, 13824, 12800], ![18688, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1067 : packedRowUnitsInt r1067 = 3347533052669135 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1067) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1067) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1067)]
  decide +kernel

private def r1068 : FourthWireRow := ⟨![18432, 14336, 13824, 13056], ![18688, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1068 : packedRowUnitsInt r1068 = 1880374709838959 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1068) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1068) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1068)]
  decide +kernel

private def r1069 : FourthWireRow := ⟨![18432, 14336, 13824, 13312], ![18688, 14592, 13952, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1069 : packedRowUnitsInt r1069 = 886236973342139 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1069) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1069) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1069)]
  decide +kernel

private def r1070 : FourthWireRow := ⟨![18432, 14336, 14080, 12416], ![18688, 14592, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1070 : packedRowUnitsInt r1070 = 831738975392245 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1070) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1070) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1070)]
  decide +kernel

private def r1071 : FourthWireRow := ⟨![18432, 14592, 13056, 12800], ![18944, 14848, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1071 : packedRowUnitsInt r1071 = 2421180437142925 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1071) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1071) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1071)]
  decide +kernel

private def r1072 : FourthWireRow := ⟨![18432, 14592, 13056, 12928], ![18944, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1072 : packedRowUnitsInt r1072 = 2531021455561864 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1072) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1072) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1072)]
  decide +kernel

private def r1073 : FourthWireRow := ⟨![18432, 14592, 13440, 12544], ![18688, 14848, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1073 : packedRowUnitsInt r1073 = 969478639446681 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1073) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1073) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1073)]
  decide +kernel

private def r1074 : FourthWireRow := ⟨![18432, 14592, 13568, 12544], ![18688, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1074 : packedRowUnitsInt r1074 = 1713355445037060 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1074) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1074) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1074)]
  decide +kernel

private def r1075 : FourthWireRow := ⟨![18432, 14592, 13824, 12416], ![18688, 14848, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1075 : packedRowUnitsInt r1075 = 1322193422734997 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1075) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1075) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1075)]
  decide +kernel

private def r1076 : FourthWireRow := ⟨![18432, 14592, 13824, 12544], ![18688, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1076 : packedRowUnitsInt r1076 = 2430262557038077 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1076) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1076) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1076)]
  decide +kernel

private def r1077 : FourthWireRow := ⟨![18432, 14592, 13824, 12800], ![18688, 14848, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1077 : packedRowUnitsInt r1077 = 1364847603196954 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1077) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1077) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1077)]
  decide +kernel

private def r1078 : FourthWireRow := ⟨![18432, 14592, 14336, 12288], ![18688, 14848, 14592, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1078 : packedRowUnitsInt r1078 = 900673001224372 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1078) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1078) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1078)]
  decide +kernel

private def r1079 : FourthWireRow := ⟨![18432, 14848, 13056, 12800], ![18944, 15360, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1079 : packedRowUnitsInt r1079 = 3266691087761351 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1079) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1079) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1079)]
  decide +kernel

private def r1080 : FourthWireRow := ⟨![18432, 14848, 13056, 12928], ![18944, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1080 : packedRowUnitsInt r1080 = 3221292823933485 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1080) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1080) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1080)]
  decide +kernel

private def r1081 : FourthWireRow := ⟨![18432, 14848, 13184, 12544], ![18688, 15104, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1081 : packedRowUnitsInt r1081 = 899200327347366 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1081) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1081) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1081)]
  decide +kernel

private def r1082 : FourthWireRow := ⟨![18432, 14848, 13312, 12544], ![18688, 15360, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1082 : packedRowUnitsInt r1082 = 2595416250113123 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1082) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1082) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1082)]
  decide +kernel

private def r1083 : FourthWireRow := ⟨![18432, 14848, 13312, 12800], ![18688, 15104, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1083 : packedRowUnitsInt r1083 = 2624399122598260 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1083) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1083) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1083)]
  decide +kernel

private def r1084 : FourthWireRow := ⟨![18432, 14848, 13568, 12544], ![18688, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1084 : packedRowUnitsInt r1084 = 1293018802484862 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1084) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1084) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1084)]
  decide +kernel

private def r1085 : FourthWireRow := ⟨![18432, 14848, 13568, 12800], ![18688, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1085 : packedRowUnitsInt r1085 = 1171828431019299 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1085) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1085) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1085)]
  decide +kernel

private def r1086 : FourthWireRow := ⟨![18432, 14848, 13824, 12544], ![18688, 15104, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1086 : packedRowUnitsInt r1086 = 958211671270032 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1086) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1086) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1086)]
  decide +kernel

private def r1087 : FourthWireRow := ⟨![18432, 14848, 14080, 12288], ![18688, 15104, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1087 : packedRowUnitsInt r1087 = 772079606935290 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1087) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1087) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1087)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1024, r1025, r1026, r1027, r1028, r1029, r1030, r1031, r1032, r1033, r1034, r1035, r1036, r1037, r1038, r1039, r1040, r1041, r1042, r1043, r1044, r1045, r1046, r1047, r1048, r1049, r1050, r1051, r1052, r1053, r1054, r1055, r1056, r1057, r1058, r1059, r1060, r1061, r1062, r1063, r1064, r1065, r1066, r1067, r1068, r1069, r1070, r1071, r1072, r1073, r1074, r1075, r1076, r1077, r1078, r1079, r1080, r1081, r1082, r1083, r1084, r1085, r1086, r1087]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1024 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1024).take 64 := by
  have h := decode_archiveBlock 1024 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1024_1088 :
    (((originalFourthWireRows.drop 1024).take 64).map packedRowUnitsInt).sum = 142586257338838463 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1024, q1025, q1026, q1027, q1028, q1029, q1030, q1031, q1032, q1033, q1034, q1035, q1036, q1037, q1038, q1039, q1040, q1041, q1042, q1043, q1044, q1045, q1046, q1047, q1048, q1049, q1050, q1051, q1052, q1053, q1054, q1055, q1056, q1057, q1058, q1059, q1060, q1061, q1062, q1063, q1064, q1065, q1066, q1067, q1068, q1069, q1070, q1071, q1072, q1073, q1074, q1075, q1076, q1077, q1078, q1079, q1080, q1081, q1082, q1083, q1084, q1085, q1086, q1087]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
