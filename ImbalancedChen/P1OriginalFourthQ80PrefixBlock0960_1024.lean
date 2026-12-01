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
  (5987, 121323859116977932226462), (6095, 115441803963817840537218), (6105, 114908804113206513271110), (6223, 108765243878673304406483),
  (6243, 107750265527256847727636), (6341, 102884810428839137450231), (6391, 100470498843854354437740), (6438, 98242270174900043696694),
  (6456, 97399380248283833277406), (6517, 94585592730990339512014), (6538, 93632028993026903675543), (6566, 92372541410339886866095),
  (6606, 90596745768322688912388), (6632, 89457167771131755493092), (6677, 87511911882719919164184), (6707, 86233988495361412433733),
  (6751, 84386794879625933319880), (6757, 84137384266227274725643), (6809, 82000537093153681052897), (6812, 81878602393752268110395),
  (6826, 81311502464486740995857), (6837, 80868147180515886636169), (6847, 80466789646872013537984), (6861, 79907589464313875782599),
  (6887, 78877397931120648848326), (6892, 78680519937258207261316), (6907, 78092268502805719963493), (6920, 77585333401730030026237),
  (6923, 77468727538963541571870), (6943, 76694977768604161092927), (6974, 75508060231627875173050), (6983, 75166279403004513755491),
  (6985, 75090499112821454759570), (6988, 74976945135326342134263), (7001, 74486490350791724777758), (7005, 74336107452711244722494),
  (7006, 74298550366034736674795), (7008, 74223482530969929172749), (7019, 73811712542892719267092), (7025, 73587896313341842207656),
  (7032, 73327476837968379106597), (7046, 72808892592592377333325), (7056, 72440311097559494305386), (7057, 72403536914716219840380),
  (7078, 71634796288136358625753), (7082, 71489129157526915171682), (7098, 70908883252950969519986), (7107, 70584194233235305814045),
  (7108, 70548193036952954270898), (7113, 70368412858409117653568), (7128, 69831326419333451992682), (7133, 69653047414618225058079),
  (7148, 69120453305466132958851), (7158, 68767255012710251542013), (7163, 68591213811875657079223), (7168, 68415543959319955961856),
  (7199, 67334651319285731931726), (7204, 67161641618946827384329), (7207, 67058012271945978860484), (7209, 66988999510434095158999),
  (7218, 66679168595093313734098), (7220, 66610478554492326746658), (7229, 66302097908267177412341), (7230, 66267906505146186383686),
  (7240, 65926795393673010955170), (7245, 65756786562068478664784), (7250, 65587141613240041390348), (7259, 65282696256808111772034),
  (7270, 64912191673746354982730), (7271, 64878596304917513978535), (7281, 64543437449235753285804), (7283, 64476578910939708393081),
  (7290, 64243028053741125373815), (7291, 64209721252434710094962), (7295, 64076637922513642102790), (7299, 63943784623060438611113),
  (7309, 63612656272225719710375), (7312, 63513597312593430665641), (7332, 62856492544535517132589), (7336, 62725756327204038026010),
  (7341, 62562656263862072699588), (7344, 62464966835917817651375), (7367, 61720254822706459912684), (7373, 61527212689293883275776),
  (7376, 61430882073408715172380), (7392, 60919258750363951303281), (7398, 60728327303584477624751), (7402, 60601320076464482053764),
  (7404, 60537900501813492395643), (7412, 60284781823383633677075), (7414, 60221641922011255796296), (7419, 60064036464111070798476),
  (7430, 59718531114297150235107), (7442, 59343535428533818856021), (7451, 59063599508485262585086), (7452, 59032564750159819530194),
  (7461, 58753874058424239757673), (7473, 58384025331059949303621), (7482, 58107939757197209373911), (7483, 58077332293917839338476),
  (7486, 57985592271021385919658), (7496, 57680683490336524153662), (7505, 57407435894242939082053), (7508, 57316599303355941998589),
  (7510, 57256109815591354176412), (7513, 57165477876849149389993), (7517, 57044826099437054155584), (7523, 56864256876399508051369),
  (7524, 56834209615152667265091), (7525, 56804175947742065584522), (7537, 56444831057388640896313), (7539, 56385130109919706623879),
  (7545, 56206352228524875193271), (7549, 56087437512439347902990), (7550, 56057742620622622711751), (7554, 55939098103882874447142),
  (7555, 55909470720960179881387), (7558, 55820669510874513766378), (7571, 55437265279271699356396), (7575, 55319752030422235964009),
  (7576, 55290407293187251428526), (7578, 55231758085931294989111), (7586, 54997697676781078864992), (7604, 54474192735189224838793),
  (7607, 54387362405098883155438), (7610, 54300651983798552645706), (7615, 54156400842945441116803), (7625, 53868895470287814401458),
  (7628, 53782902679507400832570), (7649, 53184288772705273229963), (7659, 52901280607351029547626), (7660, 52873052206968633639263),
  (7670, 52591491144335931923578), (7691, 52004480439537162722409), (7701, 51726977015654611068931), (7711, 51450776066706150730046),
  (7712, 51423227487504155493032), (7722, 51148455650912512339586), (7733, 50847703300065893202379), (7743, 50575649310655546769157),
  (7754, 50277879070274735391099), (7757, 50196939240085163829714), (7772, 49793973298168488543382), (7775, 49713726171009053092788),
  (7782, 49526930578089790186299), (7783, 49500296614660561959590), (7797, 49128760708595517013229), (7806, 48891234119815547374353),
  (7807, 48864905822711573043237), (7808, 48838590223695935717594), (7811, 48759719584854854929259), (7814, 48680963119679483009693),
  (7816, 48628522198995526782640), (7822, 48471503439981538953755), (7824, 48419265107388308395743), (7827, 48341002450844221662595),
  (7830, 48262853532718932553388), (7834, 48158831761002607994814), (7837, 48080947916171009380618), (7838, 48055011853554448060840),
  (7844, 47899660066916632016585), (7863, 47410698946075331894732), (7871, 47206174962384561754478), (7889, 46748920035226947945335),
  (7891, 46698363295462707929288), (7895, 46597399149456077823665), (7900, 46471473723391429888348), (7905, 46345858793303223506128),
  (7906, 46320773034355658909927), (7909, 46245590158612607737151), (7910, 46220553990583053960174), (7916, 46070597077246203858934),
  (7921, 45945973259906796498740), (7931, 45697652113280500970142), (7958, 45033334981647324113316), (7968, 44789560922252016261028),
  (7984, 44402063228271873813924), (8010, 43779021798635150179066), (8071, 42349291269798514725739), (8088, 41958777250075662683484),
  (8091, 41890219804902563364440), (8107, 41526382759044619725603), (8109, 41481116250597534503981), (8111, 41435897028535790985935),
  (8132, 40963944535104397065069), (8152, 40519287122625172367631), (8162, 40298715235896381307081), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r960 : FourthWireRow := ⟨![17920, 14848, 13056, 12800], ![18432, 15360, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q960 : packedRowUnitsInt r960 = 3675095051500286 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r960) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r960) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r960)]
  decide +kernel

private def r961 : FourthWireRow := ⟨![17920, 14848, 13056, 12928], ![18432, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q961 : packedRowUnitsInt r961 = 3723342828681022 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r961) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r961) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r961)]
  decide +kernel

private def r962 : FourthWireRow := ⟨![17920, 14848, 13312, 12800], ![18176, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q962 : packedRowUnitsInt r962 = 3116094963255605 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r962) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r962) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r962)]
  decide +kernel

private def r963 : FourthWireRow := ⟨![17920, 14848, 13312, 13056], ![18176, 15104, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q963 : packedRowUnitsInt r963 = 1761535188101146 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r963) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r963) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r963)]
  decide +kernel

private def r964 : FourthWireRow := ⟨![17920, 14848, 13440, 12544], ![18176, 15104, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q964 : packedRowUnitsInt r964 = 858544823400142 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r964) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r964) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r964)]
  decide +kernel

private def r965 : FourthWireRow := ⟨![17920, 14848, 13568, 12544], ![18176, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q965 : packedRowUnitsInt r965 = 1480593568292207 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r965) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r965) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r965)]
  decide +kernel

private def r966 : FourthWireRow := ⟨![17920, 14848, 13824, 12544], ![18176, 15104, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q966 : packedRowUnitsInt r966 = 1185707581592586 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r966) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r966) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r966)]
  decide +kernel

private def r967 : FourthWireRow := ⟨![17920, 15104, 13184, 12544], ![18176, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q967 : packedRowUnitsInt r967 = 788889232123019 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r967) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r967) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r967)]
  decide +kernel

private def r968 : FourthWireRow := ⟨![17920, 15104, 13312, 12544], ![18176, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q968 : packedRowUnitsInt r968 = 2253383337062801 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r968) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r968) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r968)]
  decide +kernel

private def r969 : FourthWireRow := ⟨![17920, 15104, 13312, 12800], ![18176, 15360, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q969 : packedRowUnitsInt r969 = 1273227221142348 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r969) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r969) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r969)]
  decide +kernel

private def r970 : FourthWireRow := ⟨![17920, 15360, 12928, 12544], ![18176, 15616, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q970 : packedRowUnitsInt r970 = 720718451290404 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r970) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r970) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r970)]
  decide +kernel

private def r971 : FourthWireRow := ⟨![17920, 15360, 13056, 12544], ![18176, 15616, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q971 : packedRowUnitsInt r971 = 1201112700069822 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r971) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r971) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r971)]
  decide +kernel

private def r972 : FourthWireRow := ⟨![17920, 15360, 13056, 12800], ![18176, 15616, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q972 : packedRowUnitsInt r972 = 1094554569287984 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r972) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r972) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r972)]
  decide +kernel

private def r973 : FourthWireRow := ⟨![17920, 15360, 13312, 12544], ![18176, 15616, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q973 : packedRowUnitsInt r973 = 890226357682070 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r973) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r973) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r973)]
  decide +kernel

private def r974 : FourthWireRow := ⟨![17920, 15616, 12800, 12544], ![18176, 15872, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q974 : packedRowUnitsInt r974 = 1065965459653184 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r974) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r974) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r974)]
  decide +kernel

private def r975 : FourthWireRow := ⟨![18176, 13312, 13056, 12928], ![18432, 13568, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q975 : packedRowUnitsInt r975 = 1071595157972691 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r975) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r975) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r975)]
  decide +kernel

private def r976 : FourthWireRow := ⟨![18176, 13312, 13184, 12928], ![18432, 13568, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q976 : packedRowUnitsInt r976 = 1099044637233334 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r976) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r976) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r976)]
  decide +kernel

private def r977 : FourthWireRow := ⟨![18176, 13312, 13184, 13056], ![18432, 13568, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q977 : packedRowUnitsInt r977 = 1243060107513763 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r977) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r977) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r977)]
  decide +kernel

private def r978 : FourthWireRow := ⟨![18176, 13568, 13056, 12928], ![18432, 13824, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q978 : packedRowUnitsInt r978 = 1074752434836454 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r978) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r978) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r978)]
  decide +kernel

private def r979 : FourthWireRow := ⟨![18176, 13568, 13184, 12928], ![18432, 13824, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q979 : packedRowUnitsInt r979 = 1084415147816721 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r979) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r979) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r979)]
  decide +kernel

private def r980 : FourthWireRow := ⟨![18176, 13568, 13184, 13056], ![18432, 13824, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q980 : packedRowUnitsInt r980 = 1191048923396098 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r980) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r980) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r980)]
  decide +kernel

private def r981 : FourthWireRow := ⟨![18176, 13568, 13312, 12928], ![18432, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q981 : packedRowUnitsInt r981 = 2087293368806383 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r981) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r981) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r981)]
  decide +kernel

private def r982 : FourthWireRow := ⟨![18176, 13568, 13312, 13056], ![18432, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q982 : packedRowUnitsInt r982 = 4320010812468119 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r982) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r982) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r982)]
  decide +kernel

private def r983 : FourthWireRow := ⟨![18176, 13824, 13056, 12928], ![18432, 14080, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q983 : packedRowUnitsInt r983 = 1029040783812784 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r983) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r983) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r983)]
  decide +kernel

private def r984 : FourthWireRow := ⟨![18176, 13824, 13184, 12928], ![18432, 14080, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q984 : packedRowUnitsInt r984 = 1002170224356004 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r984) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r984) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r984)]
  decide +kernel

private def r985 : FourthWireRow := ⟨![18176, 13824, 13184, 13056], ![18432, 14080, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q985 : packedRowUnitsInt r985 = 1078216544840135 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r985) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r985) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r985)]
  decide +kernel

private def r986 : FourthWireRow := ⟨![18176, 13824, 13312, 12864], ![18432, 14080, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q986 : packedRowUnitsInt r986 = 917252590149858 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r986) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r986) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r986)]
  decide +kernel

private def r987 : FourthWireRow := ⟨![18176, 13824, 13312, 12928], ![18432, 14080, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q987 : packedRowUnitsInt r987 = 1876529849755881 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r987) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r987) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r987)]
  decide +kernel

private def r988 : FourthWireRow := ⟨![18176, 13824, 13312, 13056], ![18432, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q988 : packedRowUnitsInt r988 = 3889539397720261 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r988) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r988) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r988)]
  decide +kernel

private def r989 : FourthWireRow := ⟨![18176, 13824, 13568, 12800], ![18432, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q989 : packedRowUnitsInt r989 = 5828822576899528 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r989) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r989) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r989)]
  decide +kernel

private def r990 : FourthWireRow := ⟨![18176, 14080, 13056, 12928], ![18432, 14336, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q990 : packedRowUnitsInt r990 = 928416933845372 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r990) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r990) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r990)]
  decide +kernel

private def r991 : FourthWireRow := ⟨![18176, 14080, 13184, 12928], ![18432, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q991 : packedRowUnitsInt r991 = 906551710662646 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r991) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r991) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r991)]
  decide +kernel

private def r992 : FourthWireRow := ⟨![18176, 14080, 13184, 13056], ![18432, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q992 : packedRowUnitsInt r992 = 973942539969193 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r992) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r992) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r992)]
  decide +kernel

private def r993 : FourthWireRow := ⟨![18176, 14080, 13312, 12800], ![18432, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q993 : packedRowUnitsInt r993 = 2880933318058067 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r993) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r993) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r993)]
  decide +kernel

private def r994 : FourthWireRow := ⟨![18176, 14080, 13312, 12928], ![18432, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q994 : packedRowUnitsInt r994 = 3086503265912065 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r994) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r994) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r994)]
  decide +kernel

private def r995 : FourthWireRow := ⟨![18176, 14080, 13312, 13056], ![18432, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q995 : packedRowUnitsInt r995 = 3270828044667230 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r995) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r995) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r995)]
  decide +kernel

private def r996 : FourthWireRow := ⟨![18176, 14080, 13312, 13184], ![18432, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q996 : packedRowUnitsInt r996 = 3425590979158577 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r996) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r996) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r996)]
  decide +kernel

private def r997 : FourthWireRow := ⟨![18176, 14336, 13056, 12800], ![18432, 14848, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q997 : packedRowUnitsInt r997 = 2658209656564214 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r997) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r997) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r997)]
  decide +kernel

private def r998 : FourthWireRow := ⟨![18176, 14336, 13056, 12928], ![18432, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q998 : packedRowUnitsInt r998 = 2833507537085581 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r998) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r998) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r998)]
  decide +kernel

private def r999 : FourthWireRow := ⟨![18176, 14336, 13312, 12800], ![18432, 14848, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q999 : packedRowUnitsInt r999 = 2442999459095630 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r999) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r999) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r999)]
  decide +kernel

private def r1000 : FourthWireRow := ⟨![18176, 14336, 13312, 12928], ![18432, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1000 : packedRowUnitsInt r1000 = 2562804315786269 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1000) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1000) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1000)]
  decide +kernel

private def r1001 : FourthWireRow := ⟨![18176, 14336, 13312, 13056], ![18432, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1001 : packedRowUnitsInt r1001 = 4652249051351345 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1001) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1001) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1001)]
  decide +kernel

private def r1002 : FourthWireRow := ⟨![18176, 14336, 13312, 13184], ![18432, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1002 : packedRowUnitsInt r1002 = 4663325234122904 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1002) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1002) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1002)]
  decide +kernel

private def r1003 : FourthWireRow := ⟨![18176, 14336, 13568, 12800], ![18432, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1003 : packedRowUnitsInt r1003 = 2176897875314357 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1003) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1003) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1003)]
  decide +kernel

private def r1004 : FourthWireRow := ⟨![18176, 14336, 13568, 12928], ![18432, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1004 : packedRowUnitsInt r1004 = 2232855093055793 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1004) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1004) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1004)]
  decide +kernel

private def r1005 : FourthWireRow := ⟨![18176, 14336, 13568, 13312], ![18432, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1005 : packedRowUnitsInt r1005 = 2443449522937781 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1005) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1005) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1005)]
  decide +kernel

private def r1006 : FourthWireRow := ⟨![18176, 14336, 13824, 12544], ![18432, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1006 : packedRowUnitsInt r1006 = 3430479557856204 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1006) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1006) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1006)]
  decide +kernel

private def r1007 : FourthWireRow := ⟨![18176, 14336, 13824, 12800], ![18432, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1007 : packedRowUnitsInt r1007 = 3587847610291744 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1007) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1007) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1007)]
  decide +kernel

private def r1008 : FourthWireRow := ⟨![18176, 14336, 13824, 13056], ![18432, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1008 : packedRowUnitsInt r1008 = 3394818062364277 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1008) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1008) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1008)]
  decide +kernel

private def r1009 : FourthWireRow := ⟨![18176, 14336, 13824, 13312], ![18432, 14592, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1009 : packedRowUnitsInt r1009 = 1787196954206910 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1009) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1009) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1009)]
  decide +kernel

private def r1010 : FourthWireRow := ⟨![18176, 14592, 13568, 12544], ![18432, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1010 : packedRowUnitsInt r1010 = 1789681746801879 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1010) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1010) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1010)]
  decide +kernel

private def r1011 : FourthWireRow := ⟨![18176, 14592, 13824, 12544], ![18432, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1011 : packedRowUnitsInt r1011 = 2626369256271287 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1011) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1011) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1011)]
  decide +kernel

private def r1012 : FourthWireRow := ⟨![18176, 14592, 13824, 12800], ![18432, 14848, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1012 : packedRowUnitsInt r1012 = 1507425710740691 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1012) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1012) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1012)]
  decide +kernel

private def r1013 : FourthWireRow := ⟨![18176, 14592, 14336, 12288], ![18432, 14848, 14592, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1013 : packedRowUnitsInt r1013 = 991427133021684 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1013) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1013) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1013)]
  decide +kernel

private def r1014 : FourthWireRow := ⟨![18176, 14848, 13312, 12544], ![18432, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1014 : packedRowUnitsInt r1014 = 2878963832493774 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1014) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1014) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1014)]
  decide +kernel

private def r1015 : FourthWireRow := ⟨![18176, 14848, 13312, 12800], ![18432, 15104, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1015 : packedRowUnitsInt r1015 = 2876524453175634 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1015) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1015) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1015)]
  decide +kernel

private def r1016 : FourthWireRow := ⟨![18176, 14848, 13568, 12800], ![18432, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1016 : packedRowUnitsInt r1016 = 1317882267426713 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1016) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1016) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1016)]
  decide +kernel

private def r1017 : FourthWireRow := ⟨![18176, 14848, 13824, 12544], ![18432, 15104, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1017 : packedRowUnitsInt r1017 = 1075614000173477 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1017) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1017) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1017)]
  decide +kernel

private def r1018 : FourthWireRow := ⟨![18176, 14848, 14080, 12288], ![18432, 15104, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1018 : packedRowUnitsInt r1018 = 865295352601676 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1018) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1018) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1018)]
  decide +kernel

private def r1019 : FourthWireRow := ⟨![18176, 15104, 13056, 12544], ![18432, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1019 : packedRowUnitsInt r1019 = 1513427705901897 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1019) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1019) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1019)]
  decide +kernel

private def r1020 : FourthWireRow := ⟨![18176, 15104, 13312, 12544], ![18432, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1020 : packedRowUnitsInt r1020 = 2059511584099476 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1020) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1020) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1020)]
  decide +kernel

private def r1021 : FourthWireRow := ⟨![18176, 15104, 13312, 12800], ![18432, 15360, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1021 : packedRowUnitsInt r1021 = 1132290781665093 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1021) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1021) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1021)]
  decide +kernel

private def r1022 : FourthWireRow := ⟨![18176, 15360, 12800, 12544], ![18432, 15872, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1022 : packedRowUnitsInt r1022 = 2244267161332219 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1022) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1022) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1022)]
  decide +kernel

private def r1023 : FourthWireRow := ⟨![18176, 15360, 13056, 12544], ![18432, 15616, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1023 : packedRowUnitsInt r1023 = 1105093721464252 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1023) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1023) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1023)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r960, r961, r962, r963, r964, r965, r966, r967, r968, r969, r970, r971, r972, r973, r974, r975, r976, r977, r978, r979, r980, r981, r982, r983, r984, r985, r986, r987, r988, r989, r990, r991, r992, r993, r994, r995, r996, r997, r998, r999, r1000, r1001, r1002, r1003, r1004, r1005, r1006, r1007, r1008, r1009, r1010, r1011, r1012, r1013, r1014, r1015, r1016, r1017, r1018, r1019, r1020, r1021, r1022, r1023]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 960 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 960).take 64 := by
  have h := decode_archiveBlock 960 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_960_1024 :
    (((originalFourthWireRows.drop 960).take 64).map packedRowUnitsInt).sum = 132204965320188551 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q960, q961, q962, q963, q964, q965, q966, q967, q968, q969, q970, q971, q972, q973, q974, q975, q976, q977, q978, q979, q980, q981, q982, q983, q984, q985, q986, q987, q988, q989, q990, q991, q992, q993, q994, q995, q996, q997, q998, q999, q1000, q1001, q1002, q1003, q1004, q1005, q1006, q1007, q1008, q1009, q1010, q1011, q1012, q1013, q1014, q1015, q1016, q1017, q1018, q1019, q1020, q1021, q1022, q1023]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
