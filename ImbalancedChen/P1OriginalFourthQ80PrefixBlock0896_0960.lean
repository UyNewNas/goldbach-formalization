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
  (5584, 145401354606101779459256), (5661, 140531103223023486295561), (5681, 139287541989237173732012), (5777, 133439356968643539712291),
  (5797, 132245863749341362901740), (5874, 127729615636832931322314), (5886, 127036927714911033598893), (5932, 124409123010851958124594),
  (5993, 120990983357251508247213), (6036, 118626467856554866751880), (6037, 118571917662959744988638), (6067, 116944619936531709700910),
  (6071, 116728989270583424955887), (6115, 114377753893923758589603), (6144, 112848685607236742176147), (6164, 111803617917146474507933),
  (6174, 111283965557112362048342), (6188, 110559666984832220026693), (6223, 108765243878673304406483), (6282, 105792646483653687459439),
  (6291, 105344917265363355795341), (6292, 105295262438430563526792), (6302, 104799733883962172766482), (6340, 102933561772666309602486),
  (6348, 102544063650954229398001), (6354, 102252708130782620597607), (6378, 101093847729404226742539), (6420, 99090946604319302845871),
  (6426, 98807409841116375277112), (6450, 97679702284409768203928), (6460, 97212854474546988294236), (6487, 95961222292211565742152),
  (6506, 95088155315391083301891), (6510, 94905159946079298388364), (6532, 93903690852405029752718), (6535, 93767781552208392297254),
  (6538, 93632028993026903675543), (6546, 93270787533990815724935), (6552, 93000585946612625027253), (6586, 91481206006275221659548),
  (6616, 90157082789133037931696), (6617, 90113210369563064564571), (6667, 87941238754600732722786), (6691, 86913674129415379200082),
  (6716, 85853540947212130549983), (6726, 85432400590126485587477), (6727, 85390377822766033268448), (6730, 85264408967555642105510),
  (6775, 83392702210841345781235), (6777, 83310287719245667133940), (6782, 83104537846107216580362), (6787, 82899196636651239278252),
  (6807, 82081908059597462399260), (6814, 81797393712915415412033), (6827, 81271116696410006290857), (6829, 81190393638379863386001),
  (6859, 79987282679501110475089), (6862, 79867766891916471231519), (6887, 78877397931120648848326), (6895, 78562583937261829404873),
  (6900, 78366341583283314353311), (6912, 77896977204504847539986), (6943, 76694977768604161092927), (6948, 76502522429388514772429),
  (6958, 76118786817599062660926), (6971, 75622267329215816785572), (6988, 74976945135326342134263), (6993, 74787998800475030408086),
  (6994, 74750256042612051530630), (6998, 74599439911877068631356), (7011, 74110996566015768574956), (7018, 73849069115287127254961),
  (7021, 73737045585643411053431), (7025, 73587896313341842207656), (7033, 73290335474854977091615), (7047, 72771965685813353270376),
  (7048, 72735054068619437289210), (7052, 72587560419242162464553), (7056, 72440311097559494305386), (7066, 72073255125151473409554),
  (7067, 72036633284966694876175), (7068, 72000026658123434320287), (7076, 71707720867961876014997), (7082, 71489129157526915171682),
  (7099, 70872746360940732748223), (7107, 70584194233235305814045), (7108, 70548193036952954270898), (7133, 69653047414618225058079),
  (7138, 69475142537271139221492), (7146, 69191271758110778408888), (7163, 68591213811875657079223), (7168, 68415543959319955961856),
  (7176, 68135243450093803399070), (7179, 68030375160528878501715), (7184, 67855890530303888325343), (7189, 67681775318352966933298),
  (7209, 66988999510434095158999), (7214, 66816724538901345778910), (7220, 66610478554492326746658), (7250, 65587141613240041390348),
  (7254, 65451687347946747459018), (7259, 65282696256808111772034), (7265, 65080385575711845605587), (7275, 64744359415889649441483),
  (7276, 64710836322380669118522), (7289, 64276349249667596731801), (7310, 63579622296275026953498), (7312, 63513597312593430665641),
  (7315, 63414667204778638892737), (7319, 63282960666236144533052), (7322, 63184330843147664169017), (7329, 62954694285000611816882),
  (7331, 62889212206716409112701), (7332, 62856492544535517132589), (7351, 62237521839502457826356), (7359, 61978435450588217842218),
  (7373, 61527212689293883275776), (7384, 61174620298236145278738), (7388, 61046827106105796417102), (7389, 61014913947361165481425),
  (7402, 60601320076464482053764), (7414, 60221641922011255796296), (7419, 60064036464111070798476), (7440, 59405895871652457633926),
  (7444, 59281230457308464092178), (7445, 59250098765195325906113), (7447, 59187876951056254263375), (7451, 59063599508485262585086),
  (7452, 59032564750159819530194), (7455, 58939543466738065480215), (7464, 58661225751632477130844), (7473, 58384025331059949303621),
  (7476, 58291873055269839984067), (7477, 58261183141430027165033), (7483, 58077332293917839338476), (7490, 57863464305302219945652),
  (7496, 57680683490336524153662), (7503, 57468061899719340970369), (7513, 57165477876849149389993), (7533, 56564395590622528144973),
  (7534, 56534484119301988308815), (7547, 56146867834162156559544), (7558, 55820669510874513766378), (7564, 55643431020633376275561),
  (7566, 55584459259195459811365), (7575, 55319752030422235964009), (7578, 55231758085931294989111), (7586, 54997697676781078864992),
  (7590, 54880988960810874848439), (7592, 54822714884256601502814), (7597, 54677263639440557890285), (7599, 54619176652265464988488),
  (7607, 54387362405098883155438), (7610, 54300651983798552645706), (7620, 54012482138855463217389), (7623, 53926290319106526347117),
  (7645, 53297861147490610023628), (7660, 52873052206968633639263), (7680, 52311242306580915984101), (7686, 52143721558983999611557),
  (7691, 52004480439537162722409), (7696, 51865565722494475380514), (7712, 51423227487504155493032), (7721, 51175874466778478786369),
  (7722, 51148455650912512339586), (7732, 50874979735602218336186), (7733, 50847703300065893202379), (7739, 50684316004210444204966),
  (7742, 50602796635195829411361), (7752, 50331903252565678809162), (7754, 50277879070274735391099), (7772, 49793973298168488543382),
  (7782, 49526930578089790186299), (7783, 49500296614660561959590), (7785, 49447066998191251182373), (7791, 49287684412082730989911),
  (7795, 49181684330091386925237), (7806, 48891234119815547374353), (7808, 48838590223695935717594), (7819, 48549955841596415293708),
  (7828, 48314940177887255885889), (7843, 47925520547675255976909), (7853, 47667481771390865357331), (7858, 47538933551810014977503),
  (7874, 47129684895853990840218), (7884, 46875529852621806974401), (7888, 46774217082156146456239), (7889, 46748920035226947945335),
  (7891, 46698363295462707929288), (7900, 46471473723391429888348), (7910, 46220553990583053960174), (7913, 46145519816949706977039),
  (7936, 45573954051860253193747), (7952, 45180187238098190003202), (7972, 44692393653140772258881), (7978, 44547008979669948002497),
  (7984, 44402063228271873813924), (7988, 44305676265518691679879), (7989, 44281609940716987627220), (7990, 44257555776518084463055),
  (8012, 43731434987709540091343), (8040, 43070289037065047164863), (8064, 42511092299684281623817), (8067, 42441677373368872587721),
  (8087, 41981653488216006411494), (8088, 41958777250075662683484), (8090, 41913060411211089006994), (8091, 41890219804902563364440),
  (8152, 40519287122625172367631), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r896 : FourthWireRow := ⟨![17664, 14848, 14336, 12288], ![17920, 15104, 14592, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q896 : packedRowUnitsInt r896 = 770051131819202 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r896) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r896) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r896)]
  decide +kernel

private def r897 : FourthWireRow := ⟨![17664, 15104, 13184, 12544], ![17920, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q897 : packedRowUnitsInt r897 = 827382885673648 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r897) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r897) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r897)]
  decide +kernel

private def r898 : FourthWireRow := ⟨![17664, 15104, 13312, 12544], ![17920, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q898 : packedRowUnitsInt r898 = 2435686121841875 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r898) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r898) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r898)]
  decide +kernel

private def r899 : FourthWireRow := ⟨![17664, 15104, 13312, 12800], ![17920, 15360, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q899 : packedRowUnitsInt r899 = 1406358076832093 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r899) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r899) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r899)]
  decide +kernel

private def r900 : FourthWireRow := ⟨![17664, 15360, 12928, 12544], ![17920, 15616, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q900 : packedRowUnitsInt r900 = 760618971526535 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r900) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r900) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r900)]
  decide +kernel

private def r901 : FourthWireRow := ⟨![17664, 15360, 13056, 12544], ![17920, 15872, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q901 : packedRowUnitsInt r901 = 2056704077615840 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r901) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r901) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r901)]
  decide +kernel

private def r902 : FourthWireRow := ⟨![17664, 15360, 13056, 12800], ![17920, 15616, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q902 : packedRowUnitsInt r902 = 1230773014146985 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r902) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r902) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r902)]
  decide +kernel

private def r903 : FourthWireRow := ⟨![17664, 15360, 13312, 12544], ![17920, 15616, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q903 : packedRowUnitsInt r903 = 999287411014029 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r903) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r903) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r903)]
  decide +kernel

private def r904 : FourthWireRow := ⟨![17664, 15616, 12800, 12544], ![17920, 15872, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q904 : packedRowUnitsInt r904 = 1158782229468957 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r904) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r904) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r904)]
  decide +kernel

private def r905 : FourthWireRow := ⟨![17920, 13312, 13184, 13056], ![18176, 13568, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q905 : packedRowUnitsInt r905 = 1251103268458599 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r905) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r905) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r905)]
  decide +kernel

private def r906 : FourthWireRow := ⟨![17920, 13568, 13184, 13056], ![18176, 13824, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q906 : packedRowUnitsInt r906 = 1200852663290399 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r906) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r906) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r906)]
  decide +kernel

private def r907 : FourthWireRow := ⟨![17920, 13568, 13312, 12928], ![18176, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q907 : packedRowUnitsInt r907 = 2104173673330979 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r907) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r907) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r907)]
  decide +kernel

private def r908 : FourthWireRow := ⟨![17920, 13568, 13312, 13056], ![18176, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q908 : packedRowUnitsInt r908 = 4368110447852143 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r908) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r908) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r908)]
  decide +kernel

private def r909 : FourthWireRow := ⟨![17920, 13824, 13056, 12928], ![18176, 14080, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q909 : packedRowUnitsInt r909 = 1037865134971071 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r909) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r909) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r909)]
  decide +kernel

private def r910 : FourthWireRow := ⟨![17920, 13824, 13184, 12928], ![18176, 14080, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q910 : packedRowUnitsInt r910 = 1011913032203549 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r910) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r910) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r910)]
  decide +kernel

private def r911 : FourthWireRow := ⟨![17920, 13824, 13184, 13056], ![18176, 14080, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q911 : packedRowUnitsInt r911 = 1091590126504574 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r911) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r911) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r911)]
  decide +kernel

private def r912 : FourthWireRow := ⟨![17920, 13824, 13312, 12928], ![18176, 14080, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q912 : packedRowUnitsInt r912 = 1900582067954421 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r912) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r912) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r912)]
  decide +kernel

private def r913 : FourthWireRow := ⟨![17920, 13824, 13312, 13056], ![18176, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q913 : packedRowUnitsInt r913 = 3956047821353283 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r913) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r913) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r913)]
  decide +kernel

private def r914 : FourthWireRow := ⟨![17920, 13824, 13568, 12864], ![18176, 14080, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q914 : packedRowUnitsInt r914 = 891666213965236 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r914) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r914) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r914)]
  decide +kernel

private def r915 : FourthWireRow := ⟨![17920, 13824, 13568, 12928], ![18176, 14080, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q915 : packedRowUnitsInt r915 = 1817523053150400 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r915) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r915) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r915)]
  decide +kernel

private def r916 : FourthWireRow := ⟨![17920, 13824, 13568, 13056], ![18176, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q916 : packedRowUnitsInt r916 = 3731402575703253 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r916) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r916) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r916)]
  decide +kernel

private def r917 : FourthWireRow := ⟨![17920, 13824, 13568, 13312], ![18432, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q917 : packedRowUnitsInt r917 = 4180493558773206 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r917) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r917) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r917)]
  decide +kernel

private def r918 : FourthWireRow := ⟨![17920, 13824, 13568, 13440], ![18432, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q918 : packedRowUnitsInt r918 = 4334523849361754 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r918) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r918) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r918)]
  decide +kernel

private def r919 : FourthWireRow := ⟨![17920, 14080, 13056, 12928], ![18176, 14336, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q919 : packedRowUnitsInt r919 = 940600658960807 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r919) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r919) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r919)]
  decide +kernel

private def r920 : FourthWireRow := ⟨![17920, 14080, 13184, 12928], ![18176, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q920 : packedRowUnitsInt r920 = 920518263939066 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r920) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r920) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r920)]
  decide +kernel

private def r921 : FourthWireRow := ⟨![17920, 14080, 13184, 13056], ![18176, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q921 : packedRowUnitsInt r921 = 992553697964495 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r921) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r921) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r921)]
  decide +kernel

private def r922 : FourthWireRow := ⟨![17920, 14080, 13312, 12864], ![18176, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q922 : packedRowUnitsInt r922 = 846757451659277 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r922) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r922) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r922)]
  decide +kernel

private def r923 : FourthWireRow := ⟨![17920, 14080, 13312, 12928], ![18176, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q923 : packedRowUnitsInt r923 = 1722088855341448 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r923) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r923) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r923)]
  decide +kernel

private def r924 : FourthWireRow := ⟨![17920, 14080, 13312, 13056], ![18176, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q924 : packedRowUnitsInt r924 = 3521742136519042 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r924) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r924) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r924)]
  decide +kernel

private def r925 : FourthWireRow := ⟨![17920, 14080, 13568, 12800], ![18176, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q925 : packedRowUnitsInt r925 = 5234648738372899 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r925) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r925) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r925)]
  decide +kernel

private def r926 : FourthWireRow := ⟨![17920, 14080, 13568, 13312], ![18432, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q926 : packedRowUnitsInt r926 = 3485314071314484 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r926) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r926) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r926)]
  decide +kernel

private def r927 : FourthWireRow := ⟨![17920, 14080, 13568, 13440], ![18432, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q927 : packedRowUnitsInt r927 = 3521860562910229 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r927) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r927) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r927)]
  decide +kernel

private def r928 : FourthWireRow := ⟨![17920, 14080, 13824, 12800], ![18432, 14336, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q928 : packedRowUnitsInt r928 = 2679243866671558 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r928) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r928) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r928)]
  decide +kernel

private def r929 : FourthWireRow := ⟨![17920, 14080, 13824, 12928], ![18432, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q929 : packedRowUnitsInt r929 = 2813113559412430 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r929) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r929) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r929)]
  decide +kernel

private def r930 : FourthWireRow := ⟨![17920, 14080, 13824, 13056], ![18432, 14336, 14080, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q930 : packedRowUnitsInt r930 = 2912612043273047 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r930) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r930) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r930)]
  decide +kernel

private def r931 : FourthWireRow := ⟨![17920, 14080, 13824, 13184], ![18432, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q931 : packedRowUnitsInt r931 = 2968170831853856 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r931) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r931) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r931)]
  decide +kernel

private def r932 : FourthWireRow := ⟨![17920, 14080, 13824, 13312], ![18432, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q932 : packedRowUnitsInt r932 = 2969546751934976 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r932) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r932) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r932)]
  decide +kernel

private def r933 : FourthWireRow := ⟨![17920, 14080, 13824, 13440], ![18432, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q933 : packedRowUnitsInt r933 = 2908072209638667 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r933) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r933) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r933)]
  decide +kernel

private def r934 : FourthWireRow := ⟨![17920, 14080, 13824, 13568], ![18432, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q934 : packedRowUnitsInt r934 = 5025026657314901 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r934) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r934) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r934)]
  decide +kernel

private def r935 : FourthWireRow := ⟨![17920, 14336, 13056, 12928], ![18176, 14592, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q935 : packedRowUnitsInt r935 = 851470673366408 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r935) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r935) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r935)]
  decide +kernel

private def r936 : FourthWireRow := ⟨![17920, 14336, 13184, 12800], ![18176, 14592, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q936 : packedRowUnitsInt r936 = 1469279415540927 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r936) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r936) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r936)]
  decide +kernel

private def r937 : FourthWireRow := ⟨![17920, 14336, 13184, 13056], ![18176, 14592, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q937 : packedRowUnitsInt r937 = 876471429310438 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r937) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r937) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r937)]
  decide +kernel

private def r938 : FourthWireRow := ⟨![17920, 14336, 13312, 12800], ![18176, 14848, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q938 : packedRowUnitsInt r938 = 2517158065303680 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r938) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r938) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r938)]
  decide +kernel

private def r939 : FourthWireRow := ⟨![17920, 14336, 13312, 12928], ![18176, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q939 : packedRowUnitsInt r939 = 2657007290390916 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r939) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r939) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r939)]
  decide +kernel

private def r940 : FourthWireRow := ⟨![17920, 14336, 13312, 13056], ![18176, 14848, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q940 : packedRowUnitsInt r940 = 2766576479588927 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r940) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r940) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r940)]
  decide +kernel

private def r941 : FourthWireRow := ⟨![17920, 14336, 13312, 13184], ![18176, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q941 : packedRowUnitsInt r941 = 2837147634795760 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r941) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r941) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r941)]
  decide +kernel

private def r942 : FourthWireRow := ⟨![17920, 14336, 13568, 12800], ![18176, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q942 : packedRowUnitsInt r942 = 2269904762120295 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r942) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r942) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r942)]
  decide +kernel

private def r943 : FourthWireRow := ⟨![17920, 14336, 13568, 12928], ![18176, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q943 : packedRowUnitsInt r943 = 2348593204312068 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r943) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r943) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r943)]
  decide +kernel

private def r944 : FourthWireRow := ⟨![17920, 14336, 13568, 13056], ![18176, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q944 : packedRowUnitsInt r944 = 2387383608438679 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r944) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r944) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r944)]
  decide +kernel

private def r945 : FourthWireRow := ⟨![17920, 14336, 13568, 13184], ![18176, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q945 : packedRowUnitsInt r945 = 2377368814476872 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r945) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r945) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r945)]
  decide +kernel

private def r946 : FourthWireRow := ⟨![17920, 14336, 13568, 13312], ![18176, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q946 : packedRowUnitsInt r946 = 4203101695338821 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r946) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r946) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r946)]
  decide +kernel

private def r947 : FourthWireRow := ⟨![17920, 14336, 13824, 12800], ![18176, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q947 : packedRowUnitsInt r947 = 3814438865151888 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r947) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r947) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r947)]
  decide +kernel

private def r948 : FourthWireRow := ⟨![17920, 14336, 13824, 13056], ![18176, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q948 : packedRowUnitsInt r948 = 3728981330295742 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r948) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r948) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r948)]
  decide +kernel

private def r949 : FourthWireRow := ⟨![17920, 14336, 13824, 13312], ![18176, 14592, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q949 : packedRowUnitsInt r949 = 2017579881166896 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r949) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r949) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r949)]
  decide +kernel

private def r950 : FourthWireRow := ⟨![17920, 14336, 13824, 13568], ![18176, 14464, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q950 : packedRowUnitsInt r950 = 932964384564061 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r950) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r950) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r950)]
  decide +kernel

private def r951 : FourthWireRow := ⟨![17920, 14336, 13952, 12544], ![18176, 14592, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q951 : packedRowUnitsInt r951 = 1003692305578761 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r951) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r951) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r951)]
  decide +kernel

private def r952 : FourthWireRow := ⟨![17920, 14336, 14080, 12544], ![18176, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q952 : packedRowUnitsInt r952 = 1774925742974237 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r952) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r952) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r952)]
  decide +kernel

private def r953 : FourthWireRow := ⟨![17920, 14592, 13056, 12800], ![18176, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q953 : packedRowUnitsInt r953 = 2546625905726084 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r953) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r953) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r953)]
  decide +kernel

private def r954 : FourthWireRow := ⟨![17920, 14592, 13696, 12544], ![18176, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q954 : packedRowUnitsInt r954 = 930160840411015 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r954) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r954) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r954)]
  decide +kernel

private def r955 : FourthWireRow := ⟨![17920, 14592, 13824, 12544], ![18176, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q955 : packedRowUnitsInt r955 = 2810643473315533 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r955) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r955) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r955)]
  decide +kernel

private def r956 : FourthWireRow := ⟨![17920, 14592, 13824, 12800], ![18176, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q956 : packedRowUnitsInt r956 = 2716380841344727 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r956) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r956) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r956)]
  decide +kernel

private def r957 : FourthWireRow := ⟨![17920, 14592, 13824, 13056], ![18176, 14848, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q957 : packedRowUnitsInt r957 = 1458551041003695 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r957) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r957) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r957)]
  decide +kernel

private def r958 : FourthWireRow := ⟨![17920, 14592, 14080, 12416], ![18176, 14848, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q958 : packedRowUnitsInt r958 = 720903275422952 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r958) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r958) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r958)]
  decide +kernel

private def r959 : FourthWireRow := ⟨![17920, 14592, 14336, 12544], ![18176, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q959 : packedRowUnitsInt r959 = 992591756208307 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r959) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r959) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r959)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r896, r897, r898, r899, r900, r901, r902, r903, r904, r905, r906, r907, r908, r909, r910, r911, r912, r913, r914, r915, r916, r917, r918, r919, r920, r921, r922, r923, r924, r925, r926, r927, r928, r929, r930, r931, r932, r933, r934, r935, r936, r937, r938, r939, r940, r941, r942, r943, r944, r945, r946, r947, r948, r949, r950, r951, r952, r953, r954, r955, r956, r957, r958, r959]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 896 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 896).take 64 := by
  have h := decode_archiveBlock 896 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_896_960 :
    (((originalFourthWireRows.drop 896).take 64).map packedRowUnitsInt).sum = 140995264480040902 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q896, q897, q898, q899, q900, q901, q902, q903, q904, q905, q906, q907, q908, q909, q910, q911, q912, q913, q914, q915, q916, q917, q918, q919, q920, q921, q922, q923, q924, q925, q926, q927, q928, q929, q930, q931, q932, q933, q934, q935, q936, q937, q938, q939, q940, q941, q942, q943, q944, q945, q946, q947, q948, q949, q950, q951, q952, q953, q954, q955, q956, q957, q958, q959]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
