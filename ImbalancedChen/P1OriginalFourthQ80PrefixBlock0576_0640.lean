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
  (5748, 135185067273449438105284), (5826, 130530336755345494166249), (5855, 128832484605973633021518), (5961, 122774706345418070321643),
  (5971, 122215072383531459449467), (6052, 117756044215072895490757), (6067, 116944619936531709700910), (6095, 115441803963817840537218),
  (6116, 114324755901939867821612), (6204, 109736473468962642596895), (6213, 109275564877647925372544), (6233, 108256812423156114257702),
  (6260, 106893446816998060380418), (6282, 105792646483653687459439), (6312, 104306055949619708076646), (6341, 102884810428839137450231),
  (6361, 101913623910379440250691), (6374, 101286263705858544458788), (6420, 99090946604319302845871), (6460, 97212854474546988294236),
  (6479, 96330732056065342864391), (6489, 95869021278343620753901), (6517, 94585592730990339512014), (6535, 93767781552208392297254),
  (6558, 92731008574683209443248), (6577, 91881454015108806706579), (6617, 90113210369563064564571), (6637, 89239336913927664513395),
  (6646, 88848309725271695773689), (6696, 86700813101519538807149), (6711, 86064734258380887541062), (6751, 84386794879625933319880),
  (6757, 84137384266227274725643), (6787, 82899196636651239278252), (6814, 81797393712915415412033), (6817, 81675702287451253655068),
  (6827, 81271116696410006290857), (6837, 80868147180515886636169), (6867, 79668894219743825096578), (6872, 79470421492723318315084),
  (6890, 78759223415638559498787), (6895, 78562583937261829404873), (6897, 78484039368820650427759), (6905, 78170495852627524769934),
  (6925, 77391069169450602079709), (6928, 77274699844176007658381), (6943, 76694977768604161092927), (6953, 76310458943302259430853),
  (6968, 75736614680239428563226), (6978, 75356002090849399575283), (7001, 74486490350791724777758), (7008, 74223482530969929172749),
  (7033, 73290335474854977091615), (7056, 72440311097559494305386), (7058, 72366777983276573451729), (7062, 72219894695340663996802),
  (7068, 72000026658123434320287), (7078, 71634796288136358625753), (7082, 71489129157526915171682), (7083, 71452750275511599166633),
  (7087, 71307386236542030118021), (7088, 71271083080177915809013), (7099, 70872746360940732748223), (7108, 70548193036952954270898),
  (7113, 70368412858409117653568), (7128, 69831326419333451992682), (7138, 69475142537271139221492), (7143, 69297611322307613053266),
  (7179, 68030375160528878501715), (7189, 67681775318352966933298), (7194, 67508029067001957962533), (7199, 67334651319285731931726),
  (7207, 67058012271945978860484), (7209, 66988999510434095158999), (7224, 66473274190907742170774), (7228, 66336303924370649194763),
  (7229, 66302097908267177412341), (7230, 66267906505146186383686), (7237, 66028975543460359846125), (7249, 65621041513951198827982),
  (7250, 65587141613240041390348), (7255, 65417860098071555582261), (7270, 64912191673746354982730), (7281, 64543437449235753285804),
  (7284, 64443171272773800965815), (7285, 64409778050524584562825), (7312, 63513597312593430665641), (7319, 63282960666236144533052),
  (7322, 63184330843147664169017), (7332, 62856492544535517132589), (7339, 62627853619223106889740), (7349, 62302435170361781174039),
  (7351, 62237521839502457826356), (7353, 62172665229921171982929), (7359, 61978435450588217842218), (7368, 61688045842073121272816),
  (7369, 61655850982746882631816), (7371, 61591503614169778410082), (7373, 61527212689293883275776), (7389, 61014913947361165481425),
  (7392, 60919258750363951303281), (7394, 60855558817346974350113), (7397, 60760114146575044224524), (7414, 60221641922011255796296),
  (7419, 60064036464111070798476), (7440, 59405895871652457633926), (7445, 59250098765195325906113), (7451, 59063599508485262585086),
  (7455, 58939543466738065480215), (7457, 58877598403690354686830), (7463, 58692094722326023687220), (7478, 58230506977718430181473),
  (7482, 58107939757197209373911), (7483, 58077332293917839338476), (7484, 58046738560690255065195), (7486, 57985592271021385919658),
  (7490, 57863464305302219945652), (7493, 57772012262791423678867), (7496, 57680683490336524153662), (7505, 57407435894242939082053),
  (7506, 57377143378290550278734), (7508, 57316599303355941998589), (7513, 57165477876849149389993), (7517, 57044826099437054155584),
  (7520, 56954480256184871891597), (7533, 56564395590622528144973), (7534, 56534484119301988308815), (7537, 56444831057388640896313),
  (7561, 55731989640164110907001), (7564, 55643431020633376275561), (7566, 55584459259195459811365), (7568, 55525541321917840170125),
  (7578, 55231758085931294989111), (7590, 54880988960810874848439), (7592, 54822714884256601502814), (7597, 54677263639440557890285),
  (7605, 54445235963259283892801), (7607, 54387362405098883155438), (7609, 54329542139732428329716), (7619, 54041239304000650698428),
  (7620, 54012482138855463217389), (7623, 53926290319106526347117), (7628, 53782902679507400832570), (7630, 53725640436604251436971),
  (7640, 53440123674342512784513), (7654, 53042620028524337143620), (7660, 52873052206968633639263), (7680, 52311242306580915984101),
  (7686, 52143721558983999611557), (7691, 52004480439537162722409), (7701, 51726977015654611068931), (7712, 51423227487504155493032),
  (7726, 51038909948399361751129), (7733, 50847703300065893202379), (7742, 50602796635195829411361), (7752, 50331903252565678809162),
  (7754, 50277879070274735391099), (7756, 50223906328489827007428), (7762, 50062296499799881521123), (7766, 49954813365112330714433),
  (7772, 49793973298168488543382), (7775, 49713726171009053092788), (7783, 49500296614660561959590), (7785, 49447066998191251182373),
  (7791, 49287684412082730989911), (7792, 49261165279096767668492), (7795, 49181684330091386925237), (7802, 48996674349803692231816),
  (7806, 48891234119815547374353), (7812, 48733454747872871018181), (7816, 48628522198995526782640), (7827, 48341002450844221662595),
  (7844, 47899660066916632016585), (7849, 47770546400171449226547), (7858, 47538933551810014977503), (7865, 47359492832041765839450),
  (7888, 46774217082156146456239), (7889, 46748920035226947945335), (7891, 46698363295462707929288), (7894, 46622621526661980171269),
  (7895, 46597399149456077823665), (7900, 46471473723391429888348), (7910, 46220553990583053960174), (7921, 45945973259906796498740),
  (7931, 45697652113280500970142), (7942, 45425922713422705253308), (7978, 44547008979669948002497), (7984, 44402063228271873813924),
  (7988, 44305676265518691679879), (7989, 44281609940716987627220), (7990, 44257555776518084463055), (7992, 44209483918431747766532),
  (7999, 44041615051848457939158), (8040, 43070289037065047164863), (8067, 42441677373368872587721), (8070, 42372369897170687131445),
  (8088, 41958777250075662683484), (8090, 41913060411211089006994), (8091, 41890219804902563364440), (8092, 41867391070288368396326),
  (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r576 : FourthWireRow := ⟨![16384, 14848, 13568, 13312], ![16640, 15104, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q576 : packedRowUnitsInt r576 = 2113627798132679 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r576) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r576) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r576)]
  decide +kernel

private def r577 : FourthWireRow := ⟨![16384, 14848, 13824, 12800], ![16640, 15104, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q577 : packedRowUnitsInt r577 = 3118835924219335 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r577) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r577) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r577)]
  decide +kernel

private def r578 : FourthWireRow := ⟨![16384, 14848, 13824, 13056], ![16640, 15104, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q578 : packedRowUnitsInt r578 = 1766889740294695 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r578) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r578) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r578)]
  decide +kernel

private def r579 : FourthWireRow := ⟨![16384, 14848, 13952, 12544], ![16640, 15104, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q579 : packedRowUnitsInt r579 = 856704621221405 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r579) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r579) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r579)]
  decide +kernel

private def r580 : FourthWireRow := ⟨![16384, 14848, 14080, 12544], ![16640, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q580 : packedRowUnitsInt r580 = 1479036259775557 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r580) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r580) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r580)]
  decide +kernel

private def r581 : FourthWireRow := ⟨![16384, 14848, 14336, 12544], ![16640, 15104, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q581 : packedRowUnitsInt r581 = 1185520798860010 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r581) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r581) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r581)]
  decide +kernel

private def r582 : FourthWireRow := ⟨![16384, 15104, 13056, 12800], ![16640, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q582 : packedRowUnitsInt r582 = 2225877513986639 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r582) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r582) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r582)]
  decide +kernel

private def r583 : FourthWireRow := ⟨![16384, 15104, 13696, 12544], ![16640, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q583 : packedRowUnitsInt r583 = 786514688648308 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r583) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r583) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r583)]
  decide +kernel

private def r584 : FourthWireRow := ⟨![16384, 15104, 13824, 12544], ![16640, 15360, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q584 : packedRowUnitsInt r584 = 2250276226097331 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r584) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r584) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r584)]
  decide +kernel

private def r585 : FourthWireRow := ⟨![16384, 15104, 13824, 12800], ![16640, 15360, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q585 : packedRowUnitsInt r585 = 1274036550401850 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r585) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r585) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r585)]
  decide +kernel

private def r586 : FourthWireRow := ⟨![16384, 15360, 13056, 12800], ![16896, 15872, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q586 : packedRowUnitsInt r586 = 3038765292444329 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r586) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r586) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r586)]
  decide +kernel

private def r587 : FourthWireRow := ⟨![16384, 15360, 13056, 12928], ![16896, 15872, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q587 : packedRowUnitsInt r587 = 3008768369806741 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r587) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r587) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r587)]
  decide +kernel

private def r588 : FourthWireRow := ⟨![16384, 15360, 13312, 12800], ![16640, 15616, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q588 : packedRowUnitsInt r588 = 2447378079646180 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r588) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r588) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r588)]
  decide +kernel

private def r589 : FourthWireRow := ⟨![16384, 15360, 13440, 12544], ![16640, 15616, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q589 : packedRowUnitsInt r589 = 718200577792743 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r589) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r589) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r589)]
  decide +kernel

private def r590 : FourthWireRow := ⟨![16384, 15360, 13568, 12544], ![16640, 15616, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q590 : packedRowUnitsInt r590 = 1197911627998032 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r590) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r590) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r590)]
  decide +kernel

private def r591 : FourthWireRow := ⟨![16384, 15360, 13568, 12800], ![16640, 15616, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q591 : packedRowUnitsInt r591 = 1094568247770617 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r591) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r591) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r591)]
  decide +kernel

private def r592 : FourthWireRow := ⟨![16384, 15360, 13824, 12544], ![16640, 15616, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q592 : packedRowUnitsInt r592 = 888810753602224 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r592) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r592) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r592)]
  decide +kernel

private def r593 : FourthWireRow := ⟨![16384, 15616, 13312, 12544], ![16640, 15872, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q593 : packedRowUnitsInt r593 = 1062333172076478 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r593) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r593) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r593)]
  decide +kernel

private def r594 : FourthWireRow := ⟨![16384, 15872, 13056, 12544], ![16640, 16128, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q594 : packedRowUnitsInt r594 = 929780870607226 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r594) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r594) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r594)]
  decide +kernel

private def r595 : FourthWireRow := ⟨![16384, 16128, 12800, 12544], ![16640, 16384, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q595 : packedRowUnitsInt r595 = 799738749234029 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r595) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r595) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r595)]
  decide +kernel

private def r596 : FourthWireRow := ⟨![16640, 13824, 13312, 13184], ![16896, 14080, 13440, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q596 : packedRowUnitsInt r596 = 1232890643464160 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r596) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r596) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r596)]
  decide +kernel

private def r597 : FourthWireRow := ⟨![16640, 13824, 13440, 13056], ![16896, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q597 : packedRowUnitsInt r597 = 2153161214562235 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r597) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r597) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r597)]
  decide +kernel

private def r598 : FourthWireRow := ⟨![16640, 14080, 13184, 13056], ![16896, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q598 : packedRowUnitsInt r598 = 1066271336273611 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r598) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r598) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r598)]
  decide +kernel

private def r599 : FourthWireRow := ⟨![16640, 14080, 13312, 13056], ![16896, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q599 : packedRowUnitsInt r599 = 3882621658821624 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r599) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r599) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r599)]
  decide +kernel

private def r600 : FourthWireRow := ⟨![16640, 14080, 13568, 12928], ![16896, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q600 : packedRowUnitsInt r600 = 1781879515120969 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r600) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r600) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r600)]
  decide +kernel

private def r601 : FourthWireRow := ⟨![16640, 14080, 13824, 12864], ![16896, 14336, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q601 : packedRowUnitsInt r601 = 831439338844215 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r601) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r601) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r601)]
  decide +kernel

private def r602 : FourthWireRow := ⟨![16640, 14080, 13824, 12928], ![16896, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q602 : packedRowUnitsInt r602 = 1687804788427309 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r602) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r602) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r602)]
  decide +kernel

private def r603 : FourthWireRow := ⟨![16640, 14080, 13824, 13056], ![16896, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q603 : packedRowUnitsInt r603 = 3435228215102828 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r603) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r603) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r603)]
  decide +kernel

private def r604 : FourthWireRow := ⟨![16640, 14336, 13184, 13056], ![16896, 14592, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q604 : packedRowUnitsInt r604 = 976115823453488 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r604) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r604) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r604)]
  decide +kernel

private def r605 : FourthWireRow := ⟨![16640, 14336, 13312, 12928], ![16896, 14592, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q605 : packedRowUnitsInt r605 = 1692271581969305 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r605) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r605) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r605)]
  decide +kernel

private def r606 : FourthWireRow := ⟨![16640, 14336, 13312, 13056], ![16896, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q606 : packedRowUnitsInt r606 = 3485186952508522 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r606) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r606) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r606)]
  decide +kernel

private def r607 : FourthWireRow := ⟨![16640, 14336, 13568, 12864], ![16896, 14592, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q607 : packedRowUnitsInt r607 = 786592881855234 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r607) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r607) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r607)]
  decide +kernel

private def r608 : FourthWireRow := ⟨![16640, 14336, 13568, 12928], ![16896, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q608 : packedRowUnitsInt r608 = 1593192041415979 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r608) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r608) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r608)]
  decide +kernel

private def r609 : FourthWireRow := ⟨![16640, 14336, 13568, 13056], ![16896, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q609 : packedRowUnitsInt r609 = 3226092944926489 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r609) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r609) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r609)]
  decide +kernel

private def r610 : FourthWireRow := ⟨![16640, 14336, 13824, 12800], ![16896, 14848, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q610 : packedRowUnitsInt r610 = 2439025769984419 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r610) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r610) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r610)]
  decide +kernel

private def r611 : FourthWireRow := ⟨![16640, 14336, 13824, 12928], ![16896, 14848, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q611 : packedRowUnitsInt r611 = 2561910182057689 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r611) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r611) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r611)]
  decide +kernel

private def r612 : FourthWireRow := ⟨![16640, 14336, 13824, 13056], ![16896, 14848, 14080, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q612 : packedRowUnitsInt r612 = 2651356238240279 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r612) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r612) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r612)]
  decide +kernel

private def r613 : FourthWireRow := ⟨![16640, 14336, 13824, 13184], ![16896, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q613 : packedRowUnitsInt r613 = 4678329370938918 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r613) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r613) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r613)]
  decide +kernel

private def r614 : FourthWireRow := ⟨![16640, 14336, 13824, 13312], ![16896, 14592, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q614 : packedRowUnitsInt r614 = 2812748790378173 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r614) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r614) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r614)]
  decide +kernel

private def r615 : FourthWireRow := ⟨![16640, 14336, 13824, 13440], ![16896, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q615 : packedRowUnitsInt r615 = 2761809615209315 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r615) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r615) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r615)]
  decide +kernel

private def r616 : FourthWireRow := ⟨![16640, 14336, 13824, 13568], ![16896, 14592, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q616 : packedRowUnitsInt r616 = 4784791903594505 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r616) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r616) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r616)]
  decide +kernel

private def r617 : FourthWireRow := ⟨![16640, 14336, 14080, 12800], ![16896, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q617 : packedRowUnitsInt r617 = 2175709329203176 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r617) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r617) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r617)]
  decide +kernel

private def r618 : FourthWireRow := ⟨![16640, 14336, 14080, 12928], ![16896, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q618 : packedRowUnitsInt r618 = 2234867798731906 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r618) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r618) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r618)]
  decide +kernel

private def r619 : FourthWireRow := ⟨![16640, 14336, 14080, 13056], ![16896, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q619 : packedRowUnitsInt r619 = 2250937217840356 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r619) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r619) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r619)]
  decide +kernel

private def r620 : FourthWireRow := ⟨![16640, 14592, 13056, 12928], ![16896, 14848, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q620 : packedRowUnitsInt r620 = 837093987655472 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r620) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r620) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r620)]
  decide +kernel

private def r621 : FourthWireRow := ⟨![16640, 14592, 13184, 12928], ![16896, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q621 : packedRowUnitsInt r621 = 813255443275381 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r621) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r621) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r621)]
  decide +kernel

private def r622 : FourthWireRow := ⟨![16640, 14592, 13184, 13056], ![16896, 14848, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q622 : packedRowUnitsInt r622 = 869934470004587 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r622) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r622) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r622)]
  decide +kernel

private def r623 : FourthWireRow := ⟨![16640, 14592, 13312, 12928], ![16896, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q623 : packedRowUnitsInt r623 = 1501445642588632 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r623) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r623) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r623)]
  decide +kernel

private def r624 : FourthWireRow := ⟨![16640, 14592, 13312, 13056], ![16896, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q624 : packedRowUnitsInt r624 = 3022891375150860 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r624) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r624) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r624)]
  decide +kernel

private def r625 : FourthWireRow := ⟨![16640, 14592, 13568, 12800], ![16896, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q625 : packedRowUnitsInt r625 = 4424562125861427 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r625) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r625) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r625)]
  decide +kernel

private def r626 : FourthWireRow := ⟨![16640, 14592, 13824, 13312], ![16896, 14848, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q626 : packedRowUnitsInt r626 = 2177067071530261 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r626) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r626) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r626)]
  decide +kernel

private def r627 : FourthWireRow := ⟨![16640, 14592, 13824, 13568], ![16896, 14720, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q627 : packedRowUnitsInt r627 = 1055198437349016 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r627) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r627) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r627)]
  decide +kernel

private def r628 : FourthWireRow := ⟨![16640, 14592, 14080, 13312], ![16896, 14848, 14208, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q628 : packedRowUnitsInt r628 = 864108085406090 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r628) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r628) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r628)]
  decide +kernel

private def r629 : FourthWireRow := ⟨![16640, 14592, 14208, 12544], ![16896, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q629 : packedRowUnitsInt r629 = 889179103489465 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r629) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r629) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r629)]
  decide +kernel

private def r630 : FourthWireRow := ⟨![16640, 14592, 14336, 12544], ![16896, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q630 : packedRowUnitsInt r630 = 1534946326738836 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r630) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r630) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r630)]
  decide +kernel

private def r631 : FourthWireRow := ⟨![16640, 14592, 14336, 12800], ![16896, 14848, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q631 : packedRowUnitsInt r631 = 1508946370056253 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r631) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r631) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r631)]
  decide +kernel

private def r632 : FourthWireRow := ⟨![16640, 14848, 13184, 12800], ![16896, 15104, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q632 : packedRowUnitsInt r632 = 1271943543706042 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r632) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r632) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r632)]
  decide +kernel

private def r633 : FourthWireRow := ⟨![16640, 14848, 13184, 13056], ![16896, 15104, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q633 : packedRowUnitsInt r633 = 746485189193919 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r633) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r633) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r633)]
  decide +kernel

private def r634 : FourthWireRow := ⟨![16640, 14848, 13312, 12800], ![16896, 15360, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q634 : packedRowUnitsInt r634 = 3742434123551762 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r634) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r634) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r634)]
  decide +kernel

private def r635 : FourthWireRow := ⟨![16640, 14848, 13312, 12928], ![16896, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q635 : packedRowUnitsInt r635 = 3838059652605495 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r635) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r635) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r635)]
  decide +kernel

private def r636 : FourthWireRow := ⟨![16640, 14848, 13312, 13056], ![16896, 15360, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q636 : packedRowUnitsInt r636 = 3856411627281840 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r636) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r636) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r636)]
  decide +kernel

private def r637 : FourthWireRow := ⟨![16640, 14848, 13312, 13184], ![16896, 15360, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q637 : packedRowUnitsInt r637 = 3777812416855201 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r637) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r637) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r637)]
  decide +kernel

private def r638 : FourthWireRow := ⟨![16640, 14848, 13568, 13312], ![16896, 15104, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q638 : packedRowUnitsInt r638 = 1904912612046549 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r638) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r638) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r638)]
  decide +kernel

private def r639 : FourthWireRow := ⟨![16640, 14848, 13824, 12800], ![16896, 15104, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q639 : packedRowUnitsInt r639 = 2874012965792511 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r639) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r639) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r639)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r576, r577, r578, r579, r580, r581, r582, r583, r584, r585, r586, r587, r588, r589, r590, r591, r592, r593, r594, r595, r596, r597, r598, r599, r600, r601, r602, r603, r604, r605, r606, r607, r608, r609, r610, r611, r612, r613, r614, r615, r616, r617, r618, r619, r620, r621, r622, r623, r624, r625, r626, r627, r628, r629, r630, r631, r632, r633, r634, r635, r636, r637, r638, r639]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 576 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 576).take 64 := by
  have h := decode_archiveBlock 576 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_576_640 :
    (((originalFourthWireRows.drop 576).take 64).map packedRowUnitsInt).sum = 130936511585680711 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q576, q577, q578, q579, q580, q581, q582, q583, q584, q585, q586, q587, q588, q589, q590, q591, q592, q593, q594, q595, q596, q597, q598, q599, q600, q601, q602, q603, q604, q605, q606, q607, q608, q609, q610, q611, q612, q613, q614, q615, q616, q617, q618, q619, q620, q621, q622, q623, q624, q625, q626, q627, q628, q629, q630, q631, q632, q633, q634, q635, q636, q637, q638, q639]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
