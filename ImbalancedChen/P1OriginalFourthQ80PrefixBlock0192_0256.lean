import ImbalancedChen.P1OriginalFourthQ80SparseLookup
import ImbalancedChen.P1OriginalFourthRowQ80PrefixLeaves
import ImbalancedChen.P1OriginalFourthManifestSegments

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
open P1OriginalFourthQ80SparseLookup (checkSparse rowUnitsInt_sparse_eq)

private def requests : List (ℕ × ℕ) := [
  (5443, 154666853353863498747200), (5538, 148374211365516992760611), (5632, 142349901322925189184556), (5727, 136460464850951318031820),
  (5777, 133439356968643539712291), (5874, 127729615636832931322314), (5913, 125489251692169240901861), (5971, 122215072383531459449467),
  (6029, 119008875558441631451749), (6067, 116944619936531709700910), (6144, 112848685607236742176147), (6233, 108256812423156114257702),
  (6247, 107548173332373903654546), (6260, 106893446816998060380418), (6325, 103667033330841880669324), (6361, 101913623910379440250691),
  (6371, 101430766353988992800665), (6408, 99659959036689539509788), (6479, 96330732056065342864391), (6489, 95869021278343620753901),
  (6519, 94494445353163636661682), (6525, 94221422784894745665150), (6558, 92731008574683209443248), (6569, 92238401412806657069068),
  (6617, 90113210369563064564571), (6656, 88415442776377413124320), (6666, 87984263956127000191604), (6686, 87126953421368369110732),
  (6707, 86233988495361412433733), (6716, 85853540947212130549983), (6725, 85474439939019837923654), (6730, 85264408967555642105510),
  (6767, 83723015538423389242540), (6775, 83392702210841345781235), (6814, 81797393712915415412033), (6826, 81311502464486740995857),
  (6834, 80988868591173066554244), (6847, 80466789646872013537984), (6867, 79668894219743825096578), (6907, 78092268502805719963493),
  (6910, 77975046245012153917723), (6922, 77507580381442427840348), (6925, 77391069169450602079709), (6928, 77274699844176007658381),
  (6934, 77042386424907223337938), (6958, 76118786817599062660926), (6991, 74863530813634185267649), (7005, 74336107452711244722494),
  (7011, 74110996566015768574956), (7028, 73476195799677258128703), (7038, 73104858731108068633006), (7043, 72919765088693404343612),
  (7048, 72735054068619437289210), (7049, 72698157737187096539905), (7068, 72000026658123434320287), (7092, 71126021754955209441547),
  (7104, 70692288210763563321368), (7117, 70224859454130169671853), (7123, 70009980017125863757228), (7128, 69831326419333451992682),
  (7148, 69120453305466132958851), (7154, 68908355654164091086959), (7164, 68556050148253852459075), (7168, 68415543959319955961856),
  (7174, 68205229667412482699923), (7183, 67890757888228893650260), (7188, 67716568829259803821787), (7189, 67681775318352966933298),
  (7199, 67334651319285731931726), (7201, 67265403298991562725424), (7204, 67161641618946827384329), (7208, 67023498546633305441091),
  (7209, 66988999510434095158999), (7228, 66336303924370649194763), (7229, 66302097908267177412341), (7238, 65994900914226251037655),
  (7250, 65587141613240041390348), (7259, 65282696256808111772034), (7261, 65215201380968929617558), (7271, 64878596304917513978535),
  (7273, 64811448950277285294879), (7275, 64744359415889649441483), (7285, 64409778050524584562825), (7286, 64376399240639887516653),
  (7289, 64276349249667596731801), (7290, 64243028053741125373815), (7298, 63976976394957004281637), (7303, 63811161127608997777463),
  (7309, 63612656272225719710375), (7310, 63579622296275026953498), (7312, 63513597312593430665641), (7316, 63381719119478812419083),
  (7323, 63151482803533392265633), (7329, 62954694285000611816882), (7332, 62856492544535517132589), (7343, 62497515769206570466339),
  (7349, 62302435170361781174039), (7366, 61752477928109704724716), (7367, 61720254822706459912684), (7369, 61655850982746882631816),
  (7373, 61527212689293883275776), (7377, 61398800060005325908306), (7379, 61334678300314758834750), (7389, 61014913947361165481425),
  (7394, 60855558817346974350113), (7399, 60696554478507757746304), (7412, 60284781823383633677075), (7424, 59906779658768948975450),
  (7432, 59655892905064274108570), (7435, 59562039846786747151147), (7445, 59250098765195325906113), (7447, 59187876951056254263375),
  (7450, 59094648104360909100393), (7454, 58970536732659859122874), (7457, 58877598403690354686830), (7470, 58476301478651702474758),
  (7475, 58322576722587497506589), (7478, 58230506977718430181473), (7488, 57924500861462626957542), (7490, 57863464305302219945652),
  (7496, 57680683490336524153662), (7497, 57650267943981839762421), (7500, 57559103391697566750626), (7506, 57377143378290550278734),
  (7512, 57195674888462612504557), (7513, 57165477876849149389993), (7523, 56864256876399508051369), (7537, 56444831057388640896313),
  (7540, 56355299954462371117172), (7545, 56206352228524875193271), (7550, 56057742620622622711751), (7554, 55939098103882874447142),
  (7558, 55820669510874513766378), (7566, 55584459259195459811365), (7570, 55466677182727571725867), (7574, 55349110194395929014380),
  (7578, 55231758085931294989111), (7580, 55173162546633631763566), (7588, 54939316549685503288279), (7590, 54880988960810874848439),
  (7594, 54764494294137689800109), (7609, 54329542139732428329716), (7615, 54156400842945441116803), (7618, 54070009753772799239058),
  (7628, 53782902679507400832570), (7630, 53725640436604251436971), (7635, 53582716637767974671320), (7640, 53440123674342512784513),
  (7650, 53155928658973115912062), (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7680, 52311242306580915984101),
  (7686, 52143721558983999611557), (7691, 52004480439537162722409), (7701, 51726977015654611068931), (7720, 51203306244961074635263),
  (7721, 51175874466778478786369), (7730, 50929571394201299217418), (7732, 50874979735602218336186), (7736, 50765951531297172286756),
  (7751, 50358934641606326465076), (7754, 50277879070274735391099), (7762, 50062296499799881521123), (7771, 49820747946085204961061),
  (7773, 49767211455059779468098), (7775, 49713726171009053092788), (7783, 49500296614660561959590), (7791, 49287684412082730989911),
  (7816, 48628522198995526782640), (7822, 48471503439981538953755), (7824, 48419265107388308395743), (7827, 48341002450844221662595),
  (7833, 48184818271633134565297), (7834, 48158831761002607994814), (7837, 48080947916171009380618), (7844, 47899660066916632016585),
  (7848, 47796343978575675301348), (7870, 47231696658829462330030), (7888, 46774217082156146456239), (7889, 46748920035226947945335),
  (7891, 46698363295462707929288), (7906, 46320773034355658909927), (7921, 45945973259906796498740), (7931, 45697652113280500970142),
  (7936, 45573954051860253193747), (7942, 45425922713422705253308), (7947, 45302901449567874076544), (7949, 45253778939064336891066),
  (7952, 45180187238098190003202), (7967, 44813883285203232394749), (7977, 44571209261056827670698), (7984, 44402063228271873813924),
  (7988, 44305676265518691679879), (7994, 44161460668274232402849), (8010, 43779021798635150179066), (8014, 43683896555596968276980),
  (8024, 43446929278369640365957), (8025, 43423298930362304030105), (8029, 43328898086404247721831), (8051, 42813133812589852355257),
  (8067, 42441677373368872587721), (8070, 42372369897170687131445), (8091, 41890219804902563364440), (8151, 40541408632440187575255),
  (8152, 40519287122625172367631), (8163, 40276722308138999784871), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r192 : FourthWireRow := ⟨![15360, 14592, 13568, 12800], ![15616, 14848, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q192 : packedRowUnitsInt r192 = 1022283970599195 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r192) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r192) hidx]
  decide +kernel

private def r193 : FourthWireRow := ⟨![15360, 14592, 13568, 12928], ![15616, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q193 : packedRowUnitsInt r193 = 1580746133019385 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r193) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r193) hidx]
  decide +kernel

private def r194 : FourthWireRow := ⟨![15360, 14592, 13568, 13056], ![15616, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q194 : packedRowUnitsInt r194 = 3227022348754792 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r194) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r194) hidx]
  decide +kernel

private def r195 : FourthWireRow := ⟨![15360, 14592, 13568, 13312], ![15872, 14848, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q195 : packedRowUnitsInt r195 = 3581505116289710 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r195) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r195) hidx]
  decide +kernel

private def r196 : FourthWireRow := ⟨![15360, 14592, 13568, 13440], ![15872, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q196 : packedRowUnitsInt r196 = 3688781951478626 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r196) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r196) hidx]
  decide +kernel

private def r197 : FourthWireRow := ⟨![15360, 14592, 13824, 12800], ![15616, 14848, 14080, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q197 : packedRowUnitsInt r197 = 872679161656568 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r197) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r197) hidx]
  decide +kernel

private def r198 : FourthWireRow := ⟨![15360, 14592, 13824, 12928], ![15616, 14848, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q198 : packedRowUnitsInt r198 = 1469617380626938 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r198) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r198) hidx]
  decide +kernel

private def r199 : FourthWireRow := ⟨![15360, 14592, 13824, 13056], ![15616, 14848, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q199 : packedRowUnitsInt r199 = 2939388378882653 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r199) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r199) hidx]
  decide +kernel

private def r200 : FourthWireRow := ⟨![15360, 14592, 14080, 12800], ![15616, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q200 : packedRowUnitsInt r200 = 4279310998375450 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r200) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r200) hidx]
  decide +kernel

private def r201 : FourthWireRow := ⟨![15360, 14592, 14080, 13824], ![15616, 14848, 14208, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q201 : packedRowUnitsInt r201 = 1025042952595884 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r201) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r201) hidx]
  decide +kernel

private def r202 : FourthWireRow := ⟨![15360, 14592, 14336, 12544], ![15616, 14848, 14592, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q202 : packedRowUnitsInt r202 = 1008282470055806 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r202) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r202) hidx]
  decide +kernel

private def r203 : FourthWireRow := ⟨![15360, 14592, 14336, 12800], ![15872, 14848, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q203 : packedRowUnitsInt r203 = 4021359184524534 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r203) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r203) hidx]
  decide +kernel

private def r204 : FourthWireRow := ⟨![15360, 14592, 14336, 13056], ![15872, 14848, 14592, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q204 : packedRowUnitsInt r204 = 4059711491268231 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r204) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r204) hidx]
  decide +kernel

private def r205 : FourthWireRow := ⟨![15360, 14592, 14336, 13312], ![15616, 14848, 14592, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q205 : packedRowUnitsInt r205 = 1986241629281585 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r205) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r205) hidx]
  decide +kernel

private def r206 : FourthWireRow := ⟨![15360, 14592, 14336, 13568], ![15616, 14720, 14592, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q206 : packedRowUnitsInt r206 = 923738622439877 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r206) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r206) hidx]
  decide +kernel

private def r207 : FourthWireRow := ⟨![15360, 14848, 13056, 12928], ![15616, 15104, 13184, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q207 : packedRowUnitsInt r207 = 679558545448416 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r207) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r207) hidx]
  decide +kernel

private def r208 : FourthWireRow := ⟨![15360, 14848, 13184, 12928], ![15616, 15104, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q208 : packedRowUnitsInt r208 = 648523720369384 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r208) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r208) hidx]
  decide +kernel

private def r209 : FourthWireRow := ⟨![15360, 14848, 13184, 13056], ![15616, 15104, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q209 : packedRowUnitsInt r209 = 866028574426137 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r209) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r209) hidx]
  decide +kernel

private def r210 : FourthWireRow := ⟨![15360, 14848, 13312, 12800], ![15616, 15360, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q210 : packedRowUnitsInt r210 = 2105793384795095 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r210) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r210) hidx]
  decide +kernel

private def r211 : FourthWireRow := ⟨![15360, 14848, 13312, 12928], ![15616, 15360, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q211 : packedRowUnitsInt r211 = 2653503167892840 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r211) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r211) hidx]
  decide +kernel

private def r212 : FourthWireRow := ⟨![15360, 14848, 13312, 13056], ![15616, 15360, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q212 : packedRowUnitsInt r212 = 2807922245292469 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r212) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r212) hidx]
  decide +kernel

private def r213 : FourthWireRow := ⟨![15360, 14848, 13312, 13184], ![15616, 15360, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q213 : packedRowUnitsInt r213 = 2932483691264440 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r213) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r213) hidx]
  decide +kernel

private def r214 : FourthWireRow := ⟨![15360, 14848, 13568, 12800], ![15616, 15360, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q214 : packedRowUnitsInt r214 = 1842170959683484 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r214) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r214) hidx]
  decide +kernel

private def r215 : FourthWireRow := ⟨![15360, 14848, 13568, 12928], ![15616, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q215 : packedRowUnitsInt r215 = 2404226879490886 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r215) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r215) hidx]
  decide +kernel

private def r216 : FourthWireRow := ⟨![15360, 14848, 13568, 13056], ![15616, 15360, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q216 : packedRowUnitsInt r216 = 2496721926359533 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r216) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r216) hidx]
  decide +kernel

private def r217 : FourthWireRow := ⟨![15360, 14848, 13568, 13184], ![15616, 15360, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q217 : packedRowUnitsInt r217 = 2549742608327919 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r217) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r217) hidx]
  decide +kernel

private def r218 : FourthWireRow := ⟨![15360, 14848, 13568, 13312], ![15872, 15360, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q218 : packedRowUnitsInt r218 = 4802770147273173 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r218) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r218) hidx]
  decide +kernel

private def r219 : FourthWireRow := ⟨![15360, 14848, 13568, 13440], ![15872, 15360, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q219 : packedRowUnitsInt r219 = 4665943669088609 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r219) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r219) hidx]
  decide +kernel

private def r220 : FourthWireRow := ⟨![15360, 14848, 13824, 12800], ![15616, 15104, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q220 : packedRowUnitsInt r220 = 2105453856258551 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r220) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r220) hidx]
  decide +kernel

private def r221 : FourthWireRow := ⟨![15360, 14848, 13824, 12928], ![15616, 15104, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q221 : packedRowUnitsInt r221 = 2178705982079863 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r221) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r221) hidx]
  decide +kernel

private def r222 : FourthWireRow := ⟨![15360, 14848, 13824, 13056], ![15616, 15104, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q222 : packedRowUnitsInt r222 = 4103293424139299 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r222) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r222) hidx]
  decide +kernel

private def r223 : FourthWireRow := ⟨![15360, 14848, 13824, 13312], ![15616, 15104, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q223 : packedRowUnitsInt r223 = 3850326322258554 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r223) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r223) hidx]
  decide +kernel

private def r224 : FourthWireRow := ⟨![15360, 14848, 13824, 13568], ![15616, 15104, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q224 : packedRowUnitsInt r224 = 2012414552367599 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r224) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r224) hidx]
  decide +kernel

private def r225 : FourthWireRow := ⟨![15360, 14848, 14080, 12544], ![15616, 15104, 14336, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q225 : packedRowUnitsInt r225 = 1206501556952900 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r225) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r225) hidx]
  decide +kernel

private def r226 : FourthWireRow := ⟨![15360, 14848, 14336, 12544], ![15616, 15104, 14592, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q226 : packedRowUnitsInt r226 = 895902405128472 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r226) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r226) hidx]
  decide +kernel

private def r227 : FourthWireRow := ⟨![15360, 14848, 14336, 12800], ![15616, 15104, 14592, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q227 : packedRowUnitsInt r227 = 2638645417231567 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r227) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r227) hidx]
  decide +kernel

private def r228 : FourthWireRow := ⟨![15360, 14848, 14592, 12544], ![15616, 15104, 14848, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q228 : packedRowUnitsInt r228 = 1295881966293917 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r228) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r228) hidx]
  decide +kernel

private def r229 : FourthWireRow := ⟨![15360, 14848, 14592, 12800], ![15616, 15104, 14848, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q229 : packedRowUnitsInt r229 = 1180916268209010 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r229) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r229) hidx]
  decide +kernel

private def r230 : FourthWireRow := ⟨![15360, 15104, 13184, 12800], ![15616, 15360, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q230 : packedRowUnitsInt r230 = 1121487536974849 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r230) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r230) hidx]
  decide +kernel

private def r231 : FourthWireRow := ⟨![15360, 15104, 13184, 13056], ![15616, 15360, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q231 : packedRowUnitsInt r231 = 751844911931317 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r231) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r231) hidx]
  decide +kernel

private def r232 : FourthWireRow := ⟨![15360, 15104, 13824, 12800], ![15616, 15360, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q232 : packedRowUnitsInt r232 = 3025665672038951 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r232) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r232) hidx]
  decide +kernel

private def r233 : FourthWireRow := ⟨![15360, 15104, 13824, 13056], ![15616, 15360, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q233 : packedRowUnitsInt r233 = 1721203604851032 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r233) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r233) hidx]
  decide +kernel

private def r234 : FourthWireRow := ⟨![15360, 15104, 13952, 12544], ![15616, 15360, 14080, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q234 : packedRowUnitsInt r234 = 678046152697651 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r234) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r234) hidx]
  decide +kernel

private def r235 : FourthWireRow := ⟨![15360, 15104, 14080, 12544], ![15616, 15360, 14336, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q235 : packedRowUnitsInt r235 = 1107063535440158 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r235) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r235) hidx]
  decide +kernel

private def r236 : FourthWireRow := ⟨![15360, 15104, 14336, 12544], ![15616, 15360, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q236 : packedRowUnitsInt r236 = 1147116180726005 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r236) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r236) hidx]
  decide +kernel

private def r237 : FourthWireRow := ⟨![15616, 13568, 13312, 13056], ![15872, 13824, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q237 : packedRowUnitsInt r237 = 508286241360751 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r237) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r237) hidx]
  decide +kernel

private def r238 : FourthWireRow := ⟨![15616, 13568, 13312, 13184], ![15872, 13824, 13568, 13248], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q238 : packedRowUnitsInt r238 = 244813175589482 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r238) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r238) hidx]
  decide +kernel

private def r239 : FourthWireRow := ⟨![15616, 13568, 13312, 13248], ![15872, 13824, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q239 : packedRowUnitsInt r239 = 227071915915880 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r239) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r239) hidx]
  decide +kernel

private def r240 : FourthWireRow := ⟨![15616, 13824, 13184, 12800], ![15872, 14080, 13312, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q240 : packedRowUnitsInt r240 = 238683907049206 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r240) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r240) hidx]
  decide +kernel

private def r241 : FourthWireRow := ⟨![15616, 13824, 13184, 13056], ![15872, 14080, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q241 : packedRowUnitsInt r241 = 374227372011406 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r241) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r241) hidx]
  decide +kernel

private def r242 : FourthWireRow := ⟨![15616, 13824, 13312, 12800], ![15872, 14080, 13568, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q242 : packedRowUnitsInt r242 = 749129939252415 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r242) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r242) hidx]
  decide +kernel

private def r243 : FourthWireRow := ⟨![15616, 13824, 13312, 13056], ![15872, 14080, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q243 : packedRowUnitsInt r243 = 762374774849283 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r243) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r243) hidx]
  decide +kernel

private def r244 : FourthWireRow := ⟨![15616, 13824, 13312, 13184], ![15744, 14080, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q244 : packedRowUnitsInt r244 = 382995196580157 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r244) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r244) hidx]
  decide +kernel

private def r245 : FourthWireRow := ⟨![15616, 13824, 13568, 12800], ![15872, 14080, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q245 : packedRowUnitsInt r245 = 1445168669345521 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r245) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r245) hidx]
  decide +kernel

private def r246 : FourthWireRow := ⟨![15616, 13824, 13568, 13056], ![15872, 14080, 13824, 13120], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q246 : packedRowUnitsInt r246 = 403819030618968 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r246) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r246) hidx]
  decide +kernel

private def r247 : FourthWireRow := ⟨![15616, 13824, 13568, 13120], ![15872, 14080, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q247 : packedRowUnitsInt r247 = 1040790146863663 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r247) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r247) hidx]
  decide +kernel

private def r248 : FourthWireRow := ⟨![15616, 13824, 13568, 13184], ![15872, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q248 : packedRowUnitsInt r248 = 2134816187489772 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r248) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r248) hidx]
  decide +kernel

private def r249 : FourthWireRow := ⟨![15616, 13824, 13568, 13312], ![15872, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q249 : packedRowUnitsInt r249 = 2313731398808258 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r249) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r249) hidx]
  decide +kernel

private def r250 : FourthWireRow := ⟨![15616, 13824, 13568, 13440], ![15872, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q250 : packedRowUnitsInt r250 = 2486173856133901 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r250) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r250) hidx]
  decide +kernel

private def r251 : FourthWireRow := ⟨![15616, 14080, 13184, 13056], ![15872, 14336, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q251 : packedRowUnitsInt r251 = 498706110293415 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r251) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r251) hidx]
  decide +kernel

private def r252 : FourthWireRow := ⟨![15616, 14080, 13312, 12800], ![15872, 14336, 13568, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q252 : packedRowUnitsInt r252 = 377402577618374 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r252) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r252) hidx]
  decide +kernel

private def r253 : FourthWireRow := ⟨![15616, 14080, 13312, 12928], ![15872, 14336, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q253 : packedRowUnitsInt r253 = 937619562166739 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r253) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r253) hidx]
  decide +kernel

private def r254 : FourthWireRow := ⟨![15616, 14080, 13312, 13056], ![15872, 14336, 13568, 13120], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q254 : packedRowUnitsInt r254 = 494108368353958 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r254) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r254) hidx]
  decide +kernel

private def r255 : FourthWireRow := ⟨![15616, 14080, 13312, 13120], ![15872, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q255 : packedRowUnitsInt r255 = 1023688214634980 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r255) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r255) hidx]
  decide +kernel

private def archivedRows : List FourthWireRow := [r192, r193, r194, r195, r196, r197, r198, r199, r200, r201, r202, r203, r204, r205, r206, r207, r208, r209, r210, r211, r212, r213, r214, r215, r216, r217, r218, r219, r220, r221, r222, r223, r224, r225, r226, r227, r228, r229, r230, r231, r232, r233, r234, r235, r236, r237, r238, r239, r240, r241, r242, r243, r244, r245, r246, r247, r248, r249, r250, r251, r252, r253, r254, r255]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 192 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 192).take 64 := by
  have h := decode_archiveBlock 192 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_192_256 :
    (((originalFourthWireRows.drop 192).take 64).map packedRowUnitsInt).sum = 114805177300077443 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q192, q193, q194, q195, q196, q197, q198, q199, q200, q201, q202, q203, q204, q205, q206, q207, q208, q209, q210, q211, q212, q213, q214, q215, q216, q217, q218, q219, q220, q221, q222, q223, q224, q225, q226, q227, q228, q229, q230, q231, q232, q233, q234, q235, q236, q237, q238, q239, q240, q241, q242, q243, q244, q245, q246, q247, q248, q249, q250, q251, q252, q253, q254, q255]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
