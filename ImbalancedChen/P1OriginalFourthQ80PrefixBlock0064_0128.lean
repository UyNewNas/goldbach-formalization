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
  (5538, 148374211365516992760611), (5566, 146558953253039623050107), (5651, 141156178781980084567554), (5708, 137622599356991604936238),
  (5765, 134159539271233320568512), (5786, 132901233512724987712690), (5851, 129065625416535586278734), (5874, 127729615636832931322314),
  (5879, 127440633199364924519283), (5944, 123730737310274090387000), (5980, 121713129783955466151845), (5990, 121157330762960758584141),
  (5993, 120990983357251508247213), (6009, 120106847199545973966428), (6101, 115121769806736764001976), (6106, 114855611443560079995205),
  (6125, 113848648120844194392357), (6173, 111335844570076608156120), (6183, 110817915224287968593273), (6202, 109839106367829493993293),
  (6222, 108816190866737590649029), (6237, 108053967796178489965814), (6259, 106943697985808722960045), (6270, 106391963467528930801992),
  (6318, 104010735466538390738260), (6332, 103324232539437575168050), (6357, 102107276884551250904589), (6376, 101190019416160953232694),
  (6415, 99327720642874702344133), (6427, 98760216445174827029924), (6432, 98524518033698550457783), (6440, 98148330481201447676427),
  (6463, 97073146615477248420672), (6469, 96794209855122187797735), (6479, 96330732056065342864391), (6531, 93949028804832025212614),
  (6550, 93090583737349803819130), (6608, 90508676516728940743511), (6617, 90113210369563064564571), (6622, 89894103952538821340691),
  (6627, 89675423268679253326745), (6637, 89239336913927664513395), (6666, 87984263956127000191604), (6676, 87554768940992138301794),
  (6724, 85516495873680772550597), (6775, 83392702210841345781235), (6794, 82612404509573632942628), (6807, 82081908059597462399260),
  (6808, 82041214456942615744838), (6813, 81837989944203475611409), (6814, 81797393712915415412033), (6834, 80988868591173066554244),
  (6873, 79430774896235281849570), (6883, 79035186810067483111022), (6918, 77663149562318748389550), (6948, 76502522429388514772429),
  (6972, 75584182718193103029485), (6988, 74976945135326342134263), (6991, 74863530813634185267649), (7003, 74411267983723799341401),
  (7011, 74110996566015768574956), (7052, 72587560419242162464553), (7080, 71561932394754097700181), (7090, 71198522165067641759827),
  (7104, 70692288210763563321368), (7118, 70189008674430364085448), (7128, 69831326419333451992682), (7148, 69120453305466132958851),
  (7168, 68415543959319955961856), (7188, 67716568829259803821787), (7189, 67681775318352966933298), (7224, 66473274190907742170774),
  (7250, 65587141613240041390348), (7287, 64343034839568631718897), (7302, 63844295469721084139646), (7303, 63811161127608997777463),
  (7328, 62987456708109589775842), (7329, 62954694285000611816882), (7339, 62627853619223106889740), (7349, 62302435170361781174039),
  (7353, 62172665229921171982929), (7365, 61784715161746721914948), (7366, 61752477928109704724716), (7389, 61014913947361165481425),
  (7397, 60760114146575044224524), (7414, 60221641922011255796296), (7430, 59718531114297150235107), (7447, 59187876951056254263375),
  (7450, 59094648104360909100393), (7460, 58784784430557745395110), (7465, 58630370574691784963342), (7473, 58384025331059949303621),
  (7478, 58230506977718430181473), (7496, 57680683490336524153662), (7502, 57498395395886955322644), (7508, 57316599303355941998589),
  (7517, 57044826099437054155584), (7526, 56774155870866461380131), (7537, 56444831057388640896313), (7539, 56385130109919706623879),
  (7540, 56355299954462371117172), (7550, 56057742620622622711751), (7551, 56028061237133510789292), (7558, 55820669510874513766378),
  (7560, 55761536120360587396745), (7589, 54910146064589723406997), (7590, 54880988960810874848439), (7594, 54764494294137689800109),
  (7600, 54590153183776925219027), (7610, 54300651983798552645706), (7615, 54156400842945441116803), (7619, 54041239304000650698428),
  (7626, 53840217945570206243319), (7630, 53725640436604251436971), (7635, 53582716637767974671320), (7640, 53440123674342512784513),
  (7645, 53297861147490610023628), (7650, 53155928658973115912062), (7655, 53014325811147877427065), (7660, 52873052206968633639263),
  (7670, 52591491144335931923578), (7675, 52451202894759498697931), (7680, 52311242306580915984101), (7691, 52004480439537162722409),
  (7700, 51754668695012328911442), (7701, 51726977015654611068931), (7711, 51450776066706150730046), (7721, 51175874466778478786369),
  (7725, 51066276946104279710259), (7726, 51038909948399361751129), (7731, 50902269099279951471017), (7732, 50874979735602218336186),
  (7736, 50765951531297172286756), (7742, 50602796635195829411361), (7750, 50385978900021814227530), (7751, 50358934641606326465076),
  (7761, 50089199364548178907643), (7762, 50062296499799881521123), (7775, 49713726171009053092788), (7781, 49553577315722383123236),
  (7791, 49287684412082730989911), (7801, 49023066182873889651805), (7822, 48471503439981538953755), (7824, 48419265107388308395743),
  (7831, 48236829154480371496233), (7843, 47925520547675255976909), (7844, 47899660066916632016585), (7851, 47718988954803307240993),
  (7855, 47616024825988863195437), (7861, 47461955178605188390012), (7865, 47359492832041765839450), (7871, 47206174962384561754478),
  (7875, 47104213204694912151826), (7888, 46774217082156146456239), (7891, 46698363295462707929288), (7906, 46320773034355658909927),
  (7911, 46195530212923857723095), (7914, 46120533192753502529847), (7926, 45821658394030207618790), (7931, 45697652113280500970142),
  (7934, 45623396313497479469017), (7947, 45302901449567874076544), (7949, 45253778939064336891066), (7967, 44813883285203232394749),
  (7969, 44765250780461931589706), (7972, 44692393653140772258881), (7974, 44643883287731390559626), (7977, 44571209261056827670698),
  (7982, 44450329748062735731373), (7992, 44209483918431747766532), (7995, 44137467263989510637924), (8008, 43826657011225082412348),
  (8010, 43779021798635150179066), (8012, 43731434987709540091343), (8024, 43446929278369640365957), (8029, 43328898086404247721831),
  (8032, 43258223949315919449756), (8040, 43070289037065047164863), (8051, 42813133812589852355257), (8059, 42627022827775076669007),
  (8070, 42372369897170687131445), (8072, 42326224570093893943269), (8086, 42004541609219272785275), (8092, 41867391070288368396326),
  (8111, 41435897028535790985935), (8131, 40986300681220689080588), (8132, 40963944535104397065069), (8152, 40519287122625172367631),
  (8172, 40079310909424405497739), (8173, 40057434587430905733557) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r64 : FourthWireRow := ⟨![14848, 14592, 13568, 13312], ![15104, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q64 : packedRowUnitsInt r64 = 3275681276199177 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r64) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r64) hidx]
  decide +kernel

private def r65 : FourthWireRow := ⟨![14848, 14592, 13824, 12800], ![15104, 14848, 14080, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q65 : packedRowUnitsInt r65 = 738740866582439 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r65) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r65) hidx]
  decide +kernel

private def r66 : FourthWireRow := ⟨![14848, 14592, 13824, 12928], ![15104, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q66 : packedRowUnitsInt r66 = 2682397556495941 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r66) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r66) hidx]
  decide +kernel

private def r67 : FourthWireRow := ⟨![14848, 14592, 13824, 13056], ![15104, 14848, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q67 : packedRowUnitsInt r67 = 2988564452097264 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r67) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r67) hidx]
  decide +kernel

private def r68 : FourthWireRow := ⟨![14848, 14592, 13824, 13312], ![15104, 14848, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q68 : packedRowUnitsInt r68 = 3249513807892767 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r68) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r68) hidx]
  decide +kernel

private def r69 : FourthWireRow := ⟨![14848, 14592, 13824, 13568], ![15104, 14848, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q69 : packedRowUnitsInt r69 = 3322679644293853 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r69) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r69) hidx]
  decide +kernel

private def r70 : FourthWireRow := ⟨![14848, 14592, 14080, 12800], ![15104, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q70 : packedRowUnitsInt r70 = 1347754410158114 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r70) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r70) hidx]
  decide +kernel

private def r71 : FourthWireRow := ⟨![14848, 14592, 14080, 13056], ![15104, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q71 : packedRowUnitsInt r71 = 2843430500703128 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r71) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r71) hidx]
  decide +kernel

private def r72 : FourthWireRow := ⟨![14848, 14592, 14080, 13312], ![15104, 14848, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q72 : packedRowUnitsInt r72 = 2968179901728962 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r72) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r72) hidx]
  decide +kernel

private def r73 : FourthWireRow := ⟨![14848, 14592, 14080, 13568], ![15104, 14848, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q73 : packedRowUnitsInt r73 = 2859281774989505 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r73) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r73) hidx]
  decide +kernel

private def r74 : FourthWireRow := ⟨![14848, 14592, 14080, 13824], ![15104, 14848, 14336, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q74 : packedRowUnitsInt r74 = 2433063686063112 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r74) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r74) hidx]
  decide +kernel

private def r75 : FourthWireRow := ⟨![14848, 14592, 14336, 12800], ![15360, 14848, 14592, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q75 : packedRowUnitsInt r75 = 2344240304555178 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r75) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r75) hidx]
  decide +kernel

private def r76 : FourthWireRow := ⟨![14848, 14592, 14336, 12928], ![15360, 14848, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q76 : packedRowUnitsInt r76 = 2441500697133064 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r76) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r76) hidx]
  decide +kernel

private def r77 : FourthWireRow := ⟨![14848, 14592, 14336, 13056], ![15360, 14848, 14592, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q77 : packedRowUnitsInt r77 = 4661563956847154 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r77) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r77) hidx]
  decide +kernel

private def r78 : FourthWireRow := ⟨![14848, 14592, 14336, 13312], ![15104, 14848, 14592, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q78 : packedRowUnitsInt r78 = 2417631144524864 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r78) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r78) hidx]
  decide +kernel

private def r79 : FourthWireRow := ⟨![14848, 14592, 14336, 13568], ![15104, 14848, 14592, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q79 : packedRowUnitsInt r79 = 2087639532311327 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r79) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r79) hidx]
  decide +kernel

private def r80 : FourthWireRow := ⟨![14976, 14336, 13312, 12800], ![15104, 14592, 13568, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q80 : packedRowUnitsInt r80 = 371078824308873 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r80) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r80) hidx]
  decide +kernel

private def r81 : FourthWireRow := ⟨![15104, 13568, 13312, 13056], ![15360, 13824, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q81 : packedRowUnitsInt r81 = 715444779553844 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r81) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r81) hidx]
  decide +kernel

private def r82 : FourthWireRow := ⟨![15104, 13824, 13312, 12928], ![15360, 14080, 13824, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q82 : packedRowUnitsInt r82 = 805017686174030 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r82) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r82) hidx]
  decide +kernel

private def r83 : FourthWireRow := ⟨![15104, 13824, 13312, 13056], ![15360, 14080, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q83 : packedRowUnitsInt r83 = 626262384315577 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r83) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r83) hidx]
  decide +kernel

private def r84 : FourthWireRow := ⟨![15104, 13824, 13312, 13184], ![15360, 14080, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q84 : packedRowUnitsInt r84 = 611885107415148 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r84) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r84) hidx]
  decide +kernel

private def r85 : FourthWireRow := ⟨![15104, 13824, 13568, 13056], ![15360, 14080, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q85 : packedRowUnitsInt r85 = 698747364001828 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r85) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r85) hidx]
  decide +kernel

private def r86 : FourthWireRow := ⟨![15104, 13824, 13568, 13184], ![15360, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q86 : packedRowUnitsInt r86 = 1542515425385440 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r86) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r86) hidx]
  decide +kernel

private def r87 : FourthWireRow := ⟨![15104, 14080, 13184, 13056], ![15360, 14336, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q87 : packedRowUnitsInt r87 = 417791655504725 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r87) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r87) hidx]
  decide +kernel

private def r88 : FourthWireRow := ⟨![15104, 14080, 13312, 13056], ![15360, 14336, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q88 : packedRowUnitsInt r88 = 874198496489672 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r88) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r88) hidx]
  decide +kernel

private def r89 : FourthWireRow := ⟨![15104, 14080, 13312, 13184], ![15360, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q89 : packedRowUnitsInt r89 = 3013651008697553 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r89) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r89) hidx]
  decide +kernel

private def r90 : FourthWireRow := ⟨![15104, 14080, 13568, 12800], ![15360, 14336, 13824, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q90 : packedRowUnitsInt r90 = 1099344962530956 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r90) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r90) hidx]
  decide +kernel

private def r91 : FourthWireRow := ⟨![15104, 14080, 13568, 13056], ![15360, 14336, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q91 : packedRowUnitsInt r91 = 965121289398177 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r91) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r91) hidx]
  decide +kernel

private def r92 : FourthWireRow := ⟨![15104, 14080, 13824, 12800], ![15360, 14336, 14080, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q92 : packedRowUnitsInt r92 = 810710865330028 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r92) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r92) hidx]
  decide +kernel

private def r93 : FourthWireRow := ⟨![15104, 14080, 13824, 12928], ![15360, 14336, 14080, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q93 : packedRowUnitsInt r93 = 1007593606539182 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r93) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r93) hidx]
  decide +kernel

private def r94 : FourthWireRow := ⟨![15104, 14080, 13824, 13056], ![15360, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q94 : packedRowUnitsInt r94 = 3314591822985685 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r94) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r94) hidx]
  decide +kernel

private def r95 : FourthWireRow := ⟨![15104, 14336, 13184, 12800], ![15360, 14592, 13312, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q95 : packedRowUnitsInt r95 = 237986000888243 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r95) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r95) hidx]
  decide +kernel

private def r96 : FourthWireRow := ⟨![15104, 14336, 13184, 13056], ![15360, 14592, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q96 : packedRowUnitsInt r96 = 551262186405887 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r96) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r96) hidx]
  decide +kernel

private def r97 : FourthWireRow := ⟨![15104, 14336, 13312, 12800], ![15360, 14592, 13568, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q97 : packedRowUnitsInt r97 = 426363227768095 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r97) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r97) hidx]
  decide +kernel

private def r98 : FourthWireRow := ⟨![15104, 14336, 13312, 12928], ![15360, 14592, 13568, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q98 : packedRowUnitsInt r98 = 379897524565080 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r98) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r98) hidx]
  decide +kernel

private def r99 : FourthWireRow := ⟨![15104, 14336, 13312, 13056], ![15360, 14592, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q99 : packedRowUnitsInt r99 = 1134744831028724 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r99) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r99) hidx]
  decide +kernel

private def r100 : FourthWireRow := ⟨![15104, 14336, 13312, 13184], ![15360, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q100 : packedRowUnitsInt r100 = 1702041678308373 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r100) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r100) hidx]
  decide +kernel

private def r101 : FourthWireRow := ⟨![15104, 14336, 13568, 12800], ![15360, 14592, 13824, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q101 : packedRowUnitsInt r101 = 604262358860973 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r101) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r101) hidx]
  decide +kernel

private def r102 : FourthWireRow := ⟨![15104, 14336, 13568, 12928], ![15360, 14592, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q102 : packedRowUnitsInt r102 = 1141249573923676 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r102) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r102) hidx]
  decide +kernel

private def r103 : FourthWireRow := ⟨![15104, 14336, 13568, 13056], ![15360, 14592, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q103 : packedRowUnitsInt r103 = 1692382290814776 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r103) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r103) hidx]
  decide +kernel

private def r104 : FourthWireRow := ⟨![15104, 14336, 13568, 13184], ![15360, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q104 : packedRowUnitsInt r104 = 1820746970635752 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r104) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r104) hidx]
  decide +kernel

private def r105 : FourthWireRow := ⟨![15104, 14336, 13824, 12800], ![15360, 14592, 14080, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q105 : packedRowUnitsInt r105 = 1085746836817994 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r105) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r105) hidx]
  decide +kernel

private def r106 : FourthWireRow := ⟨![15104, 14336, 13824, 12928], ![15360, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q106 : packedRowUnitsInt r106 = 2978514970608944 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r106) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r106) hidx]
  decide +kernel

private def r107 : FourthWireRow := ⟨![15104, 14336, 13824, 13056], ![15360, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q107 : packedRowUnitsInt r107 = 3340490609969339 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r107) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r107) hidx]
  decide +kernel

private def r108 : FourthWireRow := ⟨![15104, 14336, 13824, 13312], ![15360, 14848, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q108 : packedRowUnitsInt r108 = 3454750763866028 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r108) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r108) hidx]
  decide +kernel

private def r109 : FourthWireRow := ⟨![15104, 14336, 13824, 13440], ![15360, 14848, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q109 : packedRowUnitsInt r109 = 3566779845760001 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r109) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r109) hidx]
  decide +kernel

private def r110 : FourthWireRow := ⟨![15104, 14336, 13824, 13568], ![15360, 14592, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q110 : packedRowUnitsInt r110 = 3988320621510837 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r110) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r110) hidx]
  decide +kernel

private def r111 : FourthWireRow := ⟨![15104, 14336, 14080, 12800], ![15360, 14592, 14336, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q111 : packedRowUnitsInt r111 = 1013746511750944 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r111) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r111) hidx]
  decide +kernel

private def r112 : FourthWireRow := ⟨![15104, 14336, 14080, 13056], ![15360, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q112 : packedRowUnitsInt r112 = 3255383055203084 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r112) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r112) hidx]
  decide +kernel

private def r113 : FourthWireRow := ⟨![15104, 14336, 14080, 13312], ![15360, 14848, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q113 : packedRowUnitsInt r113 = 3226503339569282 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r113) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r113) hidx]
  decide +kernel

private def r114 : FourthWireRow := ⟨![15104, 14336, 14080, 13440], ![15360, 14848, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q114 : packedRowUnitsInt r114 = 3260982642873029 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r114) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r114) hidx]
  decide +kernel

private def r115 : FourthWireRow := ⟨![15104, 14336, 14080, 13568], ![15360, 14848, 14336, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q115 : packedRowUnitsInt r115 = 3233647269742009 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r115) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r115) hidx]
  decide +kernel

private def r116 : FourthWireRow := ⟨![15104, 14336, 14080, 13696], ![15360, 14848, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q116 : packedRowUnitsInt r116 = 3134471396730405 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r116) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r116) hidx]
  decide +kernel

private def r117 : FourthWireRow := ⟨![15104, 14336, 14080, 13824], ![15360, 14592, 14336, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q117 : packedRowUnitsInt r117 = 3429140859260647 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r117) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r117) hidx]
  decide +kernel

private def r118 : FourthWireRow := ⟨![15104, 14592, 13184, 13056], ![15360, 14848, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q118 : packedRowUnitsInt r118 = 829477211043146 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r118) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r118) hidx]
  decide +kernel

private def r119 : FourthWireRow := ⟨![15104, 14592, 13312, 12800], ![15360, 14848, 13568, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q119 : packedRowUnitsInt r119 = 376534985485918 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r119) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r119) hidx]
  decide +kernel

private def r120 : FourthWireRow := ⟨![15104, 14592, 13312, 12928], ![15360, 14848, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q120 : packedRowUnitsInt r120 = 1262608963216082 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r120) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r120) hidx]
  decide +kernel

private def r121 : FourthWireRow := ⟨![15104, 14592, 13312, 13056], ![15360, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q121 : packedRowUnitsInt r121 = 3178983929121714 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r121) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r121) hidx]
  decide +kernel

private def r122 : FourthWireRow := ⟨![15104, 14592, 13568, 12800], ![15360, 14848, 13824, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q122 : packedRowUnitsInt r122 = 470487539542876 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r122) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r122) hidx]
  decide +kernel

private def r123 : FourthWireRow := ⟨![15104, 14592, 13568, 12928], ![15360, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q123 : packedRowUnitsInt r123 = 1561152674250204 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r123) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r123) hidx]
  decide +kernel

private def r124 : FourthWireRow := ⟨![15104, 14592, 13568, 13056], ![15360, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q124 : packedRowUnitsInt r124 = 3205194265125651 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r124) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r124) hidx]
  decide +kernel

private def r125 : FourthWireRow := ⟨![15104, 14592, 13568, 13312], ![15360, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q125 : packedRowUnitsInt r125 = 3562988354767491 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r125) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r125) hidx]
  decide +kernel

private def r126 : FourthWireRow := ⟨![15104, 14592, 13824, 12800], ![15360, 14848, 14336, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q126 : packedRowUnitsInt r126 = 1956077509174644 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r126) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r126) hidx]
  decide +kernel

private def r127 : FourthWireRow := ⟨![15104, 14592, 13824, 12928], ![15360, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q127 : packedRowUnitsInt r127 = 2745356632107612 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r127) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r127) hidx]
  decide +kernel

private def archivedRows : List FourthWireRow := [r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111, r112, r113, r114, r115, r116, r117, r118, r119, r120, r121, r122, r123, r124, r125, r126, r127]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 64 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 64).take 64 := by
  have h := decode_archiveBlock 64 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_64_128 :
    (((originalFourthWireRows.drop 64).take 64).map packedRowUnitsInt).sum = 127344096221904027 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q64, q65, q66, q67, q68, q69, q70, q71, q72, q73, q74, q75, q76, q77, q78, q79, q80, q81, q82, q83, q84, q85, q86, q87, q88, q89, q90, q91, q92, q93, q94, q95, q96, q97, q98, q99, q100, q101, q102, q103, q104, q105, q106, q107, q108, q109, q110, q111, q112, q113, q114, q115, q116, q117, q118, q119, q120, q121, q122, q123, q124, q125, q126, q127]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
