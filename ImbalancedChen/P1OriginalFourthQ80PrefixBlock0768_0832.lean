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
  (5537, 148439371019090976721071), (5676, 139597610448613267109316), (5681, 139287541989237173732012), (5758, 134581065973805156965459),
  (5797, 132245863749341362901740), (5814, 131238058343434856513567), (5913, 125489251692169240901861), (5953, 123223872172120073192708),
  (5984, 121490568565185048136935), (6013, 119886614143538947499241), (6029, 119008875558441631451749), (6056, 117539230114082418575063),
  (6067, 116944619936531709700910), (6091, 115655550965636289637483), (6135, 113321481626287650523738), (6154, 112325189567075707399056),
  (6164, 111803617917146474507933), (6169, 111543552143995093036397), (6174, 111283965557112362048342), (6213, 109275564877647925372544),
  (6222, 108816190866737590649029), (6243, 107750265527256847727636), (6272, 106291890906468364112823), (6282, 105792646483653687459439),
  (6291, 105344917265363355795341), (6322, 103814223780915683873068), (6325, 103667033330841880669324), (6335, 103177593426436160884815),
  (6381, 100949726246781821532324), (6400, 100040740134308953635778), (6408, 99659959036689539509788), (6420, 99090946604319302845871),
  (6430, 98618743703295508878037), (6448, 97773285344604995574557), (6478, 96377000244319786389094), (6491, 95776890762102311972238),
  (6496, 95546872658723848940340), (6526, 94175980162614881268149), (6538, 93632028993026903675543), (6578, 91836913162146162138099),
  (6587, 91436820003737553097244), (6588, 91392451184638328376680), (6597, 90993904337396394667801), (6606, 90596745768322688912388),
  (6636, 89282869140317850809646), (6647, 88804946941084135623777), (6652, 88588386737911160444001), (6656, 88415442776377413124320),
  (6667, 87941238754600732722786), (6671, 87769306242596092140555), (6687, 87084264076153423577550), (6691, 86913674129415379200082),
  (6717, 85811352173798663643696), (6755, 84220455288903951874578), (6767, 83723015538423389242540), (6775, 83392702210841345781235),
  (6787, 82899196636651239278252), (6807, 82081908059597462399260), (6811, 81919231065680200094977), (6826, 81311502464486740995857),
  (6827, 81271116696410006290857), (6849, 80386711218754789913560), (6855, 80146861505056967451972), (6865, 79748395266857056640059),
  (6877, 79272348205308730758991), (6882, 79074673852755800623320), (6886, 78916821265136710427025), (6897, 78484039368820650427759),
  (6907, 78092268502805719963493), (6912, 77896977204504847539986), (6928, 77274699844176007658381), (6930, 77197199066983151561244),
  (6948, 76502522429388514772429), (6961, 76003971190469449993845), (6963, 75927505560309478040333), (6968, 75736614680239428563226),
  (6972, 75584182718193103029485), (6988, 74976945135326342134263), (7015, 73961231253854694394077), (7028, 73476195799677258128703),
  (7034, 73253209454982180245883), (7043, 72919765088693404343612), (7046, 72808892592592377333325), (7047, 72771965685813353270376),
  (7058, 72366777983276573451729), (7059, 72330034299428980119013), (7068, 72000026658123434320287), (7072, 71853752208190129204084),
  (7093, 71089794229842816827649), (7097, 70945035241063802651190), (7123, 70009980017125863757228), (7128, 69831326419333451992682),
  (7133, 69653047414618225058079), (7138, 69475142537271139221492), (7148, 69120453305466132958851), (7153, 68943668023206861935192),
  (7158, 68767255012710251542013), (7168, 68415543959319955961856), (7179, 68030375160528878501715), (7184, 67855890530303888325343),
  (7189, 67681775318352966933298), (7209, 66988999510434095158999), (7245, 65756786562068478664784), (7258, 65316465450554296787663),
  (7259, 65282696256808111772034), (7271, 64878596304917513978535), (7291, 64209721252434710094962), (7294, 64109887180785090071838),
  (7309, 63612656272225719710375), (7312, 63513597312593430665641), (7322, 63184330843147664169017), (7331, 62889212206716409112701),
  (7349, 62302435170361781174039), (7353, 62172665229921171982929), (7363, 61849232027582840826139), (7377, 61398800060005325908306),
  (7379, 61334678300314758834750), (7394, 60855558817346974350113), (7402, 60601320076464482053764), (7407, 60442876111395121960993),
  (7409, 60379596458888708607433), (7414, 60221641922011255796296), (7417, 60127036785099266693097), (7432, 59655892905064274108570),
  (7435, 59562039846786747151147), (7440, 59405895871652457633926), (7442, 59343535428533818856021), (7452, 59032564750159819530194),
  (7455, 58939543466738065480215), (7460, 58784784430557745395110), (7465, 58630370574691784963342), (7470, 58476301478651702474758),
  (7473, 58384025331059949303621), (7480, 58169195887286452745098), (7492, 57802482575844611235433), (7496, 57680683490336524153662),
  (7503, 57468061899719340970369), (7511, 57225885533605260531008), (7523, 56864256876399508051369), (7524, 56834209615152667265091),
  (7527, 56744149381225611869234), (7537, 56444831057388640896313), (7550, 56057742620622622711751), (7555, 55909470720960179881387),
  (7566, 55584459259195459811365), (7578, 55231758085931294989111), (7581, 55143884894350186039503), (7586, 54997697676781078864992),
  (7589, 54910146064589723406997), (7599, 54619176652265464988488), (7613, 54214061384385352998340), (7618, 54070009753772799239058),
  (7619, 54041239304000650698428), (7630, 53725640436604251436971), (7645, 53297861147490610023628), (7650, 53155928658973115912062),
  (7670, 52591491144335931923578), (7675, 52451202894759498697931), (7691, 52004480439537162722409), (7701, 51726977015654611068931),
  (7712, 51423227487504155493032), (7716, 51313163043119767486765), (7721, 51175874466778478786369), (7733, 50847703300065893202379),
  (7741, 50629956856906271433289), (7742, 50602796635195829411361), (7751, 50358934641606326465076), (7754, 50277879070274735391099),
  (7761, 50089199364548178907643), (7762, 50062296499799881521123), (7764, 50008529273740986936835), (7785, 49447066998191251182373),
  (7786, 49420471339042963555025), (7816, 48628522198995526782640), (7826, 48367077361402680546316), (7828, 48314940177887255885889),
  (7838, 48055011853554448060840), (7848, 47796343978575675301348), (7851, 47718988954803307240993), (7854, 47641747020434584945203),
  (7858, 47538933551810014977503), (7865, 47359492832041765839450), (7869, 47257230864035714321893), (7875, 47104213204694912151826),
  (7879, 47002451349198054706025), (7885, 46850182966667439633563), (7889, 46748920035226947945335), (7931, 45697652113280500970142),
  (7942, 45425922713422705253308), (7947, 45302901449567874076544), (7949, 45253778939064336891066), (7952, 45180187238098190003202),
  (7957, 45057779715467342358798), (8025, 43423298930362304030105), (8051, 42813133812589852355257), (8052, 42789828025227217614103),
  (8112, 41413305142961038358063), (8130, 41008668588056709476997), (8132, 40963944535104397065069), (8151, 40541408632440187575255),
  (8152, 40519287122625172367631), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r768 : FourthWireRow := ⟨![17152, 14848, 14080, 12544], ![17408, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q768 : packedRowUnitsInt r768 = 1184462072197585 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r768) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r768) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r768)]
  decide +kernel

private def r769 : FourthWireRow := ⟨![17152, 15104, 13312, 12800], ![17408, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q769 : packedRowUnitsInt r769 = 2776794045293734 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r769) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r769) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r769)]
  decide +kernel

private def r770 : FourthWireRow := ⟨![17152, 15104, 13312, 13056], ![17408, 15360, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q770 : packedRowUnitsInt r770 = 1542307236015548 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r770) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r770) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r770)]
  decide +kernel

private def r771 : FourthWireRow := ⟨![17152, 15104, 13440, 12544], ![17408, 15360, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q771 : packedRowUnitsInt r771 = 786809673599049 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r771) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r771) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r771)]
  decide +kernel

private def r772 : FourthWireRow := ⟨![17152, 15104, 13568, 12544], ![17408, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q772 : packedRowUnitsInt r772 = 1336476577344139 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r772) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r772) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r772)]
  decide +kernel

private def r773 : FourthWireRow := ⟨![17152, 15360, 13056, 12800], ![17408, 15616, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q773 : packedRowUnitsInt r773 = 1480939635590390 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r773) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r773) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r773)]
  decide +kernel

private def r774 : FourthWireRow := ⟨![17152, 15360, 13184, 12544], ![17408, 15616, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q774 : packedRowUnitsInt r774 = 718628426781262 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r774) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r774) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r774)]
  decide +kernel

private def r775 : FourthWireRow := ⟨![17152, 15360, 13312, 12544], ![17408, 15616, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q775 : packedRowUnitsInt r775 = 1198149910684038 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r775) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r775) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r775)]
  decide +kernel

private def r776 : FourthWireRow := ⟨![17152, 15360, 13312, 12800], ![17408, 15616, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q776 : packedRowUnitsInt r776 = 1093410197302375 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r776) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r776) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r776)]
  decide +kernel

private def r777 : FourthWireRow := ⟨![17152, 15360, 13568, 12544], ![17408, 15616, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q777 : packedRowUnitsInt r777 = 888516349560979 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r777) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r777) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r777)]
  decide +kernel

private def r778 : FourthWireRow := ⟨![17152, 15616, 13056, 12544], ![17408, 15872, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q778 : packedRowUnitsInt r778 = 1063081389755118 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r778) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r778) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r778)]
  decide +kernel

private def r779 : FourthWireRow := ⟨![17152, 15872, 12800, 12544], ![17408, 16128, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q779 : packedRowUnitsInt r779 = 930669031170585 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r779) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r779) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r779)]
  decide +kernel

private def r780 : FourthWireRow := ⟨![17408, 13312, 13184, 13056], ![17664, 13568, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q780 : packedRowUnitsInt r780 = 1264684614673090 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r780) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r780) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r780)]
  decide +kernel

private def r781 : FourthWireRow := ⟨![17408, 13568, 13184, 13056], ![17664, 13824, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q781 : packedRowUnitsInt r781 = 1217354273984190 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r781) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r781) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r781)]
  decide +kernel

private def r782 : FourthWireRow := ⟨![17408, 13568, 13312, 13056], ![17664, 13824, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q782 : packedRowUnitsInt r782 = 2303746509256608 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r782) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r782) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r782)]
  decide +kernel

private def r783 : FourthWireRow := ⟨![17408, 13568, 13312, 13184], ![17664, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q783 : packedRowUnitsInt r783 = 2487422942672878 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r783) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r783) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r783)]
  decide +kernel

private def r784 : FourthWireRow := ⟨![17408, 13824, 13184, 13056], ![17664, 14080, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q784 : packedRowUnitsInt r784 = 1115047166473433 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r784) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r784) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r784)]
  decide +kernel

private def r785 : FourthWireRow := ⟨![17408, 13824, 13312, 13056], ![17664, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q785 : packedRowUnitsInt r785 = 4075005041213439 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r785) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r785) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r785)]
  decide +kernel

private def r786 : FourthWireRow := ⟨![17408, 13824, 13440, 12928], ![17664, 14080, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q786 : packedRowUnitsInt r786 = 990640227348596 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r786) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r786) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r786)]
  decide +kernel

private def r787 : FourthWireRow := ⟨![17408, 13824, 13568, 12928], ![17664, 14080, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q787 : packedRowUnitsInt r787 = 1873604631710481 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r787) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r787) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r787)]
  decide +kernel

private def r788 : FourthWireRow := ⟨![17408, 13824, 13568, 13056], ![17664, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q788 : packedRowUnitsInt r788 = 3885651142496646 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r788) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r788) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r788)]
  decide +kernel

private def r789 : FourthWireRow := ⟨![17408, 13824, 13568, 13312], ![17920, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q789 : packedRowUnitsInt r789 = 4423253276088026 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r789) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r789) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r789)]
  decide +kernel

private def r790 : FourthWireRow := ⟨![17408, 13824, 13568, 13440], ![17920, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q790 : packedRowUnitsInt r790 = 4631531619178675 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r790) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r790) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r790)]
  decide +kernel

private def r791 : FourthWireRow := ⟨![17408, 14080, 13184, 12928], ![17664, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q791 : packedRowUnitsInt r791 = 945341339940433 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r791) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r791) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r791)]
  decide +kernel

private def r792 : FourthWireRow := ⟨![17408, 14080, 13184, 13056], ![17664, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q792 : packedRowUnitsInt r792 = 1025514575368760 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r792) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r792) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r792)]
  decide +kernel

private def r793 : FourthWireRow := ⟨![17408, 14080, 13312, 12928], ![17664, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q793 : packedRowUnitsInt r793 = 1781718731930095 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r793) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r793) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r793)]
  decide +kernel

private def r794 : FourthWireRow := ⟨![17408, 14080, 13312, 13056], ![17664, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q794 : packedRowUnitsInt r794 = 3681379870985513 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r794) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r794) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r794)]
  decide +kernel

private def r795 : FourthWireRow := ⟨![17408, 14080, 13568, 12800], ![17664, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q795 : packedRowUnitsInt r795 = 5493367914420482 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r795) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r795) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r795)]
  decide +kernel

private def r796 : FourthWireRow := ⟨![17408, 14080, 13568, 13312], ![17920, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q796 : packedRowUnitsInt r796 = 3784063076308491 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r796) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r796) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r796)]
  decide +kernel

private def r797 : FourthWireRow := ⟨![17408, 14080, 13568, 13440], ![17920, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q797 : packedRowUnitsInt r797 = 3882600201153989 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r797) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r797) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r797)]
  decide +kernel

private def r798 : FourthWireRow := ⟨![17408, 14080, 13824, 12800], ![17920, 14336, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q798 : packedRowUnitsInt r798 = 2829648317666635 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r798) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r798) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r798)]
  decide +kernel

private def r799 : FourthWireRow := ⟨![17408, 14080, 13824, 12928], ![17920, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q799 : packedRowUnitsInt r799 = 3005513452249671 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r799) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r799) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r799)]
  decide +kernel

private def r800 : FourthWireRow := ⟨![17408, 14080, 13824, 13056], ![17920, 14336, 14080, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q800 : packedRowUnitsInt r800 = 3152464348674525 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r800) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r800) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r800)]
  decide +kernel

private def r801 : FourthWireRow := ⟨![17408, 14080, 13824, 13184], ![17920, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q801 : packedRowUnitsInt r801 = 3261595864923855 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r801) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r801) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r801)]
  decide +kernel

private def r802 : FourthWireRow := ⟨![17408, 14080, 13824, 13312], ![17920, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q802 : packedRowUnitsInt r802 = 3324592416095018 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r802) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r802) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r802)]
  decide +kernel

private def r803 : FourthWireRow := ⟨![17408, 14080, 13824, 13440], ![17920, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q803 : packedRowUnitsInt r803 = 3330712378556578 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r803) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r803) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r803)]
  decide +kernel

private def r804 : FourthWireRow := ⟨![17408, 14080, 13824, 13568], ![17920, 14336, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q804 : packedRowUnitsInt r804 = 3271494029079769 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r804) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r804) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r804)]
  decide +kernel

private def r805 : FourthWireRow := ⟨![17408, 14080, 13824, 13696], ![17920, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q805 : packedRowUnitsInt r805 = 3136407860590066 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r805) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r805) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r805)]
  decide +kernel

private def r806 : FourthWireRow := ⟨![17408, 14336, 13056, 12928], ![17664, 14592, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q806 : packedRowUnitsInt r806 = 881212176629857 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r806) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r806) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r806)]
  decide +kernel

private def r807 : FourthWireRow := ⟨![17408, 14336, 13184, 12928], ![17664, 14592, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q807 : packedRowUnitsInt r807 = 858635837806564 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r807) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r807) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r807)]
  decide +kernel

private def r808 : FourthWireRow := ⟨![17408, 14336, 13184, 13056], ![17664, 14592, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q808 : packedRowUnitsInt r808 = 920735848687623 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r808) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r808) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r808)]
  decide +kernel

private def r809 : FourthWireRow := ⟨![17408, 14336, 13312, 12800], ![17664, 14848, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q809 : packedRowUnitsInt r809 = 2651747389677858 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r809) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r809) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r809)]
  decide +kernel

private def r810 : FourthWireRow := ⟨![17408, 14336, 13312, 12928], ![17664, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q810 : packedRowUnitsInt r810 = 2828516431209967 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r810) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r810) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r810)]
  decide +kernel

private def r811 : FourthWireRow := ⟨![17408, 14336, 13312, 13056], ![17664, 14848, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q811 : packedRowUnitsInt r811 = 2981647543961562 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r811) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r811) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r811)]
  decide +kernel

private def r812 : FourthWireRow := ⟨![17408, 14336, 13312, 13184], ![17664, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q812 : packedRowUnitsInt r812 = 3101822743050895 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r812) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r812) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r812)]
  decide +kernel

private def r813 : FourthWireRow := ⟨![17408, 14336, 13568, 12800], ![17664, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q813 : packedRowUnitsInt r813 = 2438352080615334 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r813) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r813) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r813)]
  decide +kernel

private def r814 : FourthWireRow := ⟨![17408, 14336, 13568, 12928], ![17664, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q814 : packedRowUnitsInt r814 = 2559050932621963 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r814) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r814) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r814)]
  decide +kernel

private def r815 : FourthWireRow := ⟨![17408, 14336, 13568, 13056], ![17664, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q815 : packedRowUnitsInt r815 = 2647207554196697 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r815) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r815) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r815)]
  decide +kernel

private def r816 : FourthWireRow := ⟨![17408, 14336, 13568, 13184], ![17664, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q816 : packedRowUnitsInt r816 = 2693047137764339 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r816) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r816) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r816)]
  decide +kernel

private def r817 : FourthWireRow := ⟨![17408, 14336, 13568, 13312], ![17920, 14848, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q817 : packedRowUnitsInt r817 = 5061837020566873 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r817) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r817) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r817)]
  decide +kernel

private def r818 : FourthWireRow := ⟨![17408, 14336, 13568, 13440], ![17920, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q818 : packedRowUnitsInt r818 = 4899178537266212 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r818) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r818) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r818)]
  decide +kernel

private def r819 : FourthWireRow := ⟨![17408, 14336, 13824, 12800], ![17664, 14592, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q819 : packedRowUnitsInt r819 = 2248822183951313 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r819) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r819) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r819)]
  decide +kernel

private def r820 : FourthWireRow := ⟨![17408, 14336, 13824, 12928], ![17664, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q820 : packedRowUnitsInt r820 = 2317511483471884 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r820) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r820) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r820)]
  decide +kernel

private def r821 : FourthWireRow := ⟨![17408, 14336, 13824, 13056], ![17664, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q821 : packedRowUnitsInt r821 = 4347401323502150 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r821) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r821) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r821)]
  decide +kernel

private def r822 : FourthWireRow := ⟨![17408, 14336, 13824, 13312], ![17664, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q822 : packedRowUnitsInt r822 = 4046973499465558 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r822) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r822) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r822)]
  decide +kernel

private def r823 : FourthWireRow := ⟨![17408, 14336, 13824, 13568], ![17664, 14592, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q823 : packedRowUnitsInt r823 = 2099778268426680 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r823) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r823) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r823)]
  decide +kernel

private def r824 : FourthWireRow := ⟨![17408, 14336, 14080, 12544], ![17664, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q824 : packedRowUnitsInt r824 = 1929675312895785 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r824) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r824) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r824)]
  decide +kernel

private def r825 : FourthWireRow := ⟨![17408, 14592, 13056, 12800], ![17664, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q825 : packedRowUnitsInt r825 = 2678303733534481 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r825) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r825) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r825)]
  decide +kernel

private def r826 : FourthWireRow := ⟨![17408, 14592, 13824, 12544], ![17664, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q826 : packedRowUnitsInt r826 = 3143855115188808 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r826) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r826) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r826)]
  decide +kernel

private def r827 : FourthWireRow := ⟨![17408, 14592, 13824, 12800], ![17664, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q827 : packedRowUnitsInt r827 = 3226205405029168 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r827) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r827) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r827)]
  decide +kernel

private def r828 : FourthWireRow := ⟨![17408, 14592, 13824, 13056], ![17664, 14848, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q828 : packedRowUnitsInt r828 = 1819859697781974 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r828) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r828) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r828)]
  decide +kernel

private def r829 : FourthWireRow := ⟨![17408, 14592, 13824, 13312], ![17664, 14848, 13952, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q829 : packedRowUnitsInt r829 = 861097251048440 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r829) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r829) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r829)]
  decide +kernel

private def r830 : FourthWireRow := ⟨![17408, 14592, 14336, 12544], ![17664, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q830 : packedRowUnitsInt r830 = 1229613712354211 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r830) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r830) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r830)]
  decide +kernel

private def r831 : FourthWireRow := ⟨![17408, 14848, 13056, 12800], ![17920, 15360, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q831 : packedRowUnitsInt r831 = 4033852781298805 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r831) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r831) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r831)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r768, r769, r770, r771, r772, r773, r774, r775, r776, r777, r778, r779, r780, r781, r782, r783, r784, r785, r786, r787, r788, r789, r790, r791, r792, r793, r794, r795, r796, r797, r798, r799, r800, r801, r802, r803, r804, r805, r806, r807, r808, r809, r810, r811, r812, r813, r814, r815, r816, r817, r818, r819, r820, r821, r822, r823, r824, r825, r826, r827, r828, r829, r830, r831]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 768 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 768).take 64 := by
  have h := decode_archiveBlock 768 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_768_832 :
    (((originalFourthWireRows.drop 768).take 64).map packedRowUnitsInt).sum = 157680541370339745 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q768, q769, q770, q771, q772, q773, q774, q775, q776, q777, q778, q779, q780, q781, q782, q783, q784, q785, q786, q787, q788, q789, q790, q791, q792, q793, q794, q795, q796, q797, q798, q799, q800, q801, q802, q803, q804, q805, q806, q807, q808, q809, q810, q811, q812, q813, q814, q815, q816, q817, q818, q819, q820, q821, q822, q823, q824, q825, q826, q827, q828, q829, q830, q831]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
