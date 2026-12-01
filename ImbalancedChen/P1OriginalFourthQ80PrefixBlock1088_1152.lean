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
  (5517, 149747350672652123769763), (5623, 142918138785888908062634), (5729, 136338589032804655188086), (5835, 130001532148545448725564),
  (5967, 122438683163965930861679), (5997, 120769468039588595575969), (6105, 114908804113206513271110), (6125, 113848648120844194392357),
  (6243, 107750265527256847727636), (6253, 107245598223744308046052), (6338, 103031119432835251862084), (6381, 100949726246781821532324),
  (6388, 100614077012476744816718), (6448, 97773285344604995574557), (6497, 95500921833618777873037), (6512, 94813767451935139459302),
  (6527, 94130554996596418426673), (6576, 91926012095864959882814), (6612, 90332743067490305171667), (6626, 89719125373059657951214),
  (6686, 87126953421368369110732), (6687, 87084264076153423577550), (6691, 86913674129415379200082), (6728, 85348371632705158137823),
  (6737, 84971061202812218125019), (6751, 84386794879625933319880), (6757, 84137384266227274725643), (6759, 84054379047269381572482),
  (6767, 83723015538423389242540), (6807, 82081908059597462399260), (6811, 81919231065680200094977), (6819, 81594655686333751756852),
  (6835, 80948611994329652796952), (6841, 80707410957952862025976), (6842, 80667267171209939217697), (6860, 79947428058823439431384),
  (6861, 79907589464313875782599), (6867, 79668894219743825096578), (6869, 79589457163845936233548), (6882, 79074673852755800623320),
  (6902, 78287955724255831201440), (6930, 77197199066983151561244), (6935, 77003722597988035814687), (6948, 76502522429388514772429),
  (6958, 76118786817599062660926), (6979, 75318026456248984930498), (6981, 75242121840405647223222), (6994, 74750256042612051530630),
  (7004, 74373679990649104295280), (7005, 74336107452711244722494), (7008, 74223482530969929172749), (7011, 74110996566015768574956),
  (7027, 73513413936641152041264), (7046, 72808892592592377333325), (7048, 72735054068619437289210), (7059, 72330034299428980119013),
  (7062, 72219894695340663996802), (7066, 72073255125151473409554), (7092, 71126021754955209441547), (7094, 71053581819665799929628),
  (7103, 70728349678682776329253), (7108, 70548193036952954270898), (7117, 70224859454130169671853), (7128, 69831326419333451992682),
  (7138, 69475142537271139221492), (7143, 69297611322307613053266), (7148, 69120453305466132958851), (7168, 68415543959319955961856),
  (7178, 68065316457092086561562), (7179, 68030375160528878501715), (7189, 67681775318352966933298), (7207, 67058012271945978860484),
  (7209, 66988999510434095158999), (7220, 66610478554492326746658), (7234, 66131286950244490915262), (7240, 65926795393673010955170),
  (7258, 65316465450554296787663), (7259, 65282696256808111772034), (7261, 65215201380968929617558), (7263, 65147764496808540681067),
  (7270, 64912191673746354982730), (7279, 64610353693851979599800), (7290, 64243028053741125373815), (7291, 64209721252434710094962),
  (7294, 64109887180785090071838), (7296, 64043403041145073911176), (7322, 63184330843147664169017), (7332, 62856492544535517132589),
  (7339, 62627853619223106889740), (7346, 62399911579976517695454), (7349, 62302435170361781174039), (7351, 62237521839502457826356),
  (7357, 62043122063272738624972), (7371, 61591503614169778410082), (7377, 61398800060005325908306), (7386, 61110695583855648591575),
  (7392, 60919258750363951303281), (7394, 60855558817346974350113), (7402, 60601320076464482053764), (7409, 60379596458888708607433),
  (7419, 60064036464111070798476), (7430, 59718531114297150235107), (7432, 59655892905064274108570), (7435, 59562039846786747151147),
  (7440, 59405895871652457633926), (7442, 59343535428533818856021), (7455, 58939543466738065480215), (7461, 58753874058424239757673),
  (7470, 58476301478651702474758), (7472, 58414770278919089629891), (7475, 58322576722587497506589), (7482, 58107939757197209373911),
  (7484, 58046738560690255065195), (7488, 57924500861462626957542), (7490, 57863464305302219945652), (7492, 57802482575844611235433),
  (7496, 57680683490336524153662), (7517, 57044826099437054155584), (7522, 56894317734784828793446), (7524, 56834209615152667265091),
  (7539, 56385130109919706623879), (7545, 56206352228524875193271), (7550, 56057742620622622711751), (7552, 55998393358696619559217),
  (7555, 55909470720960179881387), (7558, 55820669510874513766378), (7559, 55791096076175220632647), (7569, 55496102529190731678100),
  (7576, 55290407293187251428526), (7578, 55231758085931294989111), (7586, 54997697676781078864992), (7588, 54939316549685503288279),
  (7599, 54619176652265464988488), (7607, 54387362405098883155438), (7628, 53782902679507400832570), (7630, 53725640436604251436971),
  (7640, 53440123674342512784513), (7645, 53297861147490610023628), (7650, 53155928658973115912062), (7670, 52591491144335931923578),
  (7675, 52451202894759498697931), (7680, 52311242306580915984101), (7691, 52004480439537162722409), (7696, 51865565722494475380514),
  (7702, 51699298361038515353938), (7711, 51450776066706150730046), (7712, 51423227487504155493032), (7721, 51175874466778478786369),
  (7731, 50902269099279951471017), (7733, 50847703300065893202379), (7734, 50820439789569694434298), (7742, 50602796635195829411361),
  (7743, 50575649310655546769157), (7754, 50277879070274735391099), (7762, 50062296499799881521123), (7764, 50008529273740986936835),
  (7767, 49927974647155259340438), (7771, 49820747946085204961061), (7783, 49500296614660561959590), (7785, 49447066998191251182373),
  (7793, 49234658889800339204289), (7808, 48838590223695935717594), (7814, 48680963119679483009693), (7816, 48628522198995526782640),
  (7819, 48549955841596415293708), (7848, 47796343978575675301348), (7851, 47718988954803307240993), (7855, 47616024825988863195437),
  (7858, 47538933551810014977503), (7860, 47487602096766479653990), (7865, 47359492832041765839450), (7871, 47206174962384561754478),
  (7872, 47180665771724175339836), (7875, 47104213204694912151826), (7880, 46977042097753057663628), (7910, 46220553990583053960174),
  (7921, 45945973259906796498740), (7929, 45747217618788244158408), (7931, 45697652113280500970142), (7936, 45573954051860253193747),
  (7942, 45425922713422705253308), (7947, 45302901449567874076544), (7952, 45180187238098190003202), (7969, 44765250780461931589706),
  (7990, 44257555776518084463055), (8000, 44017682335721967021381), (8010, 43779021798635150179066), (8011, 43755222344392823424845),
  (8025, 43423298930362304030105), (8029, 43328898086404247721831), (8040, 43070289037065047164863), (8045, 42953220298946461234222),
  (8070, 42372369897170687131445), (8111, 41435897028535790985935), (8130, 41008668588056709476997), (8150, 40563541847968928410550),
  (8151, 40541408632440187575255), (8152, 40519287122625172367631), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r1088 : FourthWireRow := ⟨![18432, 15104, 12928, 12544], ![18688, 15360, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1088 : packedRowUnitsInt r1088 = 830895049285636 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1088) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1088) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1088)]
  decide +kernel

private def r1089 : FourthWireRow := ⟨![18432, 15104, 13056, 12544], ![18688, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1089 : packedRowUnitsInt r1089 = 1432186599500505 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1089) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1089) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1089)]
  decide +kernel

private def r1090 : FourthWireRow := ⟨![18432, 15360, 12800, 12544], ![18688, 15872, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1090 : packedRowUnitsInt r1090 = 2065333414139545 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1090) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1090) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1090)]
  decide +kernel

private def r1091 : FourthWireRow := ⟨![18432, 15360, 13056, 12544], ![18688, 15616, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1091 : packedRowUnitsInt r1091 = 1002790112757413 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1091) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1091) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1091)]
  decide +kernel

private def r1092 : FourthWireRow := ⟨![18688, 13312, 13056, 12928], ![18944, 13568, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1092 : packedRowUnitsInt r1092 = 1054769019470129 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1092) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1092) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1092)]
  decide +kernel

private def r1093 : FourthWireRow := ⟨![18688, 13312, 13184, 12928], ![18944, 13568, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1093 : packedRowUnitsInt r1093 = 1082503191282305 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1093) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1093) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1093)]
  decide +kernel

private def r1094 : FourthWireRow := ⟨![18688, 13312, 13184, 13056], ![18944, 13568, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1094 : packedRowUnitsInt r1094 = 1223399994888195 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1094) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1094) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1094)]
  decide +kernel

private def r1095 : FourthWireRow := ⟨![18688, 13568, 13056, 12928], ![18944, 13824, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1095 : packedRowUnitsInt r1095 = 1057198289357986 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1095) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1095) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1095)]
  decide +kernel

private def r1096 : FourthWireRow := ⟨![18688, 13568, 13184, 12800], ![18944, 13824, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1096 : packedRowUnitsInt r1096 = 1878323498925578 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1096) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1096) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1096)]
  decide +kernel

private def r1097 : FourthWireRow := ⟨![18688, 13568, 13184, 13056], ![18944, 13824, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1097 : packedRowUnitsInt r1097 = 1168161553995228 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1097) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1097) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1097)]
  decide +kernel

private def r1098 : FourthWireRow := ⟨![18688, 13568, 13312, 12800], ![18944, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1098 : packedRowUnitsInt r1098 = 3654579141833582 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1098) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1098) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1098)]
  decide +kernel

private def r1099 : FourthWireRow := ⟨![18688, 13568, 13312, 13056], ![18944, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1099 : packedRowUnitsInt r1099 = 4208285220922888 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1099) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1099) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1099)]
  decide +kernel

private def r1100 : FourthWireRow := ⟨![18688, 13824, 13056, 12800], ![18944, 14336, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1100 : packedRowUnitsInt r1100 = 3276538076980575 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1100) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1100) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1100)]
  decide +kernel

private def r1101 : FourthWireRow := ⟨![18688, 13824, 13056, 12928], ![18944, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1101 : packedRowUnitsInt r1101 = 3540303382270723 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1101) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1101) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1101)]
  decide +kernel

private def r1102 : FourthWireRow := ⟨![18688, 13824, 13312, 12800], ![18944, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1102 : packedRowUnitsInt r1102 = 3071250186882122 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1102) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1102) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1102)]
  decide +kernel

private def r1103 : FourthWireRow := ⟨![18688, 13824, 13312, 12928], ![18944, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1103 : packedRowUnitsInt r1103 = 3277044114938771 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1103) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1103) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1103)]
  decide +kernel

private def r1104 : FourthWireRow := ⟨![18688, 13824, 13312, 13056], ![18944, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1104 : packedRowUnitsInt r1104 = 3491732126570969 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1104) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1104) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1104)]
  decide +kernel

private def r1105 : FourthWireRow := ⟨![18688, 13824, 13312, 13184], ![18944, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1105 : packedRowUnitsInt r1105 = 3680503638125455 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1105) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1105) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1105)]
  decide +kernel

private def r1106 : FourthWireRow := ⟨![18688, 13824, 13568, 12800], ![18944, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1106 : packedRowUnitsInt r1106 = 2860179332690045 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1106) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1106) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1106)]
  decide +kernel

private def r1107 : FourthWireRow := ⟨![18688, 13824, 13568, 12928], ![18944, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1107 : packedRowUnitsInt r1107 = 3041367841694179 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1107) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1107) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1107)]
  decide +kernel

private def r1108 : FourthWireRow := ⟨![18688, 13824, 13568, 13056], ![18944, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1108 : packedRowUnitsInt r1108 = 3195407623734776 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1108) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1108) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1108)]
  decide +kernel

private def r1109 : FourthWireRow := ⟨![18688, 13824, 13568, 13184], ![18944, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1109 : packedRowUnitsInt r1109 = 3313079043341702 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1109) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1109) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1109)]
  decide +kernel

private def r1110 : FourthWireRow := ⟨![18688, 14080, 13824, 12544], ![18944, 14336, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1110 : packedRowUnitsInt r1110 = 2154755445195383 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1110) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1110) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1110)]
  decide +kernel

private def r1111 : FourthWireRow := ⟨![18688, 14080, 13824, 13312], ![18944, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1111 : packedRowUnitsInt r1111 = 2305940005675750 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1111) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1111) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1111)]
  decide +kernel

private def r1112 : FourthWireRow := ⟨![18688, 14080, 13824, 13568], ![18944, 14208, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1112 : packedRowUnitsInt r1112 = 1110205462945327 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1112) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1112) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1112)]
  decide +kernel

private def r1113 : FourthWireRow := ⟨![18688, 14336, 13312, 12800], ![18944, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1113 : packedRowUnitsInt r1113 = 4029148860124332 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1113) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1113) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1113)]
  decide +kernel

private def r1114 : FourthWireRow := ⟨![18688, 14336, 13312, 12928], ![18944, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1114 : packedRowUnitsInt r1114 = 4116126409421176 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1114) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1114) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1114)]
  decide +kernel

private def r1115 : FourthWireRow := ⟨![18688, 14336, 13312, 13056], ![18944, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1115 : packedRowUnitsInt r1115 = 4118912417271109 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1115) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1115) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1115)]
  decide +kernel

private def r1116 : FourthWireRow := ⟨![18688, 14336, 13312, 13184], ![18944, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1116 : packedRowUnitsInt r1116 = 4019428659047760 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1116) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1116) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1116)]
  decide +kernel

private def r1117 : FourthWireRow := ⟨![18688, 14336, 13568, 12544], ![18944, 14592, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1117 : packedRowUnitsInt r1117 = 2009332216177962 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1117) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1117) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1117)]
  decide +kernel

private def r1118 : FourthWireRow := ⟨![18688, 14336, 13568, 13312], ![18944, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1118 : packedRowUnitsInt r1118 = 2016493647511009 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1118) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1118) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1118)]
  decide +kernel

private def r1119 : FourthWireRow := ⟨![18688, 14336, 13824, 12544], ![18944, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1119 : packedRowUnitsInt r1119 = 3108556138613242 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1119) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1119) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1119)]
  decide +kernel

private def r1120 : FourthWireRow := ⟨![18688, 14336, 13824, 12800], ![18944, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1120 : packedRowUnitsInt r1120 = 3087550494464582 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1120) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1120) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1120)]
  decide +kernel

private def r1121 : FourthWireRow := ⟨![18688, 14336, 14080, 12416], ![18944, 14592, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1121 : packedRowUnitsInt r1121 = 793700997644983 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1121) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1121) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1121)]
  decide +kernel

private def r1122 : FourthWireRow := ⟨![18688, 14336, 14080, 12800], ![18944, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1122 : packedRowUnitsInt r1122 = 1414083107393170 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1122) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1122) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1122)]
  decide +kernel

private def r1123 : FourthWireRow := ⟨![18688, 14592, 13312, 12544], ![18944, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1123 : packedRowUnitsInt r1123 = 3312600585237848 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1123) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1123) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1123)]
  decide +kernel

private def r1124 : FourthWireRow := ⟨![18688, 14592, 13824, 12416], ![18944, 14848, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1124 : packedRowUnitsInt r1124 = 1239686165138067 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1124) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1124) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1124)]
  decide +kernel

private def r1125 : FourthWireRow := ⟨![18688, 14592, 13824, 12544], ![18944, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1125 : packedRowUnitsInt r1125 = 2221004889295892 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1125) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1125) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1125)]
  decide +kernel

private def r1126 : FourthWireRow := ⟨![18688, 14592, 13824, 12800], ![18944, 14848, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1126 : packedRowUnitsInt r1126 = 1213409546734104 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1126) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1126) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1126)]
  decide +kernel

private def r1127 : FourthWireRow := ⟨![18688, 14592, 14336, 12288], ![18944, 14848, 14592, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1127 : packedRowUnitsInt r1127 = 804008538207041 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1127) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1127) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1127)]
  decide +kernel

private def r1128 : FourthWireRow := ⟨![18688, 14848, 13056, 12544], ![18944, 15104, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1128 : packedRowUnitsInt r1128 = 1730753481522142 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1128) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1128) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1128)]
  decide +kernel

private def r1129 : FourthWireRow := ⟨![18688, 14848, 13312, 12544], ![18944, 15360, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1129 : packedRowUnitsInt r1129 = 2414875083625139 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1129) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1129) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1129)]
  decide +kernel

private def r1130 : FourthWireRow := ⟨![18688, 14848, 13312, 12800], ![18944, 15104, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1130 : packedRowUnitsInt r1130 = 1459134228503613 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1130) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1130) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1130)]
  decide +kernel

private def r1131 : FourthWireRow := ⟨![18688, 14848, 13568, 12544], ![18944, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1131 : packedRowUnitsInt r1131 = 1189715573115355 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1131) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1131) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1131)]
  decide +kernel

private def r1132 : FourthWireRow := ⟨![18688, 14848, 13824, 12288], ![18944, 15104, 14080, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1132 : packedRowUnitsInt r1132 = 956255256115947 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1132) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1132) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1132)]
  decide +kernel

private def r1133 : FourthWireRow := ⟨![18688, 15104, 12800, 12544], ![18944, 15360, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1133 : packedRowUnitsInt r1133 = 2784905470119821 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1133) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1133) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1133)]
  decide +kernel

private def r1134 : FourthWireRow := ⟨![18688, 15104, 13568, 12288], ![18944, 15360, 13824, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1134 : packedRowUnitsInt r1134 = 835374278153021 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1134) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1134) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1134)]
  decide +kernel

private def r1135 : FourthWireRow := ⟨![18688, 15360, 12800, 12544], ![18944, 15616, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1135 : packedRowUnitsInt r1135 = 1206581423621618 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1135) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1135) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1135)]
  decide +kernel

private def r1136 : FourthWireRow := ⟨![18688, 15360, 13056, 12544], ![18944, 15616, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1136 : packedRowUnitsInt r1136 = 893776694195942 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1136) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1136) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1136)]
  decide +kernel

private def r1137 : FourthWireRow := ⟨![18944, 13312, 13056, 12800], ![19456, 13824, 13312, 12864], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1137 : packedRowUnitsInt r1137 = 3482525531822629 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1137) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1137) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1137)]
  decide +kernel

private def r1138 : FourthWireRow := ⟨![18944, 13312, 13056, 12864], ![19456, 13824, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1138 : packedRowUnitsInt r1138 = 3704564837066659 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1138) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1138) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1138)]
  decide +kernel

private def r1139 : FourthWireRow := ⟨![18944, 13312, 13056, 12928], ![19456, 13824, 13312, 12992], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1139 : packedRowUnitsInt r1139 = 3918628825727823 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1139) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1139) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1139)]
  decide +kernel

private def r1140 : FourthWireRow := ⟨![18944, 13312, 13056, 12992], ![19456, 13824, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1140 : packedRowUnitsInt r1140 = 4140257681700351 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1140) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1140) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1140)]
  decide +kernel

private def r1141 : FourthWireRow := ⟨![18944, 13568, 13312, 12800], ![19456, 13824, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1141 : packedRowUnitsInt r1141 = 3605667871725445 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1141) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1141) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1141)]
  decide +kernel

private def r1142 : FourthWireRow := ⟨![18944, 13568, 13312, 12928], ![19456, 13824, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1142 : packedRowUnitsInt r1142 = 3917532919012417 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1142) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1142) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1142)]
  decide +kernel

private def r1143 : FourthWireRow := ⟨![18944, 13568, 13312, 13056], ![19456, 13824, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1143 : packedRowUnitsInt r1143 = 4172063092394179 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1143) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1143) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1143)]
  decide +kernel

private def r1144 : FourthWireRow := ⟨![18944, 13568, 13312, 13184], ![19456, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1144 : packedRowUnitsInt r1144 = 4426259576312733 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1144) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1144) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1144)]
  decide +kernel

private def r1145 : FourthWireRow := ⟨![18944, 13824, 13056, 12800], ![19456, 14080, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1145 : packedRowUnitsInt r1145 = 3431908776352650 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1145) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1145) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1145)]
  decide +kernel

private def r1146 : FourthWireRow := ⟨![18944, 13824, 13056, 12928], ![19456, 14080, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1146 : packedRowUnitsInt r1146 = 3726276191376598 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1146) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1146) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1146)]
  decide +kernel

private def r1147 : FourthWireRow := ⟨![18944, 13824, 13312, 12800], ![19200, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1147 : packedRowUnitsInt r1147 = 3018518720333725 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1147) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1147) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1147)]
  decide +kernel

private def r1148 : FourthWireRow := ⟨![18944, 13824, 13312, 12928], ![19200, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1148 : packedRowUnitsInt r1148 = 3208210448214610 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1148) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1148) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1148)]
  decide +kernel

private def r1149 : FourthWireRow := ⟨![18944, 13824, 13312, 13056], ![19200, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1149 : packedRowUnitsInt r1149 = 3402395501517592 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1149) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1149) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1149)]
  decide +kernel

private def r1150 : FourthWireRow := ⟨![18944, 13824, 13312, 13184], ![19200, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1150 : packedRowUnitsInt r1150 = 3568198510038292 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1150) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1150) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1150)]
  decide +kernel

private def r1151 : FourthWireRow := ⟨![18944, 13824, 13568, 12800], ![19200, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1151 : packedRowUnitsInt r1151 = 2791852012506665 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r1151) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r1151) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r1151)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r1088, r1089, r1090, r1091, r1092, r1093, r1094, r1095, r1096, r1097, r1098, r1099, r1100, r1101, r1102, r1103, r1104, r1105, r1106, r1107, r1108, r1109, r1110, r1111, r1112, r1113, r1114, r1115, r1116, r1117, r1118, r1119, r1120, r1121, r1122, r1123, r1124, r1125, r1126, r1127, r1128, r1129, r1130, r1131, r1132, r1133, r1134, r1135, r1136, r1137, r1138, r1139, r1140, r1141, r1142, r1143, r1144, r1145, r1146, r1147, r1148, r1149, r1150, r1151]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 1088 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 1088).take 64 := by
  have h := decode_archiveBlock 1088 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_1088_1152 :
    (((originalFourthWireRows.drop 1088).take 64).map packedRowUnitsInt).sum = 164467006024762010 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q1088, q1089, q1090, q1091, q1092, q1093, q1094, q1095, q1096, q1097, q1098, q1099, q1100, q1101, q1102, q1103, q1104, q1105, q1106, q1107, q1108, q1109, q1110, q1111, q1112, q1113, q1114, q1115, q1116, q1117, q1118, q1119, q1120, q1121, q1122, q1123, q1124, q1125, q1126, q1127, q1128, q1129, q1130, q1131, q1132, q1133, q1134, q1135, q1136, q1137, q1138, q1139, q1140, q1141, q1142, q1143, q1144, q1145, q1146, q1147, q1148, q1149, q1150, q1151]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
