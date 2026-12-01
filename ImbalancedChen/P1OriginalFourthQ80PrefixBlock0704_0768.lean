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
  (5623, 142918138785888908062634), (5700, 138114260869867222627043), (5719, 136948832263800975159056), (5729, 136338589032804655188086),
  (5797, 132245863749341362901740), (5816, 131119894162657952908791), (5855, 128832484605973633021518), (5893, 126634235408105322941629),
  (5913, 125489251692169240901861), (5980, 121713129783955466151845), (5990, 121157330762960758584141), (6105, 114908804113206513271110),
  (6106, 114855611443560079995205), (6154, 112325189567075707399056), (6184, 110766227403728348138317), (6223, 108765243878673304406483),
  (6282, 105792646483653687459439), (6302, 104799733883962172766482), (6341, 102884810428839137450231), (6410, 99564943853216351090820),
  (6418, 99185602356592390686151), (6420, 99090946604319302845871), (6460, 97212854474546988294236), (6499, 95409072942484037675774),
  (6538, 93632028993026903675543), (6557, 92775894829416929638788), (6592, 91215147654095570453604), (6656, 88415442776377413124320),
  (6687, 87084264076153423577550), (6717, 85811352173798663643696), (6751, 84386794879625933319880), (6766, 83764378501361208531575),
  (6767, 83723015538423389242540), (6797, 82489738131919107353754), (6827, 81271116696410006290857), (6841, 80707410957952862025976),
  (6847, 80466789646872013537984), (6852, 80266714097922333275822), (6875, 79351529619843433726652), (6877, 79272348205308730758991),
  (6887, 78877397931120648848326), (6892, 78680519937258207261316), (6900, 78366341583283314353311), (6923, 77468727538963541571870),
  (6933, 77081065981302510611925), (6940, 76810639266909520474726), (6945, 76617948578974246410098), (6948, 76502522429388514772429),
  (6964, 75889296169822486350453), (6968, 75736614680239428563226), (6984, 75128381491461465040157), (7008, 74223482530969929172749),
  (7013, 74036083069332043950694), (7025, 73587896313341842207656), (7035, 73216098774509636614407), (7038, 73104858731108068633006),
  (7042, 72956753192072162931424), (7046, 72808892592592377333325), (7058, 72366777983276573451729), (7063, 72183211963769390439933),
  (7078, 71634796288136358625753), (7087, 71307386236542030118021), (7093, 71089794229842816827649), (7097, 70945035241063802651190),
  (7108, 70548193036952954270898), (7123, 70009980017125863757228), (7128, 69831326419333451992682), (7139, 69439606416154521001790),
  (7148, 69120453305466132958851), (7153, 68943668023206861935192), (7158, 68767255012710251542013), (7168, 68415543959319955961856),
  (7174, 68205229667412482699923), (7179, 68030375160528878501715), (7189, 67681775318352966933298), (7199, 67334651319285731931726),
  (7204, 67161641618946827384329), (7209, 66988999510434095158999), (7217, 66713535592779545096180), (7219, 66644816250205999951565),
  (7228, 66336303924370649194763), (7229, 66302097908267177412341), (7230, 66267906505146186383686), (7234, 66131286950244490915262),
  (7247, 65688884941770007399400), (7261, 65215201380968929617558), (7270, 64912191673746354982730), (7271, 64878596304917513978535),
  (7291, 64209721252434710094962), (7304, 63778041134108936543094), (7309, 63612656272225719710375), (7315, 63414667204778638892737),
  (7316, 63381719119478812419083), (7319, 63282960666236144533052), (7343, 62497515769206570466339), (7346, 62399911579976517695454),
  (7348, 62334913114973577461849), (7351, 62237521839502457826356), (7353, 62172665229921171982929), (7363, 61849232027582840826139),
  (7373, 61527212689293883275776), (7379, 61334678300314758834750), (7392, 60919258750363951303281), (7398, 60728327303584477624751),
  (7412, 60284781823383633677075), (7414, 60221641922011255796296), (7419, 60064036464111070798476), (7430, 59718531114297150235107),
  (7440, 59405895871652457633926), (7461, 58753874058424239757673), (7463, 58692094722326023687220), (7465, 58630370574691784963342),
  (7476, 58291873055269839984067), (7487, 57955039707898107492671), (7492, 57802482575844611235433), (7493, 57772012262791423678867),
  (7496, 57680683490336524153662), (7498, 57619866080975852103557), (7503, 57468061899719340970369), (7505, 57407435894242939082053),
  (7513, 57165477876849149389993), (7517, 57044826099437054155584), (7519, 56984581925809075416362), (7523, 56864256876399508051369),
  (7525, 56804175947742065584522), (7527, 56744149381225611869234), (7530, 56654211402724138530504), (7533, 56564395590622528144973),
  (7537, 56444831057388640896313), (7545, 56206352228524875193271), (7550, 56057742620622622711751), (7566, 55584459259195459811365),
  (7576, 55290407293187251428526), (7579, 55202453609411716284545), (7581, 55143884894350186039503), (7586, 54997697676781078864992),
  (7599, 54619176652265464988488), (7607, 54387362405098883155438), (7609, 54329542139732428329716), (7619, 54041239304000650698428),
  (7625, 53868895470287814401458), (7628, 53782902679507400832570), (7630, 53725640436604251436971), (7639, 53468615819347547991180),
  (7649, 53184288772705273229963), (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7691, 52004480439537162722409),
  (7701, 51726977015654611068931), (7712, 51423227487504155493032), (7722, 51148455650912512339586), (7723, 51121049794251700164039),
  (7726, 51038909948399361751129), (7731, 50902269099279951471017), (7733, 50847703300065893202379), (7743, 50575649310655546769157),
  (7746, 50494284689139755037646), (7754, 50277879070274735391099), (7764, 50008529273740986936835), (7773, 49767211455059779468098),
  (7775, 49713726171009053092788), (7776, 49687002723940648162249), (7783, 49500296614660561959590), (7786, 49420471339042963555025),
  (7793, 49234658889800339204289), (7795, 49181684330091386925237), (7803, 48970295229999680054572), (7807, 48864905822711573043237),
  (7812, 48733454747872871018181), (7816, 48628522198995526782640), (7822, 48471503439981538953755), (7824, 48419265107388308395743),
  (7833, 48184818271633134565297), (7837, 48080947916171009380618), (7848, 47796343978575675301348), (7851, 47718988954803307240993),
  (7865, 47359492832041765839450), (7870, 47231696658829462330030), (7900, 46471473723391429888348), (7906, 46320773034355658909927),
  (7910, 46220553990583053960174), (7916, 46070597077246203858934), (7921, 45945973259906796498740), (7926, 45821658394030207618790),
  (7929, 45747217618788244158408), (7931, 45697652113280500970142), (7934, 45623396313497479469017), (7936, 45573954051860253193747),
  (7942, 45425922713422705253308), (7952, 45180187238098190003202), (7963, 44911295006492989395606), (7979, 44522820890560400812273),
  (8025, 43423298930362304030105), (8029, 43328898086404247721831), (8030, 43305327998217151413547), (8080, 42142120031891252229620),
  (8107, 41526382759044619725603), (8109, 41481116250597534503981), (8111, 41435897028535790985935), (8130, 41008668588056709476997),
  (8131, 40986300681220689080588), (8132, 40963944535104397065069) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r704 : FourthWireRow := ⟨![16896, 14592, 13824, 13312], ![17152, 14848, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q704 : packedRowUnitsInt r704 = 1962396338895730 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r704) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r704) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r704)]
  decide +kernel

private def r705 : FourthWireRow := ⟨![16896, 14592, 13824, 13568], ![17152, 14720, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q705 : packedRowUnitsInt r705 = 910376876904982 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r705) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r705) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r705)]
  decide +kernel

private def r706 : FourthWireRow := ⟨![16896, 14592, 14080, 12544], ![17152, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q706 : packedRowUnitsInt r706 = 1707049758281418 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r706) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r706) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r706)]
  decide +kernel

private def r707 : FourthWireRow := ⟨![16896, 14592, 14336, 12544], ![17152, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q707 : packedRowUnitsInt r707 = 1439384232605678 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r707) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r707) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r707)]
  decide +kernel

private def r708 : FourthWireRow := ⟨![16896, 14592, 14336, 12800], ![17152, 14848, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q708 : packedRowUnitsInt r708 = 1364825821390094 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r708) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r708) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r708)]
  decide +kernel

private def r709 : FourthWireRow := ⟨![16896, 14848, 13056, 12800], ![17408, 15360, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q709 : packedRowUnitsInt r709 = 4348716019011149 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r709) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r709) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r709)]
  decide +kernel

private def r710 : FourthWireRow := ⟨![16896, 14848, 13056, 12928], ![17408, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q710 : packedRowUnitsInt r710 = 4563261126498252 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r710) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r710) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r710)]
  decide +kernel

private def r711 : FourthWireRow := ⟨![16896, 14848, 13312, 12800], ![17152, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q711 : packedRowUnitsInt r711 = 3935169780161091 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r711) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r711) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r711)]
  decide +kernel

private def r712 : FourthWireRow := ⟨![16896, 14848, 13312, 13056], ![17152, 15104, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q712 : packedRowUnitsInt r712 = 4069024089730792 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r712) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r712) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r712)]
  decide +kernel

private def r713 : FourthWireRow := ⟨![16896, 14848, 13568, 13312], ![17152, 15104, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q713 : packedRowUnitsInt r713 = 1686462600054480 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r713) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r713) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r713)]
  decide +kernel

private def r714 : FourthWireRow := ⟨![16896, 14848, 13824, 12544], ![17152, 15360, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q714 : packedRowUnitsInt r714 = 2583267081657114 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r714) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r714) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r714)]
  decide +kernel

private def r715 : FourthWireRow := ⟨![16896, 14848, 13824, 12800], ![17152, 15104, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q715 : packedRowUnitsInt r715 = 2619391164639507 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r715) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r715) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r715)]
  decide +kernel

private def r716 : FourthWireRow := ⟨![16896, 14848, 14080, 12544], ![17152, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q716 : packedRowUnitsInt r716 = 1288636792642198 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r716) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r716) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r716)]
  decide +kernel

private def r717 : FourthWireRow := ⟨![16896, 14848, 14080, 12800], ![17152, 15104, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q717 : packedRowUnitsInt r717 = 1171123637427449 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r717) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r717) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r717)]
  decide +kernel

private def r718 : FourthWireRow := ⟨![16896, 14848, 14336, 12544], ![17152, 15104, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q718 : packedRowUnitsInt r718 = 955881326834077 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r718) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r718) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r718)]
  decide +kernel

private def r719 : FourthWireRow := ⟨![16896, 14848, 14592, 12288], ![17152, 15104, 14848, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q719 : packedRowUnitsInt r719 = 769232457510654 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r719) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r719) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r719)]
  decide +kernel

private def r720 : FourthWireRow := ⟨![16896, 15104, 13312, 12800], ![17152, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q720 : packedRowUnitsInt r720 = 3007464885925048 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r720) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r720) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r720)]
  decide +kernel

private def r721 : FourthWireRow := ⟨![16896, 15104, 13312, 13056], ![17152, 15360, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q721 : packedRowUnitsInt r721 = 1707211444021352 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r721) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r721) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r721)]
  decide +kernel

private def r722 : FourthWireRow := ⟨![16896, 15104, 13568, 12544], ![17152, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q722 : packedRowUnitsInt r722 = 1424601322990719 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r722) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r722) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r722)]
  decide +kernel

private def r723 : FourthWireRow := ⟨![16896, 15360, 13056, 12800], ![17152, 15872, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q723 : packedRowUnitsInt r723 = 2541679477603931 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r723) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r723) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r723)]
  decide +kernel

private def r724 : FourthWireRow := ⟨![16896, 15360, 13312, 12544], ![17152, 15872, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q724 : packedRowUnitsInt r724 = 2052868092929517 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r724) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r724) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r724)]
  decide +kernel

private def r725 : FourthWireRow := ⟨![16896, 15360, 13312, 12800], ![17152, 15616, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q725 : packedRowUnitsInt r725 = 1229968149847767 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r725) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r725) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r725)]
  decide +kernel

private def r726 : FourthWireRow := ⟨![16896, 15360, 13568, 12544], ![17152, 15616, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q726 : packedRowUnitsInt r726 = 997941761476216 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r726) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r726) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r726)]
  decide +kernel

private def r727 : FourthWireRow := ⟨![16896, 15616, 13056, 12544], ![17152, 15872, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q727 : packedRowUnitsInt r727 = 1156152731850803 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r727) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r727) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r727)]
  decide +kernel

private def r728 : FourthWireRow := ⟨![16896, 15872, 12800, 12544], ![17152, 16128, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q728 : packedRowUnitsInt r728 = 1026291232371039 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r728) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r728) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r728)]
  decide +kernel

private def r729 : FourthWireRow := ⟨![17152, 13568, 13312, 13184], ![17408, 13824, 13440, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q729 : packedRowUnitsInt r729 = 1298566498348570 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r729) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r729) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r729)]
  decide +kernel

private def r730 : FourthWireRow := ⟨![17152, 13568, 13440, 13056], ![17408, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q730 : packedRowUnitsInt r730 = 2271774453512268 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r730) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r730) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r730)]
  decide +kernel

private def r731 : FourthWireRow := ⟨![17152, 13824, 13184, 13056], ![17408, 14080, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q731 : packedRowUnitsInt r731 = 1125180795497328 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r731) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r731) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r731)]
  decide +kernel

private def r732 : FourthWireRow := ⟨![17152, 13824, 13568, 12928], ![17408, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q732 : packedRowUnitsInt r732 = 3450145424338900 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r732) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r732) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r732)]
  decide +kernel

private def r733 : FourthWireRow := ⟨![17152, 14080, 13184, 13056], ![17408, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q733 : packedRowUnitsInt r733 = 1040340456447835 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r733) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r733) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r733)]
  decide +kernel

private def r734 : FourthWireRow := ⟨![17152, 14080, 13312, 12928], ![17408, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q734 : packedRowUnitsInt r734 = 1807840269728864 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r734) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r734) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r734)]
  decide +kernel

private def r735 : FourthWireRow := ⟨![17152, 14080, 13568, 12864], ![17408, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q735 : packedRowUnitsInt r735 = 845718950873129 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r735) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r735) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r735)]
  decide +kernel

private def r736 : FourthWireRow := ⟨![17152, 14336, 13056, 12928], ![17408, 14592, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q736 : packedRowUnitsInt r736 = 894682603156260 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r736) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r736) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r736)]
  decide +kernel

private def r737 : FourthWireRow := ⟨![17152, 14336, 13184, 12928], ![17408, 14592, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q737 : packedRowUnitsInt r737 = 873766914318034 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r737) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r737) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r737)]
  decide +kernel

private def r738 : FourthWireRow := ⟨![17152, 14336, 13184, 13056], ![17408, 14592, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q738 : packedRowUnitsInt r738 = 940201069977589 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r738) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r738) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r738)]
  decide +kernel

private def r739 : FourthWireRow := ⟨![17152, 14336, 13312, 12864], ![17408, 14592, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q739 : packedRowUnitsInt r739 = 801974847374255 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r739) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r739) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r739)]
  decide +kernel

private def r740 : FourthWireRow := ⟨![17152, 14336, 13312, 12928], ![17408, 14592, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q740 : packedRowUnitsInt r740 = 1628073146550032 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r740) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r740) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r740)]
  decide +kernel

private def r741 : FourthWireRow := ⟨![17152, 14336, 13312, 13056], ![17408, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q741 : packedRowUnitsInt r741 = 3316422704456386 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r741) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r741) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r741)]
  decide +kernel

private def r742 : FourthWireRow := ⟨![17152, 14336, 13568, 12800], ![17408, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q742 : packedRowUnitsInt r742 = 4899992171831091 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r742) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r742) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r742)]
  decide +kernel

private def r743 : FourthWireRow := ⟨![17152, 14336, 13824, 12800], ![17408, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q743 : packedRowUnitsInt r743 = 4016827321247716 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r743) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r743) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r743)]
  decide +kernel

private def r744 : FourthWireRow := ⟨![17152, 14336, 13824, 12928], ![17408, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q744 : packedRowUnitsInt r744 = 4108943703412153 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r744) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r744) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r744)]
  decide +kernel

private def r745 : FourthWireRow := ⟨![17152, 14336, 13824, 13056], ![17408, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q745 : packedRowUnitsInt r745 = 4117804514050099 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r745) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r745) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r745)]
  decide +kernel

private def r746 : FourthWireRow := ⟨![17152, 14336, 13824, 13184], ![17408, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q746 : packedRowUnitsInt r746 = 4022611510357897 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r746) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r746) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r746)]
  decide +kernel

private def r747 : FourthWireRow := ⟨![17152, 14336, 13824, 13312], ![17408, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q747 : packedRowUnitsInt r747 = 4456003763650732 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r747) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r747) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r747)]
  decide +kernel

private def r748 : FourthWireRow := ⟨![17152, 14336, 13824, 13568], ![17408, 14592, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q748 : packedRowUnitsInt r748 = 2375529075532120 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r748) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r748) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r748)]
  decide +kernel

private def r749 : FourthWireRow := ⟨![17152, 14336, 14080, 13568], ![17408, 14464, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q749 : packedRowUnitsInt r749 = 936255622755336 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r749) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r749) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r749)]
  decide +kernel

private def r750 : FourthWireRow := ⟨![17152, 14336, 14208, 12544], ![17408, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q750 : packedRowUnitsInt r750 = 1002289481281854 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r750) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r750) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r750)]
  decide +kernel

private def r751 : FourthWireRow := ⟨![17152, 14592, 13056, 12928], ![17408, 14848, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q751 : packedRowUnitsInt r751 = 804823672445576 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r751) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r751) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r751)]
  decide +kernel

private def r752 : FourthWireRow := ⟨![17152, 14592, 13184, 12800], ![17408, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q752 : packedRowUnitsInt r752 = 1385328984744126 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r752) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r752) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r752)]
  decide +kernel

private def r753 : FourthWireRow := ⟨![17152, 14592, 13184, 13056], ![17408, 14848, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q753 : packedRowUnitsInt r753 = 823645028117320 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r753) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r753) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r753)]
  decide +kernel

private def r754 : FourthWireRow := ⟨![17152, 14592, 13312, 12800], ![17408, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q754 : packedRowUnitsInt r754 = 2417633451899184 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r754) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r754) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r754)]
  decide +kernel

private def r755 : FourthWireRow := ⟨![17152, 14592, 13312, 12928], ![17408, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q755 : packedRowUnitsInt r755 = 2547591138549943 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r755) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r755) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r755)]
  decide +kernel

private def r756 : FourthWireRow := ⟨![17152, 14592, 13312, 13056], ![17408, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q756 : packedRowUnitsInt r756 = 2647096729170459 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r756) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r756) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r756)]
  decide +kernel

private def r757 : FourthWireRow := ⟨![17152, 14592, 13312, 13184], ![17408, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q757 : packedRowUnitsInt r757 = 2707237917052093 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r757) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r757) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r757)]
  decide +kernel

private def r758 : FourthWireRow := ⟨![17152, 14592, 13824, 13312], ![17408, 14848, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q758 : packedRowUnitsInt r758 = 1737202882670556 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r758) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r758) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r758)]
  decide +kernel

private def r759 : FourthWireRow := ⟨![17152, 14592, 13952, 12544], ![17408, 14848, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q759 : packedRowUnitsInt r759 = 928399880665801 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r759) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r759) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r759)]
  decide +kernel

private def r760 : FourthWireRow := ⟨![17152, 14592, 14080, 12544], ![17408, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q760 : packedRowUnitsInt r760 = 1623763536398557 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r760) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r760) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r760)]
  decide +kernel

private def r761 : FourthWireRow := ⟨![17152, 14592, 14336, 12544], ![17408, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q761 : packedRowUnitsInt r761 = 1337709187592630 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r761) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r761) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r761)]
  decide +kernel

private def r762 : FourthWireRow := ⟨![17152, 14592, 14336, 12800], ![17408, 14848, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q762 : packedRowUnitsInt r762 = 1212330134290623 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r762) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r762) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r762)]
  decide +kernel

private def r763 : FourthWireRow := ⟨![17152, 14848, 13312, 12800], ![17408, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q763 : packedRowUnitsInt r763 = 3749627365341598 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r763) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r763) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r763)]
  decide +kernel

private def r764 : FourthWireRow := ⟨![17152, 14848, 13312, 13056], ![17408, 15104, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q764 : packedRowUnitsInt r764 = 3787616793258039 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r764) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r764) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r764)]
  decide +kernel

private def r765 : FourthWireRow := ⟨![17152, 14848, 13696, 12544], ![17408, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q765 : packedRowUnitsInt r765 = 856713822003551 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r765) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r765) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r765)]
  decide +kernel

private def r766 : FourthWireRow := ⟨![17152, 14848, 13824, 12544], ![17408, 15360, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q766 : packedRowUnitsInt r766 = 2401651390429537 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r766) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r766) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r766)]
  decide +kernel

private def r767 : FourthWireRow := ⟨![17152, 14848, 13824, 12800], ![17408, 15104, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q767 : packedRowUnitsInt r767 = 1454899400325954 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r767) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r767) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r767)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r704, r705, r706, r707, r708, r709, r710, r711, r712, r713, r714, r715, r716, r717, r718, r719, r720, r721, r722, r723, r724, r725, r726, r727, r728, r729, r730, r731, r732, r733, r734, r735, r736, r737, r738, r739, r740, r741, r742, r743, r744, r745, r746, r747, r748, r749, r750, r751, r752, r753, r754, r755, r756, r757, r758, r759, r760, r761, r762, r763, r764, r765, r766, r767]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 704 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 704).take 64 := by
  have h := decode_archiveBlock 704 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_704_768 :
    (((originalFourthWireRows.drop 704).take 64).map packedRowUnitsInt).sum = 133172594816915052 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q704, q705, q706, q707, q708, q709, q710, q711, q712, q713, q714, q715, q716, q717, q718, q719, q720, q721, q722, q723, q724, q725, q726, q727, q728, q729, q730, q731, q732, q733, q734, q735, q736, q737, q738, q739, q740, q741, q742, q743, q744, q745, q746, q747, q748, q749, q750, q751, q752, q753, q754, q755, q756, q757, q758, q759, q760, q761, q762, q763, q764, q765, q766, q767]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
