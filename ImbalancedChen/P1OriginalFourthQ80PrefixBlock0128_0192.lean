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
  (5490, 151527650054577771992501), (5519, 149616141706023851267071), (5595, 144697517674676364431362), (5651, 141156178781980084567554),
  (5699, 138175816380590840050563), (5738, 135791215372099627682699), (5784, 133020667629240951117347), (5803, 131889470148107169230368),
  (5826, 130530336755345494166249), (5843, 129532909358400981047664), (5886, 127036927714911033598893), (5917, 125261241652378854114830),
  (5932, 124409123010851958124594), (5961, 122774706345418070321643), (6006, 120272232005257758407522), (6020, 119501975382767921392876),
  (6034, 118735627825721749507559), (6038, 118517387322935422174266), (6067, 116944619936531709700910), (6125, 113848648120844194392357),
  (6144, 112848685607236742176147), (6183, 110817915224287968593273), (6188, 110559666984832220026693), (6192, 110353411704736293018571),
  (6197, 110096021213956683064264), (6202, 109839106367829493993293), (6231, 108358347790246850137667), (6260, 106893446816998060380418),
  (6282, 105792646483653687459439), (6289, 105444282603431195727516), (6296, 105096828630870193315449), (6367, 101623691016402084549928),
  (6369, 101527192317219768501384), (6374, 101286263705858544458788), (6379, 101045789100269383697477), (6420, 99090946604319302845871),
  (6434, 98430363913931859051553), (6454, 97492749773270991655167), (6461, 97166267436718040051471), (6505, 95133948013601557477488),
  (6528, 94085147282323025114247), (6531, 93949028804832025212614), (6549, 93135608652889753652440), (6558, 92731008574683209443248),
  (6566, 92372541410339886866095), (6617, 90113210369563064564571), (6637, 89239336913927664513395), (6647, 88804946941084135623777),
  (6656, 88415442776377413124320), (6681, 87340651513049265899629), (6696, 86700813101519538807149), (6715, 85895746344566584614217),
  (6716, 85853540947212130549983), (6730, 85264408967555642105510), (6736, 85012918387452385023999), (6755, 84220455288903951874578),
  (6814, 81797393712915415412033), (6840, 80747570848172439228244), (6852, 80266714097922333275822), (6876, 79311930931862434782198),
  (6893, 78641192045597821690482), (6897, 78484039368820650427759), (6900, 78366341583283314353311), (6903, 78248786582126930345495),
  (6925, 77391069169450602079709), (6932, 77119761271137089259932), (6950, 76425650040189700269092), (6978, 75356002090849399575283),
  (6981, 75242121840405647223222), (7008, 74223482530969929172749), (7011, 74110996566015768574956), (7071, 71890298019652068555497),
  (7090, 71198522165067641759827), (7095, 71017384520655250344808), (7120, 70117352174485041773202), (7128, 69831326419333451992682),
  (7129, 69795640665857364737422), (7134, 69617436523849286620940), (7143, 69297611322307613053266), (7164, 68556050148253852459075),
  (7168, 68415543959319955961856), (7179, 68030375160528878501715), (7208, 67023498546633305441091), (7209, 66988999510434095158999),
  (7229, 66302097908267177412341), (7255, 65417860098071555582261), (7259, 65282696256808111772034), (7269, 64945801508337347732020),
  (7271, 64878596304917513978535), (7275, 64744359415889649441483), (7279, 64610353693851979599800), (7290, 64243028053741125373815),
  (7305, 63744935485689435360389), (7315, 63414667204778638892737), (7326, 63053024339783531984178), (7333, 62823787128993444511469),
  (7336, 62725756327204038026010), (7349, 62302435170361781174039), (7352, 62205086446292101007498), (7359, 61978435450588217842218),
  (7365, 61784715161746721914948), (7377, 61398800060005325908306), (7384, 61174620298236145278738), (7387, 61078754317123394279208),
  (7392, 60919258750363951303281), (7399, 60696554478507757746304), (7405, 60506211712223485914650), (7409, 60379596458888708607433),
  (7412, 60284781823383633677075), (7414, 60221641922011255796296), (7427, 59812592751644416110688), (7430, 59718531114297150235107),
  (7440, 59405895871652457633926), (7450, 59094648104360909100393), (7470, 58476301478651702474758), (7473, 58384025331059949303621),
  (7490, 57863464305302219945652), (7502, 57498395395886955322644), (7508, 57316599303355941998589), (7510, 57256109815591354176412),
  (7527, 56744149381225611869234), (7530, 56654211402724138530504), (7533, 56564395590622528144973), (7549, 56087437512439347902990),
  (7550, 56057742620622622711751), (7558, 55820669510874513766378), (7560, 55761536120360587396745), (7562, 55702456632320273884014),
  (7576, 55290407293187251428526), (7580, 55173162546633631763566), (7586, 54997697676781078864992), (7590, 54880988960810874848439),
  (7600, 54590153183776925219027), (7602, 54532146280861091352673), (7640, 53440123674342512784513), (7641, 53411644746798506007035),
  (7650, 53155928658973115912062), (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7675, 52451202894759498697931),
  (7680, 52311242306580915984101), (7686, 52143721558983999611557), (7691, 52004480439537162722409), (7701, 51726977015654611068931),
  (7711, 51450776066706150730046), (7712, 51423227487504155493032), (7721, 51175874466778478786369), (7731, 50902269099279951471017),
  (7732, 50874979735602218336186), (7742, 50602796635195829411361), (7762, 50062296499799881521123), (7771, 49820747946085204961061),
  (7781, 49553577315722383123236), (7791, 49287684412082730989911), (7799, 49075888000966833232493), (7807, 48864905822711573043237),
  (7811, 48759719584854854929259), (7812, 48733454747872871018181), (7816, 48628522198995526782640), (7821, 48497641583802854689548),
  (7824, 48419265107388308395743), (7831, 48236829154480371496233), (7834, 48158831761002607994814), (7840, 48003177538774790106708),
  (7843, 47925520547675255976909), (7844, 47899660066916632016585), (7853, 47667481771390865357331), (7855, 47616024825988863195437),
  (7858, 47538933551810014977503), (7871, 47206174962384561754478), (7875, 47104213204694912151826), (7888, 46774217082156146456239),
  (7891, 46698363295462707929288), (7894, 46622621526661980171269), (7906, 46320773034355658909927), (7926, 45821658394030207618790),
  (7929, 45747217618788244158408), (7931, 45697652113280500970142), (7947, 45302901449567874076544), (7952, 45180187238098190003202),
  (7959, 45008902497957096182528), (7963, 44911295006492989395606), (7967, 44813883285203232394749), (7977, 44571209261056827670698),
  (7988, 44305676265518691679879), (7992, 44209483918431747766532), (8004, 43922072732869923304502), (8008, 43826657011225082412348),
  (8010, 43779021798635150179066), (8024, 43446929278369640365957), (8029, 43328898086404247721831), (8059, 42627022827775076669007),
  (8066, 42464803739491700870553), (8070, 42372369897170687131445), (8091, 41890219804902563364440), (8092, 41867391070288368396326),
  (8093, 41844574204578386328523), (8109, 41481116250597534503981), (8111, 41435897028535790985935), (8131, 40986300681220689080588),
  (8151, 40541408632440187575255), (8152, 40519287122625172367631), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r128 : FourthWireRow := ⟨![15104, 14592, 13824, 13056], ![15360, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q128 : packedRowUnitsInt r128 = 2893192253735965 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r128) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r128) hidx]
  decide +kernel

private def r129 : FourthWireRow := ⟨![15104, 14592, 13824, 13184], ![15360, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q129 : packedRowUnitsInt r129 = 3008665597202764 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r129) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r129) hidx]
  decide +kernel

private def r130 : FourthWireRow := ⟨![15104, 14592, 13824, 13568], ![15360, 14848, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q130 : packedRowUnitsInt r130 = 3302886858428540 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r130) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r130) hidx]
  decide +kernel

private def r131 : FourthWireRow := ⟨![15104, 14592, 14080, 13824], ![15360, 14848, 14208, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q131 : packedRowUnitsInt r131 = 1199948693809696 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r131) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r131) hidx]
  decide +kernel

private def r132 : FourthWireRow := ⟨![15104, 14592, 14208, 12544], ![15360, 14848, 14336, 12800], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q132 : packedRowUnitsInt r132 = 551889875957822 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r132) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r132) hidx]
  decide +kernel

private def r133 : FourthWireRow := ⟨![15104, 14592, 14336, 12544], ![15360, 14848, 14592, 12800], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q133 : packedRowUnitsInt r133 = 1113786750775085 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r133) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r133) hidx]
  decide +kernel

private def r134 : FourthWireRow := ⟨![15104, 14592, 14336, 13312], ![15360, 14848, 14592, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q134 : packedRowUnitsInt r134 = 2206650437161204 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r134) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r134) hidx]
  decide +kernel

private def r135 : FourthWireRow := ⟨![15104, 14592, 14336, 13568], ![15360, 14720, 14592, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q135 : packedRowUnitsInt r135 = 1072080676348083 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r135) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r135) hidx]
  decide +kernel

private def r136 : FourthWireRow := ⟨![15104, 14848, 13568, 13312], ![15360, 15104, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q136 : packedRowUnitsInt r136 = 3024468377590418 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r136) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r136) hidx]
  decide +kernel

private def r137 : FourthWireRow := ⟨![15232, 14080, 13312, 12800], ![15360, 14336, 13568, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q137 : packedRowUnitsInt r137 = 371410144687718 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r137) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r137) hidx]
  decide +kernel

private def r138 : FourthWireRow := ⟨![15360, 13568, 13312, 13056], ![15616, 13824, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q138 : packedRowUnitsInt r138 = 800427415959349 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r138) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r138) hidx]
  decide +kernel

private def r139 : FourthWireRow := ⟨![15360, 13824, 13312, 12928], ![15616, 14080, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q139 : packedRowUnitsInt r139 = 1355470570722977 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r139) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r139) hidx]
  decide +kernel

private def r140 : FourthWireRow := ⟨![15360, 13824, 13312, 13056], ![15616, 14080, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q140 : packedRowUnitsInt r140 = 700260271996883 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r140) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r140) hidx]
  decide +kernel

private def r141 : FourthWireRow := ⟨![15360, 13824, 13312, 13184], ![15616, 14080, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q141 : packedRowUnitsInt r141 = 682249100485837 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r141) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r141) hidx]
  decide +kernel

private def r142 : FourthWireRow := ⟨![15360, 13824, 13568, 12800], ![15616, 14080, 13824, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q142 : packedRowUnitsInt r142 = 602923098479591 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r142) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r142) hidx]
  decide +kernel

private def r143 : FourthWireRow := ⟨![15360, 13824, 13568, 13056], ![15616, 14080, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q143 : packedRowUnitsInt r143 = 770530111693970 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r143) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r143) hidx]
  decide +kernel

private def r144 : FourthWireRow := ⟨![15360, 13824, 13568, 13184], ![15616, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q144 : packedRowUnitsInt r144 = 1853828121263940 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r144) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r144) hidx]
  decide +kernel

private def r145 : FourthWireRow := ⟨![15360, 13824, 13568, 13312], ![15616, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q145 : packedRowUnitsInt r145 = 2004834290519400 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r145) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r145) hidx]
  decide +kernel

private def r146 : FourthWireRow := ⟨![15360, 13824, 13568, 13440], ![15616, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q146 : packedRowUnitsInt r146 = 2148894681005692 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r146) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r146) hidx]
  decide +kernel

private def r147 : FourthWireRow := ⟨![15360, 14080, 13184, 12800], ![15616, 14336, 13312, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q147 : packedRowUnitsInt r147 = 238264673020429 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r147) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r147) hidx]
  decide +kernel

private def r148 : FourthWireRow := ⟨![15360, 14080, 13184, 13056], ![15616, 14336, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q148 : packedRowUnitsInt r148 = 467142773908574 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r148) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r148) hidx]
  decide +kernel

private def r149 : FourthWireRow := ⟨![15360, 14080, 13312, 12800], ![15616, 14336, 13568, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q149 : packedRowUnitsInt r149 = 747814137251387 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r149) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r149) hidx]
  decide +kernel

private def r150 : FourthWireRow := ⟨![15360, 14080, 13312, 13056], ![15616, 14336, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q150 : packedRowUnitsInt r150 = 957634596702353 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r150) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r150) hidx]
  decide +kernel

private def r151 : FourthWireRow := ⟨![15360, 14080, 13312, 13184], ![15616, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q151 : packedRowUnitsInt r151 = 1846201363494518 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r151) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r151) hidx]
  decide +kernel

private def r152 : FourthWireRow := ⟨![15360, 14080, 13568, 12800], ![15616, 14336, 13824, 13056], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q152 : packedRowUnitsInt r152 = 1093897027366555 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r152) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r152) hidx]
  decide +kernel

private def r153 : FourthWireRow := ⟨![15360, 14080, 13568, 13056], ![15616, 14336, 13824, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q153 : packedRowUnitsInt r153 = 991694560488984 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r153) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r153) hidx]
  decide +kernel

private def r154 : FourthWireRow := ⟨![15360, 14080, 13568, 13184], ![15616, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q154 : packedRowUnitsInt r154 = 1984996976849947 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r154) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r154) hidx]
  decide +kernel

private def r155 : FourthWireRow := ⟨![15360, 14080, 13568, 13312], ![15616, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q155 : packedRowUnitsInt r155 = 2135003855682184 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r155) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r155) hidx]
  decide +kernel

private def r156 : FourthWireRow := ⟨![15360, 14080, 13568, 13440], ![15616, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q156 : packedRowUnitsInt r156 = 2275172259444708 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r156) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r156) hidx]
  decide +kernel

private def r157 : FourthWireRow := ⟨![15360, 14080, 13824, 12800], ![15616, 14336, 14080, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q157 : packedRowUnitsInt r157 = 922197496055189 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r157) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r157) hidx]
  decide +kernel

private def r158 : FourthWireRow := ⟨![15360, 14080, 13824, 12928], ![15616, 14336, 14080, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q158 : packedRowUnitsInt r158 = 940227327996059 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r158) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r158) hidx]
  decide +kernel

private def r159 : FourthWireRow := ⟨![15360, 14080, 13824, 13056], ![15616, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q159 : packedRowUnitsInt r159 = 3659817544679747 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r159) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r159) hidx]
  decide +kernel

private def r160 : FourthWireRow := ⟨![15360, 14080, 13824, 13312], ![15872, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q160 : packedRowUnitsInt r160 = 4211370703755253 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r160) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r160) hidx]
  decide +kernel

private def r161 : FourthWireRow := ⟨![15360, 14080, 13824, 13440], ![15872, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q161 : packedRowUnitsInt r161 = 4441325909831323 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r161) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r161) hidx]
  decide +kernel

private def r162 : FourthWireRow := ⟨![15360, 14080, 13824, 13568], ![15872, 14336, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q162 : packedRowUnitsInt r162 = 4633390698412298 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r162) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r162) hidx]
  decide +kernel

private def r163 : FourthWireRow := ⟨![15360, 14080, 13824, 13696], ![15872, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q163 : packedRowUnitsInt r163 = 4776749046461532 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r163) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r163) hidx]
  decide +kernel

private def r164 : FourthWireRow := ⟨![15360, 14336, 13184, 13056], ![15616, 14592, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q164 : packedRowUnitsInt r164 = 593919484627645 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r164) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r164) hidx]
  decide +kernel

private def r165 : FourthWireRow := ⟨![15360, 14336, 13312, 12800], ![15616, 14592, 13568, 12928], 11⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q165 : packedRowUnitsInt r165 = 376859864679608 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r165) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r165) hidx]
  decide +kernel

private def r166 : FourthWireRow := ⟨![15360, 14336, 13312, 12928], ![15616, 14592, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q166 : packedRowUnitsInt r166 = 1108256371285193 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r166) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r166) hidx]
  decide +kernel

private def r167 : FourthWireRow := ⟨![15360, 14336, 13312, 13056], ![15616, 14592, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q167 : packedRowUnitsInt r167 = 1154498878844669 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r167) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r167) hidx]
  decide +kernel

private def r168 : FourthWireRow := ⟨![15360, 14336, 13312, 13184], ![15616, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q168 : packedRowUnitsInt r168 = 1947426520204118 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r168) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r168) hidx]
  decide +kernel

private def r169 : FourthWireRow := ⟨![15360, 14336, 13568, 12800], ![15616, 14592, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q169 : packedRowUnitsInt r169 = 1027771197882873 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r169) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r169) hidx]
  decide +kernel

private def r170 : FourthWireRow := ⟨![15360, 14336, 13568, 12928], ![15616, 14592, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q170 : packedRowUnitsInt r170 = 1068504798375941 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r170) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r170) hidx]
  decide +kernel

private def r171 : FourthWireRow := ⟨![15360, 14336, 13568, 13056], ![15616, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q171 : packedRowUnitsInt r171 = 3529369846842430 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r171) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r171) hidx]
  decide +kernel

private def r172 : FourthWireRow := ⟨![15360, 14336, 13568, 13312], ![15872, 14592, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q172 : packedRowUnitsInt r172 = 4041599827260911 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r172) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r172) hidx]
  decide +kernel

private def r173 : FourthWireRow := ⟨![15360, 14336, 13568, 13440], ![15872, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q173 : packedRowUnitsInt r173 = 4248554640043629 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r173) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r173) hidx]
  decide +kernel

private def r174 : FourthWireRow := ⟨![15360, 14336, 13824, 12800], ![15616, 14592, 14080, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q174 : packedRowUnitsInt r174 = 928100076099119 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r174) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r174) hidx]
  decide +kernel

private def r175 : FourthWireRow := ⟨![15360, 14336, 13824, 12928], ![15616, 14592, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q175 : packedRowUnitsInt r175 = 1670819499146719 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r175) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r175) hidx]
  decide +kernel

private def r176 : FourthWireRow := ⟨![15360, 14336, 13824, 13056], ![15616, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q176 : packedRowUnitsInt r176 = 3426736008178229 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r176) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r176) hidx]
  decide +kernel

private def r177 : FourthWireRow := ⟨![15360, 14336, 13824, 13312], ![15616, 14848, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q177 : packedRowUnitsInt r177 = 3503661611786398 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r177) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r177) hidx]
  decide +kernel

private def r178 : FourthWireRow := ⟨![15360, 14336, 13824, 13440], ![15616, 14848, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q178 : packedRowUnitsInt r178 = 3596201044117818 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r178) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r178) hidx]
  decide +kernel

private def r179 : FourthWireRow := ⟨![15360, 14336, 13824, 13568], ![15616, 14848, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q179 : packedRowUnitsInt r179 = 3635209327445331 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r179) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r179) hidx]
  decide +kernel

private def r180 : FourthWireRow := ⟨![15360, 14336, 13824, 13696], ![15616, 14848, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q180 : packedRowUnitsInt r180 = 3609989509837225 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r180) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r180) hidx]
  decide +kernel

private def r181 : FourthWireRow := ⟨![15360, 14336, 14080, 12800], ![15616, 14592, 14336, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q181 : packedRowUnitsInt r181 = 757956107551290 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r181) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r181) hidx]
  decide +kernel

private def r182 : FourthWireRow := ⟨![15360, 14336, 14080, 12928], ![15616, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q182 : packedRowUnitsInt r182 = 1564460833184150 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r182) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r182) hidx]
  decide +kernel

private def r183 : FourthWireRow := ⟨![15360, 14336, 14080, 13056], ![15616, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q183 : packedRowUnitsInt r183 = 3149761153683939 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r183) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r183) hidx]
  decide +kernel

private def r184 : FourthWireRow := ⟨![15360, 14336, 14080, 13312], ![15616, 14848, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q184 : packedRowUnitsInt r184 = 3061879521402068 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r184) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r184) hidx]
  decide +kernel

private def r185 : FourthWireRow := ⟨![15360, 14336, 14080, 13440], ![15616, 14848, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q185 : packedRowUnitsInt r185 = 3064086531764659 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r185) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r185) hidx]
  decide +kernel

private def r186 : FourthWireRow := ⟨![15360, 14336, 14080, 13568], ![15616, 14848, 14336, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q186 : packedRowUnitsInt r186 = 3001354119035347 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r186) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r186) hidx]
  decide +kernel

private def r187 : FourthWireRow := ⟨![15360, 14336, 14080, 13696], ![15616, 14848, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q187 : packedRowUnitsInt r187 = 2863353741150400 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r187) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r187) hidx]
  decide +kernel

private def r188 : FourthWireRow := ⟨![15360, 14336, 14080, 13824], ![15616, 14592, 14336, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q188 : packedRowUnitsInt r188 = 3120661746859918 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r188) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r188) hidx]
  decide +kernel

private def r189 : FourthWireRow := ⟨![15360, 14592, 13184, 13056], ![15616, 14848, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q189 : packedRowUnitsInt r189 = 920164711358920 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r189) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r189) hidx]
  decide +kernel

private def r190 : FourthWireRow := ⟨![15360, 14592, 13312, 12928], ![15616, 14848, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q190 : packedRowUnitsInt r190 = 1185147474626483 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r190) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r190) hidx]
  decide +kernel

private def r191 : FourthWireRow := ⟨![15360, 14592, 13312, 13056], ![15616, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q191 : packedRowUnitsInt r191 = 3400963805968895 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r191) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r191) hidx]
  decide +kernel

private def archivedRows : List FourthWireRow := [r128, r129, r130, r131, r132, r133, r134, r135, r136, r137, r138, r139, r140, r141, r142, r143, r144, r145, r146, r147, r148, r149, r150, r151, r152, r153, r154, r155, r156, r157, r158, r159, r160, r161, r162, r163, r164, r165, r166, r167, r168, r169, r170, r171, r172, r173, r174, r175, r176, r177, r178, r179, r180, r181, r182, r183, r184, r185, r186, r187, r188, r189, r190, r191]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 128 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 128).take 64 := by
  have h := decode_archiveBlock 128 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_128_192 :
    (((originalFourthWireRows.drop 128).take 64).map packedRowUnitsInt).sum = 131544566532469899 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q128, q129, q130, q131, q132, q133, q134, q135, q136, q137, q138, q139, q140, q141, q142, q143, q144, q145, q146, q147, q148, q149, q150, q151, q152, q153, q154, q155, q156, q157, q158, q159, q160, q161, q162, q163, q164, q165, q166, q167, q168, q169, q170, q171, q172, q173, q174, q175, q176, q177, q178, q179, q180, q181, q182, q183, q184, q185, q186, q187, q188, q189, q190, q191]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
