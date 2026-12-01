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
  (5471, 152790519897260976333341), (5595, 144697517674676364431362), (5690, 138730795805009805825825), (5718, 137009975503862951633312),
  (5795, 132364831017484423781903), (5829, 130353879611644494836628), (5841, 129649939425307282135449), (5864, 128309137043176899225542),
  (5913, 125489251692169240901861), (5963, 122662617625407955625600), (5967, 122438683163965930861679), (5971, 122215072383531459449467),
  (6019, 119556863901828812951983), (6067, 116944619936531709700910), (6077, 116406133383934199435606), (6106, 114855611443560079995205),
  (6130, 113584822786051096827897), (6140, 113058623998307694425069), (6183, 110817915224287968593273), (6184, 110766227403728348138317),
  (6202, 109839106367829493993293), (6222, 108816190866737590649029), (6247, 107548173332373903654546), (6298, 104997722958941485865387),
  (6302, 104799733883962172766482), (6310, 104404643720125425159722), (6322, 103814223780915683873068), (6371, 101430766353988992800665),
  (6376, 101190019416160953232694), (6386, 100709886253228461627366), (6420, 99090946604319302845871), (6447, 97820103592068067239034),
  (6460, 97212854474546988294236), (6479, 96330732056065342864391), (6481, 96238248685573136373431), (6491, 95776890762102311972238),
  (6538, 93632028993026903675543), (6558, 92731008574683209443248), (6570, 92193722612998922220230), (6597, 90993904337396394667801),
  (6637, 89239336913927664513395), (6647, 88804946941084135623777), (6652, 88588386737911160444001), (6696, 86700813101519538807149),
  (6725, 85474439939019837923654), (6735, 85054792111353309497831), (6739, 84887396434436478198585), (6745, 84636798632991286016675),
  (6776, 83351486779283067766485), (6797, 82489738131919107353754), (6830, 81150056340230237663358), (6847, 80466789646872013537984),
  (6855, 80146861505056967451972), (6877, 79272348205308730758991), (6912, 77896977204504847539986), (6932, 77119761271137089259932),
  (6938, 76887825454473936919718), (6958, 76118786817599062660926), (6965, 75851102390495964523132), (6968, 75736614680239428563226),
  (6988, 74976945135326342134263), (6990, 74901320076711860870031), (6991, 74863530813634185267649), (7018, 73849069115287127254961),
  (7024, 73625160560777438330898), (7038, 73104858731108068633006), (7066, 72073255125151473409554), (7088, 71271083080177915809013),
  (7098, 70908883252950969519986), (7103, 70728349678682776329253), (7109, 70512206899195701400223), (7123, 70009980017125863757228),
  (7128, 69831326419333451992682), (7129, 69795640665857364737422), (7138, 69475142537271139221492), (7153, 68943668023206861935192),
  (7158, 68767255012710251542013), (7163, 68591213811875657079223), (7164, 68556050148253852459075), (7184, 67855890530303888325343),
  (7203, 67196214137101037715268), (7204, 67161641618946827384329), (7209, 66988999510434095158999), (7218, 66679168595093313734098),
  (7224, 66473274190907742170774), (7229, 66302097908267177412341), (7234, 66131286950244490915262), (7237, 66028975543460359846125),
  (7248, 65654955955597247906336), (7249, 65621041513951198827982), (7257, 65350249152958844288686), (7265, 65080385575711845605587),
  (7275, 64744359415889649441483), (7285, 64409778050524584562825), (7291, 64209721252434710094962), (7299, 63943784623060438611113),
  (7302, 63844295469721084139646), (7305, 63744935485689435360389), (7309, 63612656272225719710375), (7310, 63579622296275026953498),
  (7315, 63414667204778638892737), (7319, 63282960666236144533052), (7329, 62954694285000611816882), (7343, 62497515769206570466339),
  (7351, 62237521839502457826356), (7353, 62172665229921171982929), (7356, 62075486607062790709996), (7362, 61881511666714978736013),
  (7363, 61849232027582840826139), (7369, 61655850982746882631816), (7373, 61527212689293883275776), (7392, 60919258750363951303281),
  (7404, 60537900501813492395643), (7412, 60284781823383633677075), (7417, 60127036785099266693097), (7424, 59906779658768948975450),
  (7426, 59843974463954174074608), (7435, 59562039846786747151147), (7440, 59405895871652457633926), (7443, 59312376010626826967639),
  (7447, 59187876951056254263375), (7457, 58877598403690354686830), (7460, 58784784430557745395110), (7461, 58753874058424239757673),
  (7473, 58384025331059949303621), (7476, 58291873055269839984067), (7480, 58169195887286452745098), (7483, 58077332293917839338476),
  (7493, 57772012262791423678867), (7496, 57680683490336524153662), (7510, 57256109815591354176412), (7513, 57165477876849149389993),
  (7517, 57044826099437054155584), (7523, 56864256876399508051369), (7527, 56744149381225611869234), (7531, 56624259229039843833653),
  (7532, 56594320626104059551803), (7536, 56474701855975817075050), (7537, 56444831057388640896313), (7549, 56087437512439347902990),
  (7558, 55820669510874513766378), (7559, 55791096076175220632647), (7562, 55702456632320273884014), (7568, 55525541321917840170125),
  (7576, 55290407293187251428526), (7579, 55202453609411716284545), (7597, 54677263639440557890285), (7599, 54619176652265464988488),
  (7604, 54474192735189224838793), (7607, 54387362405098883155438), (7610, 54300651983798552645706), (7616, 54127590520034786501097),
  (7619, 54041239304000650698428), (7620, 54012482138855463217389), (7640, 53440123674342512784513), (7647, 53241048569764804757032),
  (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7680, 52311242306580915984101), (7686, 52143721558983999611557),
  (7701, 51726977015654611068931), (7711, 51450776066706150730046), (7712, 51423227487504155493032), (7726, 51038909948399361751129),
  (7730, 50929571394201299217418), (7732, 50874979735602218336186), (7741, 50629956856906271433289), (7742, 50602796635195829411361),
  (7751, 50358934641606326465076), (7754, 50277879070274735391099), (7762, 50062296499799881521123), (7773, 49767211455059779468098),
  (7783, 49500296614660561959590), (7795, 49181684330091386925237), (7799, 49075888000966833232493), (7807, 48864905822711573043237),
  (7811, 48759719584854854929259), (7815, 48654736322412227687213), (7824, 48419265107388308395743), (7827, 48341002450844221662595),
  (7834, 48158831761002607994814), (7837, 48080947916171009380618), (7844, 47899660066916632016585), (7848, 47796343978575675301348),
  (7855, 47616024825988863195437), (7858, 47538933551810014977503), (7865, 47359492832041765839450), (7875, 47104213204694912151826),
  (7885, 46850182966667439633563), (7900, 46471473723391429888348), (7906, 46320773034355658909927), (7911, 46195530212923857723095),
  (7926, 45821658394030207618790), (7931, 45697652113280500970142), (7942, 45425922713422705253308), (7947, 45302901449567874076544),
  (7973, 44668132367081759569934), (7988, 44305676265518691679879), (8004, 43922072732869923304502), (8010, 43779021798635150179066),
  (8012, 43731434987709540091343), (8014, 43683896555596968276980), (8029, 43328898086404247721831), (8067, 42441677373368872587721),
  (8109, 41481116250597534503981), (8111, 41435897028535790985935), (8112, 41413305142961038358063), (8131, 40986300681220689080588),
  (8151, 40541408632440187575255), (8152, 40519287122625172367631) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r256 : FourthWireRow := ⟨![15616, 14080, 13312, 13184], ![15872, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q256 : packedRowUnitsInt r256 = 2098276880776671 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r256) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r256) hidx]
  decide +kernel

private def r257 : FourthWireRow := ⟨![15616, 14080, 13568, 12800], ![15872, 14336, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q257 : packedRowUnitsInt r257 = 861320972757118 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r257) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r257) hidx]
  decide +kernel

private def r258 : FourthWireRow := ⟨![15616, 14080, 13568, 12928], ![15872, 14336, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q258 : packedRowUnitsInt r258 = 869716759147168 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r258) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r258) hidx]
  decide +kernel

private def r259 : FourthWireRow := ⟨![15616, 14080, 13568, 13056], ![15872, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q259 : packedRowUnitsInt r259 = 3827050353418301 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r259) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r259) hidx]
  decide +kernel

private def r260 : FourthWireRow := ⟨![15616, 14080, 13568, 13312], ![15872, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q260 : packedRowUnitsInt r260 = 2312655017654146 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r260) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r260) hidx]
  decide +kernel

private def r261 : FourthWireRow := ⟨![15616, 14080, 13568, 13440], ![15872, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q261 : packedRowUnitsInt r261 = 2460843668148540 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r261) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r261) hidx]
  decide +kernel

private def r262 : FourthWireRow := ⟨![15616, 14080, 13824, 12800], ![15872, 14336, 14080, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q262 : packedRowUnitsInt r262 = 733997583349761 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r262) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r262) hidx]
  decide +kernel

private def r263 : FourthWireRow := ⟨![15616, 14080, 13824, 12928], ![15872, 14336, 14080, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q263 : packedRowUnitsInt r263 = 707808796588804 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r263) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r263) hidx]
  decide +kernel

private def r264 : FourthWireRow := ⟨![15616, 14080, 13824, 13056], ![15872, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q264 : packedRowUnitsInt r264 = 3773483080642834 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r264) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r264) hidx]
  decide +kernel

private def r265 : FourthWireRow := ⟨![15616, 14336, 13184, 13056], ![15872, 14592, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q265 : packedRowUnitsInt r265 = 570056302108610 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r265) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r265) hidx]
  decide +kernel

private def r266 : FourthWireRow := ⟨![15616, 14336, 13312, 12800], ![15872, 14592, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q266 : packedRowUnitsInt r266 = 1702176975848492 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r266) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r266) hidx]
  decide +kernel

private def r267 : FourthWireRow := ⟨![15616, 14336, 13312, 12928], ![15872, 14592, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q267 : packedRowUnitsInt r267 = 1001682602372819 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r267) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r267) hidx]
  decide +kernel

private def r268 : FourthWireRow := ⟨![15616, 14336, 13312, 13056], ![15872, 14592, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q268 : packedRowUnitsInt r268 = 3561397042676847 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r268) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r268) hidx]
  decide +kernel

private def r269 : FourthWireRow := ⟨![15616, 14336, 13312, 13184], ![15872, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q269 : packedRowUnitsInt r269 = 3836427352647571 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r269) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r269) hidx]
  decide +kernel

private def r270 : FourthWireRow := ⟨![15616, 14336, 13568, 12928], ![15872, 14592, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q270 : packedRowUnitsInt r270 = 843983134316590 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r270) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r270) hidx]
  decide +kernel

private def r271 : FourthWireRow := ⟨![15616, 14336, 13824, 12800], ![15872, 14592, 14080, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q271 : packedRowUnitsInt r271 = 669874029104770 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r271) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r271) hidx]
  decide +kernel

private def r272 : FourthWireRow := ⟨![15616, 14336, 13824, 12928], ![15872, 14592, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q272 : packedRowUnitsInt r272 = 1635269164441157 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r272) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r272) hidx]
  decide +kernel

private def r273 : FourthWireRow := ⟨![15616, 14336, 13824, 13056], ![15872, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q273 : packedRowUnitsInt r273 = 3333904412808190 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r273) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r273) hidx]
  decide +kernel

private def r274 : FourthWireRow := ⟨![15616, 14336, 13824, 13312], ![15872, 14848, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q274 : packedRowUnitsInt r274 = 3357143150319849 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r274) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r274) hidx]
  decide +kernel

private def r275 : FourthWireRow := ⟨![15616, 14336, 13824, 13440], ![15872, 14848, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q275 : packedRowUnitsInt r275 = 3419459770990942 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r275) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r275) hidx]
  decide +kernel

private def r276 : FourthWireRow := ⟨![15616, 14336, 13824, 13568], ![15872, 14848, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q276 : packedRowUnitsInt r276 = 3425141812248783 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r276) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r276) hidx]
  decide +kernel

private def r277 : FourthWireRow := ⟨![15616, 14336, 13824, 13696], ![15872, 14848, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q277 : packedRowUnitsInt r277 = 3362830455357085 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r277) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r277) hidx]
  decide +kernel

private def r278 : FourthWireRow := ⟨![15616, 14336, 14080, 12544], ![15872, 14848, 14336, 12672], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q278 : packedRowUnitsInt r278 = 999186242414003 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r278) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r278) hidx]
  decide +kernel

private def r279 : FourthWireRow := ⟨![15616, 14336, 14080, 12672], ![15872, 14848, 14336, 12736], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q279 : packedRowUnitsInt r279 = 497941942085229 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r279) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r279) hidx]
  decide +kernel

private def r280 : FourthWireRow := ⟨![15616, 14336, 14080, 12736], ![15872, 14848, 14336, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q280 : packedRowUnitsInt r280 = 474671533976990 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r280) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r280) hidx]
  decide +kernel

private def r281 : FourthWireRow := ⟨![15616, 14336, 14080, 12800], ![15872, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q281 : packedRowUnitsInt r281 = 4920370127636995 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r281) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r281) hidx]
  decide +kernel

private def r282 : FourthWireRow := ⟨![15616, 14336, 14080, 13312], ![15872, 14848, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q282 : packedRowUnitsInt r282 = 2889532605209359 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r282) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r282) hidx]
  decide +kernel

private def r283 : FourthWireRow := ⟨![15616, 14336, 14080, 13440], ![15872, 14848, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q283 : packedRowUnitsInt r283 = 2858621409905034 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r283) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r283) hidx]
  decide +kernel

private def r284 : FourthWireRow := ⟨![15616, 14336, 14080, 13568], ![15872, 14848, 14336, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q284 : packedRowUnitsInt r284 = 2759637042851676 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r284) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r284) hidx]
  decide +kernel

private def r285 : FourthWireRow := ⟨![15616, 14336, 14080, 13696], ![15872, 14848, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q285 : packedRowUnitsInt r285 = 2581897084395758 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r285) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r285) hidx]
  decide +kernel

private def r286 : FourthWireRow := ⟨![15616, 14336, 14080, 13824], ![15872, 14592, 14336, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q286 : packedRowUnitsInt r286 = 2800820113952805 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r286) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r286) hidx]
  decide +kernel

private def r287 : FourthWireRow := ⟨![15616, 14592, 13184, 12800], ![15872, 14848, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q287 : packedRowUnitsInt r287 = 1008770141923634 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r287) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r287) hidx]
  decide +kernel

private def r288 : FourthWireRow := ⟨![15616, 14592, 13184, 13056], ![15872, 14848, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q288 : packedRowUnitsInt r288 = 946809694947931 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r288) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r288) hidx]
  decide +kernel

private def r289 : FourthWireRow := ⟨![15616, 14592, 13312, 12800], ![15872, 14848, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q289 : packedRowUnitsInt r289 = 942310285259958 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r289) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r289) hidx]
  decide +kernel

private def r290 : FourthWireRow := ⟨![15616, 14592, 13312, 12928], ![15872, 14848, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q290 : packedRowUnitsInt r290 = 964041076350455 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r290) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r290) hidx]
  decide +kernel

private def r291 : FourthWireRow := ⟨![15616, 14592, 13312, 13056], ![15872, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q291 : packedRowUnitsInt r291 = 3235390242731559 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r291) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r291) hidx]
  decide +kernel

private def r292 : FourthWireRow := ⟨![15616, 14592, 13312, 13184], ![15872, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q292 : packedRowUnitsInt r292 = 3435979177886192 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r292) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r292) hidx]
  decide +kernel

private def r293 : FourthWireRow := ⟨![15616, 14592, 13568, 12800], ![15872, 14848, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q293 : packedRowUnitsInt r293 = 788025701962108 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r293) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r293) hidx]
  decide +kernel

private def r294 : FourthWireRow := ⟨![15616, 14592, 13568, 12928], ![15872, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q294 : packedRowUnitsInt r294 = 1544193920220100 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r294) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r294) hidx]
  decide +kernel

private def r295 : FourthWireRow := ⟨![15616, 14592, 13824, 12800], ![15872, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q295 : packedRowUnitsInt r295 = 2427562360961501 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r295) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r295) hidx]
  decide +kernel

private def r296 : FourthWireRow := ⟨![15616, 14592, 13824, 12928], ![15872, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q296 : packedRowUnitsInt r296 = 2561442693891497 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r296) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r296) hidx]
  decide +kernel

private def r297 : FourthWireRow := ⟨![15616, 14592, 13824, 13056], ![15872, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q297 : packedRowUnitsInt r297 = 2665274649212205 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r297) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r297) hidx]
  decide +kernel

private def r298 : FourthWireRow := ⟨![15616, 14592, 13824, 13184], ![15872, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q298 : packedRowUnitsInt r298 = 2729371268854390 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r298) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r298) hidx]
  decide +kernel

private def r299 : FourthWireRow := ⟨![15616, 14592, 14336, 13312], ![15872, 14848, 14592, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q299 : packedRowUnitsInt r299 = 1756316372640309 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r299) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r299) hidx]
  decide +kernel

private def r300 : FourthWireRow := ⟨![15616, 14848, 13056, 12800], ![15872, 15360, 13312, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q300 : packedRowUnitsInt r300 = 1954896144602915 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r300) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r300) hidx]
  decide +kernel

private def r301 : FourthWireRow := ⟨![15616, 14848, 13056, 12928], ![15872, 15360, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q301 : packedRowUnitsInt r301 = 2028143654205139 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r301) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r301) hidx]
  decide +kernel

private def r302 : FourthWireRow := ⟨![15616, 14848, 13312, 12800], ![15872, 15104, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q302 : packedRowUnitsInt r302 = 892144397114618 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r302) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r302) hidx]
  decide +kernel

private def r303 : FourthWireRow := ⟨![15616, 14848, 13312, 12928], ![15872, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q303 : packedRowUnitsInt r303 = 2639863674143355 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r303) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r303) hidx]
  decide +kernel

private def r304 : FourthWireRow := ⟨![15616, 14848, 13312, 13056], ![15872, 15104, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q304 : packedRowUnitsInt r304 = 2783942985486510 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r304) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r304) hidx]
  decide +kernel

private def r305 : FourthWireRow := ⟨![15616, 14848, 13312, 13184], ![15872, 15104, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q305 : packedRowUnitsInt r305 = 2897026885778488 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r305) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r305) hidx]
  decide +kernel

private def r306 : FourthWireRow := ⟨![15616, 14848, 13568, 12800], ![15872, 15104, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q306 : packedRowUnitsInt r306 = 1257698266904566 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r306) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r306) hidx]
  decide +kernel

private def r307 : FourthWireRow := ⟨![15616, 14848, 13824, 12544], ![15872, 15104, 14080, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q307 : packedRowUnitsInt r307 = 1069161479463794 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r307) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r307) hidx]
  decide +kernel

private def r308 : FourthWireRow := ⟨![15616, 14848, 13824, 12800], ![15872, 15104, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q308 : packedRowUnitsInt r308 = 3766185804174614 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r308) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r308) hidx]
  decide +kernel

private def r309 : FourthWireRow := ⟨![15616, 14848, 13824, 13056], ![15872, 15104, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q309 : packedRowUnitsInt r309 = 3814752446740400 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r309) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r309) hidx]
  decide +kernel

private def r310 : FourthWireRow := ⟨![15616, 14848, 13824, 13312], ![15872, 15104, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q310 : packedRowUnitsInt r310 = 2125662914327334 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r310) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r310) hidx]
  decide +kernel

private def r311 : FourthWireRow := ⟨![15616, 14848, 13824, 13568], ![15872, 14976, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q311 : packedRowUnitsInt r311 = 1033860576974862 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r311) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r311) hidx]
  decide +kernel

private def r312 : FourthWireRow := ⟨![15616, 14848, 14080, 12544], ![15872, 15104, 14208, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q312 : packedRowUnitsInt r312 = 430411438814039 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r312) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r312) hidx]
  decide +kernel

private def r313 : FourthWireRow := ⟨![15616, 14848, 14336, 12544], ![15872, 15360, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q313 : packedRowUnitsInt r313 = 2409634215325119 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r313) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r313) hidx]
  decide +kernel

private def r314 : FourthWireRow := ⟨![15616, 14848, 14336, 12800], ![15872, 15104, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q314 : packedRowUnitsInt r314 = 1463794592353478 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r314) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r314) hidx]
  decide +kernel

private def r315 : FourthWireRow := ⟨![15616, 14848, 14592, 12544], ![15872, 15104, 14848, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q315 : packedRowUnitsInt r315 = 1189578460449896 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r315) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r315) hidx]
  decide +kernel

private def r316 : FourthWireRow := ⟨![15616, 15104, 13312, 12800], ![15872, 15360, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q316 : packedRowUnitsInt r316 = 2110590418843492 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r316) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r316) hidx]
  decide +kernel

private def r317 : FourthWireRow := ⟨![15616, 15104, 13312, 12928], ![15872, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q317 : packedRowUnitsInt r317 = 2202481548070579 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r317) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r317) hidx]
  decide +kernel

private def r318 : FourthWireRow := ⟨![15616, 15104, 13312, 13056], ![15872, 15360, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q318 : packedRowUnitsInt r318 = 4214451356597012 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r318) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r318) hidx]
  decide +kernel

private def r319 : FourthWireRow := ⟨![15616, 15104, 13824, 12544], ![15872, 15360, 14080, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q319 : packedRowUnitsInt r319 = 967681029262477 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r319) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r319) hidx]
  decide +kernel

private def archivedRows : List FourthWireRow := [r256, r257, r258, r259, r260, r261, r262, r263, r264, r265, r266, r267, r268, r269, r270, r271, r272, r273, r274, r275, r276, r277, r278, r279, r280, r281, r282, r283, r284, r285, r286, r287, r288, r289, r290, r291, r292, r293, r294, r295, r296, r297, r298, r299, r300, r301, r302, r303, r304, r305, r306, r307, r308, r309, r310, r311, r312, r313, r314, r315, r316, r317, r318, r319]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 256 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 256).take 64 := by
  have h := decode_archiveBlock 256 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_256_320 :
    (((originalFourthWireRows.drop 256).take 64).map packedRowUnitsInt).sum = 135404627296627423 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q256, q257, q258, q259, q260, q261, q262, q263, q264, q265, q266, q267, q268, q269, q270, q271, q272, q273, q274, q275, q276, q277, q278, q279, q280, q281, q282, q283, q284, q285, q286, q287, q288, q289, q290, q291, q292, q293, q294, q295, q296, q297, q298, q299, q300, q301, q302, q303, q304, q305, q306, q307, q308, q309, q310, q311, q312, q313, q314, q315, q316, q317, q318, q319]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
