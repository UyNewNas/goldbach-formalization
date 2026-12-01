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
  (5424, 155950499926921750178490), (5538, 148374211365516992760611), (5651, 141156178781980084567554), (5747, 135245585380511838497237),
  (5765, 134159539271233320568512), (5824, 130648079923250396634681), (5905, 125946257408467450002814), (5971, 122215072383531459449467),
  (6020, 119501975382767921392876), (6048, 117973174700939894656225), (6063, 117160565721512819552900), (6144, 112848685607236742176147),
  (6198, 110044600213300396096938), (6216, 109122269878684977794000), (6221, 108867156755215687350406), (6227, 108561644830719377559257),
  (6260, 106893446816998060380418), (6276, 106091969578597692216001), (6305, 104651436409736932906730), (6318, 104010735466538390738260),
  (6383, 100853735901415444751183), (6388, 100614077012476744816718), (6408, 99659959036689539509788), (6412, 99470000630981571551570),
  (6430, 98618743703295508878037), (6460, 97212854474546988294236), (6473, 96608606399229101124654), (6492, 95730851929164495510878),
  (6505, 95133948013601557477488), (6509, 94950882483966572289985), (6520, 94448897898389858262594), (6525, 94221422784894745665150),
  (6538, 93632028993026903675543), (6578, 91836913162146162138099), (6588, 91392451184638328376680), (6617, 90113210369563064564571),
  (6637, 89239336913927664513395), (6642, 89021930151980487602968), (6656, 88415442776377413124320), (6685, 87169659518569668324393),
  (6717, 85811352173798663643696), (6735, 85054792111353309497831), (6744, 84678523655343056626574), (6755, 84220455288903951874578),
  (6769, 83640338835595384608532), (6775, 83392702210841345781235), (6798, 82448881913513763458595), (6844, 80587027891833233997385),
  (6847, 80466789646872013537984), (6853, 80226747180393000751294), (6893, 78641192045597821690482), (6900, 78366341583283314353311),
  (6907, 78092268502805719963493), (6938, 76887825454473936919718), (6964, 75889296169822486350453), (6978, 75356002090849399575283),
  (6988, 74976945135326342134263), (6995, 74712528778707845197633), (6998, 74599439911877068631356), (7001, 74486490350791724777758),
  (7011, 74110996566015768574956), (7018, 73849069115287127254961), (7028, 73476195799677258128703), (7048, 72735054068619437289210),
  (7050, 72661276687693996043762), (7076, 71707720867961876014997), (7088, 71271083080177915809013), (7098, 70908883252950969519986),
  (7108, 70548193036952954270898), (7116, 70260725258635405871262), (7128, 69831326419333451992682), (7133, 69653047414618225058079),
  (7148, 69120453305466132958851), (7153, 68943668023206861935192), (7159, 68732017042544954873010), (7168, 68415543959319955961856),
  (7179, 68030375160528878501715), (7181, 67960536948925311879080), (7184, 67855890530303888325343), (7194, 67508029067001957962533),
  (7209, 66988999510434095158999), (7220, 66610478554492326746658), (7221, 66576155504328138589428), (7234, 66131286950244490915262),
  (7247, 65688884941770007399400), (7249, 65621041513951198827982), (7250, 65587141613240041390348), (7265, 65080385575711845605587),
  (7269, 64945801508337347732020), (7271, 64878596304917513978535), (7278, 64643833464922220904476), (7281, 64543437449235753285804),
  (7289, 64276349249667596731801), (7291, 64209721252434710094962), (7295, 64076637922513642102790), (7299, 63943784623060438611113),
  (7305, 63744935485689435360389), (7308, 63645704575615924064889), (7309, 63612656272225719710375), (7312, 63513597312593430665641),
  (7322, 63184330843147664169017), (7331, 62889212206716409112701), (7332, 62856492544535517132589), (7340, 62595247832208747880977),
  (7346, 62399911579976517695454), (7354, 62140258186910921862306), (7366, 61752477928109704724716), (7369, 61655850982746882631816),
  (7373, 61527212689293883275776), (7384, 61174620298236145278738), (7389, 61014913947361165481425), (7394, 60855558817346974350113),
  (7399, 60696554478507757746304), (7404, 60537900501813492395643), (7409, 60379596458888708607433), (7412, 60284781823383633677075),
  (7430, 59718531114297150235107), (7432, 59655892905064274108570), (7438, 59468311813752223117482), (7444, 59281230457308464092178),
  (7445, 59250098765195325906113), (7455, 58939543466738065480215), (7468, 58537887772773318155930), (7473, 58384025331059949303621),
  (7476, 58291873055269839984067), (7480, 58169195887286452745098), (7483, 58077332293917839338476), (7490, 57863464305302219945652),
  (7496, 57680683490336524153662), (7499, 57589477897990208869964), (7506, 57377143378290550278734), (7517, 57044826099437054155584),
  (7527, 56744149381225611869234), (7533, 56564395590622528144973), (7537, 56444831057388640896313), (7542, 56295680263670472631622),
  (7545, 56206352228524875193271), (7550, 56057742620622622711751), (7554, 55939098103882874447142), (7558, 55820669510874513766378),
  (7560, 55761536120360587396745), (7570, 55466677182727571725867), (7574, 55349110194395929014380), (7576, 55290407293187251428526),
  (7578, 55231758085931294989111), (7599, 54619176652265464988488), (7604, 54474192735189224838793), (7607, 54387362405098883155438),
  (7619, 54041239304000650698428), (7621, 53983738255129240704535), (7629, 53754264931760655331926), (7630, 53725640436604251436971),
  (7640, 53440123674342512784513), (7641, 53411644746798506007035), (7650, 53155928658973115912062), (7658, 52929522164789016430461),
  (7670, 52591491144335931923578), (7680, 52311242306580915984101), (7701, 51726977015654611068931), (7721, 51175874466778478786369),
  (7731, 50902269099279951471017), (7733, 50847703300065893202379), (7742, 50602796635195829411361), (7752, 50331903252565678809162),
  (7760, 50116115067874877974654), (7775, 49713726171009053092788), (7783, 49500296614660561959590), (7793, 49234658889800339204289),
  (7803, 48970295229999680054572), (7807, 48864905822711573043237), (7813, 48707202593823871893377), (7824, 48419265107388308395743),
  (7831, 48236829154480371496233), (7833, 48184818271633134565297), (7834, 48158831761002607994814), (7843, 47925520547675255976909),
  (7853, 47667481771390865357331), (7858, 47538933551810014977503), (7862, 47436320796036393483026), (7865, 47359492832041765839450),
  (7874, 47129684895853990840218), (7875, 47104213204694912151826), (7906, 46320773034355658909927), (7926, 45821658394030207618790),
  (7929, 45747217618788244158408), (7934, 45623396313497479469017), (7936, 45573954051860253193747), (7942, 45425922713422705253308),
  (7947, 45302901449567874076544), (7967, 44813883285203232394749), (7984, 44402063228271873813924), (7988, 44305676265518691679879),
  (8029, 43328898086404247721831), (8032, 43258223949315919449756), (8049, 42859781342042263570866), (8059, 42627022827775076669007),
  (8070, 42372369897170687131445), (8080, 42142120031891252229620), (8083, 42073277297352471038654), (8090, 41913060411211089006994),
  (8109, 41481116250597534503981), (8111, 41435897028535790985935), (8132, 40963944535104397065069), (8152, 40519287122625172367631),
  (8172, 40079310909424405497739), (8173, 40057434587430905733557), (8182, 39861071413546351840813) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r320 : FourthWireRow := ⟨![15616, 15104, 13824, 12800], ![15872, 15360, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q320 : packedRowUnitsInt r320 = 2790507762596249 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r320) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r320) hidx]
  decide +kernel

private def r321 : FourthWireRow := ⟨![15616, 15104, 13824, 13056], ![15872, 15360, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q321 : packedRowUnitsInt r321 = 1552810384658530 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r321) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r321) hidx]
  decide +kernel

private def r322 : FourthWireRow := ⟨![15616, 15104, 14080, 12544], ![15872, 15360, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q322 : packedRowUnitsInt r322 = 1340024742278072 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r322) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r322) hidx]
  decide +kernel

private def r323 : FourthWireRow := ⟨![15744, 13824, 13312, 13184], ![15872, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q323 : packedRowUnitsInt r323 = 1058361841786665 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r323) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r323) hidx]
  decide +kernel

private def r324 : FourthWireRow := ⟨![15872, 13568, 13312, 12800], ![16128, 13824, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q324 : packedRowUnitsInt r324 = 1772651334746046 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r324) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r324) hidx]
  decide +kernel

private def r325 : FourthWireRow := ⟨![15872, 13824, 13184, 12800], ![16128, 14080, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q325 : packedRowUnitsInt r325 = 727507732001220 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r325) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r325) hidx]
  decide +kernel

private def r326 : FourthWireRow := ⟨![15872, 13824, 13184, 13056], ![16128, 14080, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q326 : packedRowUnitsInt r326 = 393808303231741 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r326) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r326) hidx]
  decide +kernel

private def r327 : FourthWireRow := ⟨![15872, 13824, 13312, 12800], ![16128, 14080, 13568, 13312], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q327 : packedRowUnitsInt r327 = 2319655505626119 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r327) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r327) hidx]
  decide +kernel

private def r328 : FourthWireRow := ⟨![15872, 13824, 13568, 12800], ![16128, 14080, 13824, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q328 : packedRowUnitsInt r328 = 1229435820324479 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r328) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r328) hidx]
  decide +kernel

private def r329 : FourthWireRow := ⟨![15872, 13824, 13568, 13056], ![16128, 14080, 13824, 13120], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q329 : packedRowUnitsInt r329 = 318707146207483 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r329) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r329) hidx]
  decide +kernel

private def r330 : FourthWireRow := ⟨![15872, 13824, 13568, 13120], ![16128, 14080, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q330 : packedRowUnitsInt r330 = 1128946113386705 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r330) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r330) hidx]
  decide +kernel

private def r331 : FourthWireRow := ⟨![15872, 13824, 13568, 13184], ![16128, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q331 : packedRowUnitsInt r331 = 2313988052045744 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r331) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r331) hidx]
  decide +kernel

private def r332 : FourthWireRow := ⟨![15872, 13824, 13568, 13312], ![16384, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q332 : packedRowUnitsInt r332 = 4838171318690763 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r332) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r332) hidx]
  decide +kernel

private def r333 : FourthWireRow := ⟨![15872, 13824, 13568, 13440], ![16128, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q333 : packedRowUnitsInt r333 = 2686319823002521 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r333) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r333) hidx]
  decide +kernel

private def r334 : FourthWireRow := ⟨![15872, 14080, 13184, 12800], ![16128, 14336, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q334 : packedRowUnitsInt r334 = 837869214280710 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r334) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r334) hidx]
  decide +kernel

private def r335 : FourthWireRow := ⟨![15872, 14080, 13184, 13056], ![16128, 14336, 13312, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q335 : packedRowUnitsInt r335 = 459449419589536 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r335) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r335) hidx]
  decide +kernel

private def r336 : FourthWireRow := ⟨![15872, 14080, 13312, 12800], ![16128, 14336, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q336 : packedRowUnitsInt r336 = 1478740983254787 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r336) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r336) hidx]
  decide +kernel

private def r337 : FourthWireRow := ⟨![15872, 14080, 13312, 13056], ![16128, 14336, 13568, 13120], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q337 : packedRowUnitsInt r337 = 407202227672228 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r337) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r337) hidx]
  decide +kernel

private def r338 : FourthWireRow := ⟨![15872, 14080, 13312, 13120], ![16128, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q338 : packedRowUnitsInt r338 = 1096339989500464 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r338) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r338) hidx]
  decide +kernel

private def r339 : FourthWireRow := ⟨![15872, 14080, 13312, 13184], ![16128, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q339 : packedRowUnitsInt r339 = 2244455977386368 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r339) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r339) hidx]
  decide +kernel

private def r340 : FourthWireRow := ⟨![15872, 14080, 13568, 12800], ![16128, 14336, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q340 : packedRowUnitsInt r340 = 649049422705807 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r340) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r340) hidx]
  decide +kernel

private def r341 : FourthWireRow := ⟨![15872, 14080, 13568, 12928], ![16128, 14336, 13824, 12992], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q341 : packedRowUnitsInt r341 = 324306772946981 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r341) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r341) hidx]
  decide +kernel

private def r342 : FourthWireRow := ⟨![15872, 14080, 13568, 12992], ![16128, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q342 : packedRowUnitsInt r342 = 988743916610745 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r342) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r342) hidx]
  decide +kernel

private def r343 : FourthWireRow := ⟨![15872, 14080, 13568, 13056], ![16128, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q343 : packedRowUnitsInt r343 = 3892799555320862 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r343) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r343) hidx]
  decide +kernel

private def r344 : FourthWireRow := ⟨![15872, 14080, 13568, 13312], ![16384, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q344 : packedRowUnitsInt r344 = 4503961505566522 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r344) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r344) hidx]
  decide +kernel

private def r345 : FourthWireRow := ⟨![15872, 14080, 13568, 13440], ![16384, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q345 : packedRowUnitsInt r345 = 4767726993777371 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r345) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r345) hidx]
  decide +kernel

private def r346 : FourthWireRow := ⟨![15872, 14080, 13824, 12800], ![16128, 14336, 14080, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q346 : packedRowUnitsInt r346 = 446702230036868 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r346) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r346) hidx]
  decide +kernel

private def r347 : FourthWireRow := ⟨![15872, 14080, 13824, 12928], ![16128, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q347 : packedRowUnitsInt r347 = 1786626382017145 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r347) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r347) hidx]
  decide +kernel

private def r348 : FourthWireRow := ⟨![15872, 14080, 13824, 13056], ![16128, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q348 : packedRowUnitsInt r348 = 3696238032557333 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r348) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r348) hidx]
  decide +kernel

private def r349 : FourthWireRow := ⟨![15872, 14080, 13824, 13312], ![16384, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q349 : packedRowUnitsInt r349 = 4190534424161920 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r349) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r349) hidx]
  decide +kernel

private def r350 : FourthWireRow := ⟨![15872, 14080, 13824, 13440], ![16384, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q350 : packedRowUnitsInt r350 = 4378998278219139 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r350) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r350) hidx]
  decide +kernel

private def r351 : FourthWireRow := ⟨![15872, 14080, 13824, 13568], ![16384, 14336, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q351 : packedRowUnitsInt r351 = 4522635840270851 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r351) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r351) hidx]
  decide +kernel

private def r352 : FourthWireRow := ⟨![15872, 14080, 13824, 13696], ![16384, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q352 : packedRowUnitsInt r352 = 4610810365556252 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r352) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r352) hidx]
  decide +kernel

private def r353 : FourthWireRow := ⟨![15872, 14336, 13056, 12800], ![16384, 14848, 13312, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q353 : packedRowUnitsInt r353 = 2865898325804042 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r353) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r353) hidx]
  decide +kernel

private def r354 : FourthWireRow := ⟨![15872, 14336, 13056, 12928], ![16128, 14848, 13312, 12992], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q354 : packedRowUnitsInt r354 = 913684722504282 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r354) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r354) hidx]
  decide +kernel

private def r355 : FourthWireRow := ⟨![15872, 14336, 13056, 12992], ![16128, 14848, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q355 : packedRowUnitsInt r355 = 916707261730364 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r355) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r355) hidx]
  decide +kernel

private def r356 : FourthWireRow := ⟨![15872, 14336, 13312, 12800], ![16128, 14592, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q356 : packedRowUnitsInt r356 = 763378369858685 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r356) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r356) hidx]
  decide +kernel

private def r357 : FourthWireRow := ⟨![15872, 14336, 13312, 12928], ![16128, 14592, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q357 : packedRowUnitsInt r357 = 751202681708668 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r357) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r357) hidx]
  decide +kernel

private def r358 : FourthWireRow := ⟨![15872, 14336, 13312, 13056], ![16128, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q358 : packedRowUnitsInt r358 = 3701188954408629 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r358) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r358) hidx]
  decide +kernel

private def r359 : FourthWireRow := ⟨![15872, 14336, 13568, 12800], ![16128, 14592, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q359 : packedRowUnitsInt r359 = 583860459739657 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r359) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r359) hidx]
  decide +kernel

private def r360 : FourthWireRow := ⟨![15872, 14336, 13568, 12928], ![16128, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q360 : packedRowUnitsInt r360 = 1695625523728217 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r360) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r360) hidx]
  decide +kernel

private def r361 : FourthWireRow := ⟨![15872, 14336, 13568, 13056], ![16128, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q361 : packedRowUnitsInt r361 = 3495298504321217 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r361) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r361) hidx]
  decide +kernel

private def r362 : FourthWireRow := ⟨![15872, 14336, 13568, 13312], ![16384, 14592, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q362 : packedRowUnitsInt r362 = 3939936807728925 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r362) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r362) hidx]
  decide +kernel

private def r363 : FourthWireRow := ⟨![15872, 14336, 13568, 13440], ![16384, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q363 : packedRowUnitsInt r363 = 4100654138188558 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r363) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r363) hidx]
  decide +kernel

private def r364 : FourthWireRow := ⟨![15872, 14336, 13824, 12544], ![16128, 14592, 14080, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q364 : packedRowUnitsInt r364 = 836316678516478 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r364) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r364) hidx]
  decide +kernel

private def r365 : FourthWireRow := ⟨![15872, 14336, 13824, 12800], ![16128, 14592, 14080, 12864], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q365 : packedRowUnitsInt r365 = 202315029075519 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r365) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r365) hidx]
  decide +kernel

private def r366 : FourthWireRow := ⟨![15872, 14336, 13824, 12864], ![16128, 14592, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q366 : packedRowUnitsInt r366 = 788602317052573 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r366) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r366) hidx]
  decide +kernel

private def r367 : FourthWireRow := ⟨![15872, 14336, 13824, 12928], ![16128, 14592, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q367 : packedRowUnitsInt r367 = 1597630781128747 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r367) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r367) hidx]
  decide +kernel

private def r368 : FourthWireRow := ⟨![15872, 14336, 13824, 13056], ![16128, 14592, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q368 : packedRowUnitsInt r368 = 3237260508181059 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r368) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r368) hidx]
  decide +kernel

private def r369 : FourthWireRow := ⟨![15872, 14336, 13824, 13312], ![16128, 14592, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q369 : packedRowUnitsInt r369 = 3313313267031800 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r369) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r369) hidx]
  decide +kernel

private def r370 : FourthWireRow := ⟨![15872, 14336, 13824, 13440], ![16128, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q370 : packedRowUnitsInt r370 = 3360209965659925 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r370) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r370) hidx]
  decide +kernel

private def r371 : FourthWireRow := ⟨![15872, 14336, 13824, 13568], ![16128, 14592, 14336, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q371 : packedRowUnitsInt r371 = 3346916493245961 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r371) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r371) hidx]
  decide +kernel

private def r372 : FourthWireRow := ⟨![15872, 14336, 13824, 13696], ![16128, 14592, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q372 : packedRowUnitsInt r372 = 3263908272610031 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r372) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r372) hidx]
  decide +kernel

private def r373 : FourthWireRow := ⟨![15872, 14336, 14080, 12800], ![16128, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q373 : packedRowUnitsInt r373 = 4763062544141830 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r373) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r373) hidx]
  decide +kernel

private def r374 : FourthWireRow := ⟨![15872, 14336, 14080, 13824], ![16128, 14592, 14336, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q374 : packedRowUnitsInt r374 = 2469721815954150 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r374) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r374) hidx]
  decide +kernel

private def r375 : FourthWireRow := ⟨![15872, 14592, 13312, 12800], ![16128, 14848, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q375 : packedRowUnitsInt r375 = 705359980919288 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r375) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r375) hidx]
  decide +kernel

private def r376 : FourthWireRow := ⟨![15872, 14592, 13312, 12928], ![16128, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q376 : packedRowUnitsInt r376 = 1608002872898199 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r376) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r376) hidx]
  decide +kernel

private def r377 : FourthWireRow := ⟨![15872, 14592, 13312, 13056], ![16128, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q377 : packedRowUnitsInt r377 = 3300377279025741 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r377) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r377) hidx]
  decide +kernel

private def r378 : FourthWireRow := ⟨![15872, 14592, 13568, 12800], ![16128, 14848, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q378 : packedRowUnitsInt r378 = 515189639910465 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r378) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r378) hidx]
  decide +kernel

private def r379 : FourthWireRow := ⟨![15872, 14592, 13568, 12928], ![16128, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q379 : packedRowUnitsInt r379 = 1505038386176702 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r379) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r379) hidx]
  decide +kernel

private def r380 : FourthWireRow := ⟨![15872, 14592, 13568, 13056], ![16128, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q380 : packedRowUnitsInt r380 = 3031760386625350 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r380) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r380) hidx]
  decide +kernel

private def r381 : FourthWireRow := ⟨![15872, 14592, 13568, 13312], ![16384, 14848, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q381 : packedRowUnitsInt r381 = 3290931722104899 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r381) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r381) hidx]
  decide +kernel

private def r382 : FourthWireRow := ⟨![15872, 14592, 13568, 13440], ![16384, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q382 : packedRowUnitsInt r382 = 3338031678300814 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r382) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r382) hidx]
  decide +kernel

private def r383 : FourthWireRow := ⟨![15872, 14592, 13824, 12800], ![16128, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q383 : packedRowUnitsInt r383 = 2347497552432318 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r383) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r383) hidx]
  decide +kernel

private def archivedRows : List FourthWireRow := [r320, r321, r322, r323, r324, r325, r326, r327, r328, r329, r330, r331, r332, r333, r334, r335, r336, r337, r338, r339, r340, r341, r342, r343, r344, r345, r346, r347, r348, r349, r350, r351, r352, r353, r354, r355, r356, r357, r358, r359, r360, r361, r362, r363, r364, r365, r366, r367, r368, r369, r370, r371, r372, r373, r374, r375, r376, r377, r378, r379, r380, r381, r382, r383]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 320 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 320).take 64 := by
  have h := decode_archiveBlock 320 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_320_384 :
    (((originalFourthWireRows.drop 320).take 64).map packedRowUnitsInt).sum = 140302970332727319 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q320, q321, q322, q323, q324, q325, q326, q327, q328, q329, q330, q331, q332, q333, q334, q335, q336, q337, q338, q339, q340, q341, q342, q343, q344, q345, q346, q347, q348, q349, q350, q351, q352, q353, q354, q355, q356, q357, q358, q359, q360, q361, q362, q363, q364, q365, q366, q367, q368, q369, q370, q371, q372, q373, q374, q375, q376, q377, q378, q379, q380, q381, q382, q383]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
