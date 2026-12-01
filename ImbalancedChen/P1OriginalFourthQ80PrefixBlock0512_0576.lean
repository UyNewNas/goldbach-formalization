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
  (5329, 162496797288302062405684), (5424, 155950499926921750178490), (5519, 149616141706023851267071), (5614, 143488175893832999661692),
  (5652, 141093572114677351182713), (5728, 136399516148996625262395), (5790, 132662620190354824721711), (5797, 132245863749341362901740),
  (5874, 127729615636832931322314), (5905, 125946257408467450002814), (5913, 125489251692169240901861), (5929, 124579178552866045853266),
  (5951, 123336366583916382310101), (6029, 119008875558441631451749), (6068, 116890682740786624182191), (6082, 116137627026365036950781),
  (6101, 115121769806736764001976), (6130, 113584822786051096827897), (6144, 112848685607236742176147), (6179, 111024857521626209991244),
  (6183, 110817915224287968593273), (6208, 109531435517939931908766), (6253, 107245598223744308046052), (6259, 106943697985808722960045),
  (6271, 106341917858145829910069), (6286, 105593469894280152064544), (6291, 105344917265363355795341), (6332, 103324232539437575168050),
  (6338, 103031119432835251862084), (6361, 101913623910379440250691), (6364, 101768575528346819738664), (6388, 100614077012476744816718),
  (6400, 100040740134308953635778), (6408, 99659959036689539509788), (6410, 99564943853216351090820), (6440, 98148330481201447676427),
  (6442, 98054462188466134673640), (6452, 97586190439643082953551), (6458, 97306081827696214164492), (6519, 94494445353163636661682),
  (6525, 94221422784894745665150), (6531, 93949028804832025212614), (6538, 93632028993026903675543), (6548, 93180650921186945371493),
  (6567, 92327810807021416581995), (6597, 90993904337396394667801), (6598, 90949707109400894208224), (6608, 90508676516728940743511),
  (6613, 90288802399111372273992), (6627, 89675423268679253326745), (6632, 89457167771131755493092), (6637, 89239336913927664513395),
  (6642, 89021930151980487602968), (6656, 88415442776377413124320), (6696, 86700813101519538807149), (6697, 86658291040548877304078),
  (6706, 86276343699522508679558), (6716, 85853540947212130549983), (6756, 84178911550004538214732), (6764, 83847153671181410969433),
  (6771, 83557727735650586759876), (6775, 83392702210841345781235), (6806, 82122617905243202667797), (6807, 82081908059597462399260),
  (6808, 82041214456942615744838), (6811, 81919231065680200094977), (6863, 79827960337576566180342), (6867, 79668894219743825096578),
  (6873, 79430774896235281849570), (6887, 78877397931120648848326), (6893, 78641192045597821690482), (6918, 77663149562318748389550),
  (6920, 77585333401730030026237), (6923, 77468727538963541571870), (6940, 76810639266909520474726), (6948, 76502522429388514772429),
  (6975, 75470022348257167598212), (6980, 75280066374069764177897), (6994, 74750256042612051530630), (6995, 74712528778707845197633),
  (6998, 74599439911877068631356), (7003, 74411267983723799341401), (7028, 73476195799677258128703), (7029, 73438993025173811527843),
  (7031, 73364633548163943112626), (7052, 72587560419242162464553), (7068, 72000026658123434320287), (7078, 71634796288136358625753),
  (7083, 71452750275511599166633), (7090, 71198522165067641759827), (7108, 70548193036952954270898), (7113, 70368412858409117653568),
  (7133, 69653047414618225058079), (7138, 69475142537271139221492), (7143, 69297611322307613053266), (7148, 69120453305466132958851),
  (7163, 68591213811875657079223), (7168, 68415543959319955961856), (7178, 68065316457092086561562), (7188, 67716568829259803821787),
  (7189, 67681775318352966933298), (7194, 67508029067001957962533), (7198, 67369297410448732130325), (7224, 66473274190907742170774),
  (7229, 66302097908267177412341), (7245, 65756786562068478664784), (7249, 65621041513951198827982), (7250, 65587141613240041390348),
  (7258, 65316465450554296787663), (7259, 65282696256808111772034), (7269, 64945801508337347732020), (7275, 64744359415889649441483),
  (7287, 64343034839568631718897), (7288, 64309684843760832203761), (7289, 64276349249667596731801), (7290, 64243028053741125373815),
  (7302, 63844295469721084139646), (7303, 63811161127608997777463), (7305, 63744935485689435360389), (7309, 63612656272225719710375),
  (7316, 63381719119478812419083), (7319, 63282960666236144533052), (7331, 62889212206716409112701), (7332, 62856492544535517132589),
  (7337, 62693107863226505344962), (7343, 62497515769206570466339), (7354, 62140258186910921862306), (7356, 62075486607062790709996),
  (7363, 61849232027582840826139), (7379, 61334678300314758834750), (7394, 60855558817346974350113), (7402, 60601320076464482053764),
  (7409, 60379596458888708607433), (7412, 60284781823383633677075), (7414, 60221641922011255796296), (7419, 60064036464111070798476),
  (7424, 59906779658768948975450), (7430, 59718531114297150235107), (7432, 59655892905064274108570), (7435, 59562039846786747151147),
  (7445, 59250098765195325906113), (7452, 59032564750159819530194), (7455, 58939543466738065480215), (7470, 58476301478651702474758),
  (7473, 58384025331059949303621), (7484, 58046738560690255065195), (7496, 57680683490336524153662), (7500, 57559103391697566750626),
  (7503, 57468061899719340970369), (7512, 57195674888462612504557), (7515, 57105124740957753283321), (7523, 56864256876399508051369),
  (7527, 56744149381225611869234), (7528, 56714156475520272742481), (7545, 56206352228524875193271), (7549, 56087437512439347902990),
  (7554, 55939098103882874447142), (7558, 55820669510874513766378), (7560, 55761536120360587396745), (7564, 55643431020633376275561),
  (7566, 55584459259195459811365), (7570, 55466677182727571725867), (7574, 55349110194395929014380), (7576, 55290407293187251428526),
  (7578, 55231758085931294989111), (7580, 55173162546633631763566), (7586, 54997697676781078864992), (7590, 54880988960810874848439),
  (7594, 54764494294137689800109), (7599, 54619176652265464988488), (7619, 54041239304000650698428), (7640, 53440123674342512784513),
  (7670, 52591491144335931923578), (7675, 52451202894759498697931), (7691, 52004480439537162722409), (7701, 51726977015654611068931),
  (7711, 51450776066706150730046), (7721, 51175874466778478786369), (7751, 50358934641606326465076), (7764, 50008529273740986936835),
  (7767, 49927974647155259340438), (7771, 49820747946085204961061), (7783, 49500296614660561959590), (7797, 49128760708595517013229),
  (7814, 48680963119679483009693), (7824, 48419265107388308395743), (7833, 48184818271633134565297), (7834, 48158831761002607994814),
  (7836, 48106896586279797282757), (7844, 47899660066916632016585), (7854, 47641747020434584945203), (7863, 47410698946075331894732),
  (7865, 47359492832041765839450), (7871, 47206174962384561754478), (7873, 47155169083872344868495), (7879, 47002451349198054706025),
  (7883, 46900889205741680097061), (7921, 45945973259906796498740), (7968, 44789560922252016261028), (7969, 44765250780461931589706),
  (7972, 44692393653140772258881), (8067, 42441677373368872587721), (8070, 42372369897170687131445), (8071, 42349291269798514725739),
  (8072, 42326224570093893943269), (8121, 41210509437415784828340), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r512 : FourthWireRow := ⟨![16384, 13824, 13568, 13312], ![16896, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q512 : packedRowUnitsInt r512 = 4824799543112534 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r512) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r512) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r512)]
  decide +kernel

private def r513 : FourthWireRow := ⟨![16384, 13824, 13568, 13440], ![16896, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q513 : packedRowUnitsInt r513 = 5135635802758220 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r513) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r513) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r513)]
  decide +kernel

private def r514 : FourthWireRow := ⟨![16384, 14080, 13056, 12800], ![16640, 14336, 13184, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q514 : packedRowUnitsInt r514 = 484298530027430 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r514) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r514) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r514)]
  decide +kernel

private def r515 : FourthWireRow := ⟨![16384, 14080, 13184, 13056], ![16640, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q515 : packedRowUnitsInt r515 = 1077903533921302 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r515) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r515) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r515)]
  decide +kernel

private def r516 : FourthWireRow := ⟨![16384, 14080, 13312, 12800], ![16512, 14336, 13440, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q516 : packedRowUnitsInt r516 = 179391018593342 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r516) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r516) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r516)]
  decide +kernel

private def r517 : FourthWireRow := ⟨![16384, 14080, 13312, 13056], ![16640, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q517 : packedRowUnitsInt r517 = 3939794868047466 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r517) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r517) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r517)]
  decide +kernel

private def r518 : FourthWireRow := ⟨![16384, 14080, 13568, 12928], ![16640, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q518 : packedRowUnitsInt r518 = 1809083380290071 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r518) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r518) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r518)]
  decide +kernel

private def r519 : FourthWireRow := ⟨![16384, 14080, 13568, 13056], ![16896, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q519 : packedRowUnitsInt r519 = 3777481830376209 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r519) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r519) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r519)]
  decide +kernel

private def r520 : FourthWireRow := ⟨![16384, 14080, 13568, 13184], ![16896, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q520 : packedRowUnitsInt r520 = 4045937803876055 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r520) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r520) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r520)]
  decide +kernel

private def r521 : FourthWireRow := ⟨![16384, 14080, 13568, 13312], ![16896, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q521 : packedRowUnitsInt r521 = 4290030771633389 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r521) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r521) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r521)]
  decide +kernel

private def r522 : FourthWireRow := ⟨![16384, 14080, 13568, 13440], ![16896, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q522 : packedRowUnitsInt r522 = 4502524810088235 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r522) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r522) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r522)]
  decide +kernel

private def r523 : FourthWireRow := ⟨![16384, 14080, 13824, 12864], ![16640, 14336, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q523 : packedRowUnitsInt r523 = 846713310250155 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r523) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r523) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r523)]
  decide +kernel

private def r524 : FourthWireRow := ⟨![16384, 14080, 13824, 12928], ![16640, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q524 : packedRowUnitsInt r524 = 1722944993176788 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r524) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r524) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r524)]
  decide +kernel

private def r525 : FourthWireRow := ⟨![16384, 14080, 13824, 13056], ![16640, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q525 : packedRowUnitsInt r525 = 3528363270493549 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r525) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r525) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r525)]
  decide +kernel

private def r526 : FourthWireRow := ⟨![16384, 14080, 13824, 13312], ![16896, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q526 : packedRowUnitsInt r526 = 3932177783812778 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r526) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r526) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r526)]
  decide +kernel

private def r527 : FourthWireRow := ⟨![16384, 14080, 13824, 13440], ![16896, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q527 : packedRowUnitsInt r527 = 4063226708014592 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r527) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r527) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r527)]
  decide +kernel

private def r528 : FourthWireRow := ⟨![16384, 14080, 13824, 13568], ![16896, 14336, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q528 : packedRowUnitsInt r528 = 4142860555739564 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r528) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r528) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r528)]
  decide +kernel

private def r529 : FourthWireRow := ⟨![16384, 14080, 13824, 13696], ![16896, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q529 : packedRowUnitsInt r529 = 4160505286787514 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r529) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r529) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r529)]
  decide +kernel

private def r530 : FourthWireRow := ⟨![16384, 14336, 13056, 12800], ![16640, 14592, 13184, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q530 : packedRowUnitsInt r530 = 240290418091441 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r530) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r530) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r530)]
  decide +kernel

private def r531 : FourthWireRow := ⟨![16384, 14336, 13056, 12928], ![16640, 14592, 13184, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q531 : packedRowUnitsInt r531 = 207438506448263 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r531) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r531) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r531)]
  decide +kernel

private def r532 : FourthWireRow := ⟨![16384, 14336, 13184, 12800], ![16512, 14592, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q532 : packedRowUnitsInt r532 = 197352717297779 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r532) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r532) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r532)]
  decide +kernel

private def r533 : FourthWireRow := ⟨![16384, 14336, 13184, 13056], ![16640, 14592, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q533 : packedRowUnitsInt r533 = 992147552445654 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r533) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r533) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r533)]
  decide +kernel

private def r534 : FourthWireRow := ⟨![16384, 14336, 13312, 12928], ![16640, 14592, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q534 : packedRowUnitsInt r534 = 1720768673698550 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r534) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r534) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r534)]
  decide +kernel

private def r535 : FourthWireRow := ⟨![16384, 14336, 13312, 13056], ![16640, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q535 : packedRowUnitsInt r535 = 3562439789143422 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r535) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r535) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r535)]
  decide +kernel

private def r536 : FourthWireRow := ⟨![16384, 14336, 13568, 12864], ![16640, 14592, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q536 : packedRowUnitsInt r536 = 802409655041895 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r536) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r536) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r536)]
  decide +kernel

private def r537 : FourthWireRow := ⟨![16384, 14336, 13568, 12928], ![16640, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q537 : packedRowUnitsInt r537 = 1629924827667859 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r537) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r537) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r537)]
  decide +kernel

private def r538 : FourthWireRow := ⟨![16384, 14336, 13568, 13056], ![16640, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q538 : packedRowUnitsInt r538 = 3321483707100391 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r538) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r538) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r538)]
  decide +kernel

private def r539 : FourthWireRow := ⟨![16384, 14336, 13568, 13312], ![16896, 14592, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q539 : packedRowUnitsInt r539 = 3675365057568574 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r539) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r539) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r539)]
  decide +kernel

private def r540 : FourthWireRow := ⟨![16384, 14336, 13568, 13440], ![16896, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q540 : packedRowUnitsInt r540 = 3777973121704424 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r540) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r540) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r540)]
  decide +kernel

private def r541 : FourthWireRow := ⟨![16384, 14336, 13824, 12800], ![16640, 14848, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q541 : packedRowUnitsInt r541 = 2515889305424371 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r541) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r541) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r541)]
  decide +kernel

private def r542 : FourthWireRow := ⟨![16384, 14336, 13824, 12928], ![16640, 14848, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q542 : packedRowUnitsInt r542 = 2659261777757141 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r542) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r542) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r542)]
  decide +kernel

private def r543 : FourthWireRow := ⟨![16384, 14336, 13824, 13056], ![16640, 14848, 14080, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q543 : packedRowUnitsInt r543 = 2772264356648461 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r543) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r543) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r543)]
  decide +kernel

private def r544 : FourthWireRow := ⟨![16384, 14336, 13824, 13184], ![16640, 14848, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q544 : packedRowUnitsInt r544 = 2846610698283510 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r544) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r544) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r544)]
  decide +kernel

private def r545 : FourthWireRow := ⟨![16384, 14336, 13824, 13312], ![16640, 14592, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q545 : packedRowUnitsInt r545 = 2987376159397864 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r545) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r545) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r545)]
  decide +kernel

private def r546 : FourthWireRow := ⟨![16384, 14336, 13824, 13440], ![16640, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q546 : packedRowUnitsInt r546 = 2970266487552669 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r546) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r546) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r546)]
  decide +kernel

private def r547 : FourthWireRow := ⟨![16384, 14336, 13824, 13568], ![16640, 14592, 14336, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q547 : packedRowUnitsInt r547 = 2886212322771891 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r547) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r547) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r547)]
  decide +kernel

private def r548 : FourthWireRow := ⟨![16384, 14336, 13824, 13696], ![16640, 14592, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q548 : packedRowUnitsInt r548 = 2725725385552189 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r548) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r548) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r548)]
  decide +kernel

private def r549 : FourthWireRow := ⟨![16384, 14336, 14080, 12800], ![16640, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q549 : packedRowUnitsInt r549 = 2271160068988228 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r549) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r549) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r549)]
  decide +kernel

private def r550 : FourthWireRow := ⟨![16384, 14336, 14080, 12928], ![16640, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q550 : packedRowUnitsInt r550 = 2353244731374719 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r550) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r550) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r550)]
  decide +kernel

private def r551 : FourthWireRow := ⟨![16384, 14336, 14080, 13056], ![16640, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q551 : packedRowUnitsInt r551 = 2395262445904981 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r551) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r551) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r551)]
  decide +kernel

private def r552 : FourthWireRow := ⟨![16384, 14336, 14080, 13184], ![16640, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q552 : packedRowUnitsInt r552 = 2387835313971363 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r552) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r552) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r552)]
  decide +kernel

private def r553 : FourthWireRow := ⟨![16384, 14336, 14080, 13824], ![16640, 14592, 14208, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q553 : packedRowUnitsInt r553 = 1042066383573810 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r553) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r553) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r553)]
  decide +kernel

private def r554 : FourthWireRow := ⟨![16384, 14592, 13056, 12800], ![16640, 14848, 13184, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q554 : packedRowUnitsInt r554 = 204997154420102 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r554) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r554) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r554)]
  decide +kernel

private def r555 : FourthWireRow := ⟨![16384, 14592, 13056, 12928], ![16640, 14848, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q555 : packedRowUnitsInt r555 = 851623859652464 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r555) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r555) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r555)]
  decide +kernel

private def r556 : FourthWireRow := ⟨![16384, 14592, 13184, 12928], ![16640, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q556 : packedRowUnitsInt r556 = 829689957245193 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r556) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r556) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r556)]
  decide +kernel

private def r557 : FourthWireRow := ⟨![16384, 14592, 13184, 13056], ![16640, 14848, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q557 : packedRowUnitsInt r557 = 891145287198216 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r557) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r557) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r557)]
  decide +kernel

private def r558 : FourthWireRow := ⟨![16384, 14592, 13312, 12864], ![16640, 14848, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q558 : packedRowUnitsInt r558 = 759564804078501 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r558) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r558) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r558)]
  decide +kernel

private def r559 : FourthWireRow := ⟨![16384, 14592, 13312, 12928], ![16640, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q559 : packedRowUnitsInt r559 = 1539468971308660 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r559) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r559) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r559)]
  decide +kernel

private def r560 : FourthWireRow := ⟨![16384, 14592, 13312, 13056], ![16640, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q560 : packedRowUnitsInt r560 = 3120319116823457 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r560) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r560) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r560)]
  decide +kernel

private def r561 : FourthWireRow := ⟨![16384, 14592, 13568, 12800], ![16640, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q561 : packedRowUnitsInt r561 = 4584516468020803 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r561) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r561) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r561)]
  decide +kernel

private def r562 : FourthWireRow := ⟨![16384, 14592, 13568, 13312], ![16896, 14848, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q562 : packedRowUnitsInt r562 = 2969171259351638 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r562) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r562) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r562)]
  decide +kernel

private def r563 : FourthWireRow := ⟨![16384, 14592, 13568, 13440], ![16896, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q563 : packedRowUnitsInt r563 = 2952534303324268 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r563) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r563) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r563)]
  decide +kernel

private def r564 : FourthWireRow := ⟨![16384, 14592, 13824, 13312], ![16640, 14848, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q564 : packedRowUnitsInt r564 = 3940732803461116 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r564) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r564) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r564)]
  decide +kernel

private def r565 : FourthWireRow := ⟨![16384, 14592, 13824, 13568], ![16640, 14848, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q565 : packedRowUnitsInt r565 = 2051938961422444 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r565) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r565) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r565)]
  decide +kernel

private def r566 : FourthWireRow := ⟨![16384, 14592, 14208, 12544], ![16640, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q566 : packedRowUnitsInt r566 = 928865225282558 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r566) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r566) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r566)]
  decide +kernel

private def r567 : FourthWireRow := ⟨![16384, 14592, 14336, 12544], ![16640, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q567 : packedRowUnitsInt r567 = 1624957084177396 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r567) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r567) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r567)]
  decide +kernel

private def r568 : FourthWireRow := ⟨![16384, 14592, 14336, 12800], ![16640, 14848, 14592, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q568 : packedRowUnitsInt r568 = 2718214009202082 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r568) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r568) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r568)]
  decide +kernel

private def r569 : FourthWireRow := ⟨![16384, 14848, 13056, 12928], ![16640, 15104, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q569 : packedRowUnitsInt r569 = 760719315294617 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r569) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r569) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r569)]
  decide +kernel

private def r570 : FourthWireRow := ⟨![16384, 14848, 13184, 12800], ![16640, 15104, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q570 : packedRowUnitsInt r570 = 1306390531432153 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r570) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r570) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r570)]
  decide +kernel

private def r571 : FourthWireRow := ⟨![16384, 14848, 13184, 13056], ![16640, 15104, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q571 : packedRowUnitsInt r571 = 773286374932312 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r571) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r571) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r571)]
  decide +kernel

private def r572 : FourthWireRow := ⟨![16384, 14848, 13312, 12800], ![16640, 15360, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q572 : packedRowUnitsInt r572 = 3914153813700622 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r572) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r572) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r572)]
  decide +kernel

private def r573 : FourthWireRow := ⟨![16384, 14848, 13312, 12928], ![16640, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q573 : packedRowUnitsInt r573 = 4051131275607484 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r573) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r573) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r573)]
  decide +kernel

private def r574 : FourthWireRow := ⟨![16384, 14848, 13312, 13056], ![16640, 15360, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q574 : packedRowUnitsInt r574 = 4117631189885567 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r574) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r574) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r574)]
  decide +kernel

private def r575 : FourthWireRow := ⟨![16384, 14848, 13312, 13184], ![16640, 15360, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q575 : packedRowUnitsInt r575 = 4092991902939704 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r575) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r575) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r575)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r512, r513, r514, r515, r516, r517, r518, r519, r520, r521, r522, r523, r524, r525, r526, r527, r528, r529, r530, r531, r532, r533, r534, r535, r536, r537, r538, r539, r540, r541, r542, r543, r544, r545, r546, r547, r548, r549, r550, r551, r552, r553, r554, r555, r556, r557, r558, r559, r560, r561, r562, r563, r564, r565, r566, r567, r568, r569, r570, r571, r572, r573, r574, r575]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 512 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 512).take 64 := by
  have h := decode_archiveBlock 512 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_512_576 :
    (((originalFourthWireRows.drop 512).take 64).map packedRowUnitsInt).sum = 158388486933169999 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q512, q513, q514, q515, q516, q517, q518, q519, q520, q521, q522, q523, q524, q525, q526, q527, q528, q529, q530, q531, q532, q533, q534, q535, q536, q537, q538, q539, q540, q541, q542, q543, q544, q545, q546, q547, q548, q549, q550, q551, q552, q553, q554, q555, q556, q557, q558, q559, q560, q561, q562, q563, q564, q565, q566, q567, q568, q569, q570, q571, q572, q573, q574, q575]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
