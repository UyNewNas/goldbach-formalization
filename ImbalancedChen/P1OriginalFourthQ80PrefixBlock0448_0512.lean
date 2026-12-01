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
  (5376, 159231258070817027103737), (5481, 152124811484987264963452), (5585, 145337257261811388214579), (5689, 138792569164890540497084),
  (5699, 138175816380590840050563), (5739, 135730503788881210209893), (5835, 130001532148545448725564), (5845, 129415962969472970133349),
  (5848, 129240700182947031631974), (5922, 124976690413268847738728), (5932, 124409123010851958124594), (5971, 122215072383531459449467),
  (5996, 120824816754117102952058), (6029, 119008875558441631451749), (6087, 115869611074449628224372), (6096, 115388416097209207797726),
  (6144, 112848685607236742176147), (6149, 112586696718936612816184), (6222, 108816190866737590649029), (6223, 108765243878673304406483),
  (6251, 107346381554926691549244), (6302, 104799733883962172766482), (6330, 103422083745260494075798), (6332, 103324232539437575168050),
  (6341, 102884810428839137450231), (6381, 100949726246781821532324), (6415, 99327720642874702344133), (6460, 97212854474546988294236),
  (6479, 96330732056065342864391), (6507, 95042380164078784614401), (6510, 94905159946079298388364), (6578, 91836913162146162138099),
  (6617, 90113210369563064564571), (6627, 89675423268679253326745), (6676, 87554768940992138301794), (6691, 86913674129415379200082),
  (6697, 86658291040548877304078), (6747, 84553398088074996626393), (6775, 83392702210841345781235), (6830, 81150056340230237663358),
  (6835, 80948611994329652796952), (6847, 80466789646872013537984), (6857, 80067040015591014478718), (6870, 79549762622486203223215),
  (6875, 79351529619843433726652), (6918, 77663149562318748389550), (6938, 76887825454473936919718), (6945, 76617948578974246410098),
  (6948, 76502522429388514772429), (6964, 75889296169822486350453), (6968, 75736614680239428563226), (6972, 75584182718193103029485),
  (6991, 74863530813634185267649), (6998, 74599439911877068631356), (7044, 72882792290205873249626), (7059, 72330034299428980119013),
  (7064, 72146544460750184109690), (7068, 72000026658123434320287), (7078, 71634796288136358625753), (7087, 71307386236542030118021),
  (7088, 71271083080177915809013), (7100, 70836624561270062989307), (7103, 70728349678682776329253), (7107, 70584194233235305814045),
  (7128, 69831326419333451992682), (7133, 69653047414618225058079), (7138, 69475142537271139221492), (7148, 69120453305466132958851),
  (7149, 69085066445068290950143), (7163, 68591213811875657079223), (7168, 68415543959319955961856), (7184, 67855890530303888325343),
  (7189, 67681775318352966933298), (7209, 66988999510434095158999), (7214, 66816724538901345778910), (7219, 66644816250205999951565),
  (7224, 66473274190907742170774), (7229, 66302097908267177412341), (7240, 65926795393673010955170), (7245, 65756786562068478664784),
  (7249, 65621041513951198827982), (7250, 65587141613240041390348), (7258, 65316465450554296787663), (7271, 64878596304917513978535),
  (7275, 64744359415889649441483), (7288, 64309684843760832203761), (7291, 64209721252434710094962), (7312, 63513597312593430665641),
  (7319, 63282960666236144533052), (7322, 63184330843147664169017), (7332, 62856492544535517132589), (7337, 62693107863226505344962),
  (7339, 62627853619223106889740), (7349, 62302435170361781174039), (7351, 62237521839502457826356), (7353, 62172665229921171982929),
  (7357, 62043122063272738624972), (7363, 61849232027582840826139), (7369, 61655850982746882631816), (7373, 61527212689293883275776),
  (7384, 61174620298236145278738), (7392, 60919258750363951303281), (7394, 60855558817346974350113), (7404, 60537900501813492395643),
  (7409, 60379596458888708607433), (7414, 60221641922011255796296), (7427, 59812592751644416110688), (7445, 59250098765195325906113),
  (7456, 58908564024871921945646), (7462, 58722977490135308995885), (7472, 58414770278919089629891), (7473, 58384025331059949303621),
  (7476, 58291873055269839984067), (7478, 58230506977718430181473), (7480, 58169195887286452745098), (7482, 58107939757197209373911),
  (7490, 57863464305302219945652), (7493, 57772012262791423678867), (7496, 57680683490336524153662), (7500, 57559103391697566750626),
  (7506, 57377143378290550278734), (7513, 57165477876849149389993), (7517, 57044826099437054155584), (7533, 56564395590622528144973),
  (7534, 56534484119301988308815), (7537, 56444831057388640896313), (7550, 56057742620622622711751), (7555, 55909470720960179881387),
  (7558, 55820669510874513766378), (7578, 55231758085931294989111), (7586, 54997697676781078864992), (7588, 54939316549685503288279),
  (7599, 54619176652265464988488), (7604, 54474192735189224838793), (7607, 54387362405098883155438), (7618, 54070009753772799239058),
  (7619, 54041239304000650698428), (7620, 54012482138855463217389), (7628, 53782902679507400832570), (7631, 53697029190839817940353),
  (7640, 53440123674342512784513), (7645, 53297861147490610023628), (7649, 53184288772705273229963), (7660, 52873052206968633639263),
  (7670, 52591491144335931923578), (7680, 52311242306580915984101), (7701, 51726977015654611068931), (7711, 51450776066706150730046),
  (7733, 50847703300065893202379), (7741, 50629956856906271433289), (7742, 50602796635195829411361), (7751, 50358934641606326465076),
  (7754, 50277879070274735391099), (7762, 50062296499799881521123), (7772, 49793973298168488543382), (7775, 49713726171009053092788),
  (7782, 49526930578089790186299), (7785, 49447066998191251182373), (7792, 49261165279096767668492), (7795, 49181684330091386925237),
  (7806, 48891234119815547374353), (7816, 48628522198995526782640), (7826, 48367077361402680546316), (7837, 48080947916171009380618),
  (7844, 47899660066916632016585), (7848, 47796343978575675301348), (7858, 47538933551810014977503), (7865, 47359492832041765839450),
  (7879, 47002451349198054706025), (7885, 46850182966667439633563), (7896, 46572189206853571613821), (7900, 46471473723391429888348),
  (7906, 46320773034355658909927), (7916, 46070597077246203858934), (7942, 45425922713422705253308), (7947, 45302901449567874076544),
  (7952, 45180187238098190003202), (7963, 44911295006492989395606), (7967, 44813883285203232394749), (7973, 44668132367081759569934),
  (7974, 44643883287731390559626), (7984, 44402063228271873813924), (7994, 44161460668274232402849), (8025, 43423298930362304030105),
  (8029, 43328898086404247721831), (8051, 42813133812589852355257), (8072, 42326224570093893943269), (8109, 41481116250597534503981),
  (8151, 40541408632440187575255), (8152, 40519287122625172367631), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r448 : FourthWireRow := ⟨![16128, 14080, 13824, 12928], ![16384, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q448 : packedRowUnitsInt r448 = 1755530987876182 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r448) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r448) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r448)]
  decide +kernel

private def r449 : FourthWireRow := ⟨![16128, 14080, 13824, 13056], ![16384, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q449 : packedRowUnitsInt r449 = 3614030422848970 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r449) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r449) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r449)]
  decide +kernel

private def r450 : FourthWireRow := ⟨![16128, 14336, 13056, 12928], ![16384, 14848, 13312, 12992], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q450 : packedRowUnitsInt r450 = 641866924879012 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r450) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r450) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r450)]
  decide +kernel

private def r451 : FourthWireRow := ⟨![16128, 14336, 13056, 12992], ![16384, 14848, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q451 : packedRowUnitsInt r451 = 620184312727022 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r451) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r451) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r451)]
  decide +kernel

private def r452 : FourthWireRow := ⟨![16128, 14336, 13312, 12800], ![16256, 14592, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q452 : packedRowUnitsInt r452 = 518317227172262 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r452) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r452) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r452)]
  decide +kernel

private def r453 : FourthWireRow := ⟨![16128, 14336, 13312, 13056], ![16384, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q453 : packedRowUnitsInt r453 = 3634417190062675 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r453) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r453) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r453)]
  decide +kernel

private def r454 : FourthWireRow := ⟨![16128, 14336, 13568, 12800], ![16256, 14592, 13824, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q454 : packedRowUnitsInt r454 = 185017953896126 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r454) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r454) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r454)]
  decide +kernel

private def r455 : FourthWireRow := ⟨![16128, 14336, 13568, 12928], ![16384, 14592, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q455 : packedRowUnitsInt r455 = 1663819354283206 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r455) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r455) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r455)]
  decide +kernel

private def r456 : FourthWireRow := ⟨![16128, 14336, 13568, 13056], ![16384, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q456 : packedRowUnitsInt r456 = 3410468533688408 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r456) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r456) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r456)]
  decide +kernel

private def r457 : FourthWireRow := ⟨![16128, 14336, 13824, 12800], ![16384, 14848, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q457 : packedRowUnitsInt r457 = 2588959569808057 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r457) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r457) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r457)]
  decide +kernel

private def r458 : FourthWireRow := ⟨![16128, 14336, 13824, 12928], ![16384, 14848, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q458 : packedRowUnitsInt r458 = 2750867486340022 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r458) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r458) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r458)]
  decide +kernel

private def r459 : FourthWireRow := ⟨![16128, 14336, 13824, 13056], ![16384, 14848, 14080, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q459 : packedRowUnitsInt r459 = 2886890777115764 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r459) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r459) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r459)]
  decide +kernel

private def r460 : FourthWireRow := ⟨![16128, 14336, 13824, 13184], ![16384, 14848, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q460 : packedRowUnitsInt r460 = 2986898858751522 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r460) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r460) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r460)]
  decide +kernel

private def r461 : FourthWireRow := ⟨![16128, 14336, 13824, 13312], ![16384, 14592, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q461 : packedRowUnitsInt r461 = 3154121167701159 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r461) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r461) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r461)]
  decide +kernel

private def r462 : FourthWireRow := ⟨![16128, 14336, 13824, 13440], ![16384, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q462 : packedRowUnitsInt r462 = 3169625484616651 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r462) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r462) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r462)]
  decide +kernel

private def r463 : FourthWireRow := ⟨![16128, 14336, 13824, 13568], ![16384, 14592, 14336, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q463 : packedRowUnitsInt r463 = 3121213054860120 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r463) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r463) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r463)]
  decide +kernel

private def r464 : FourthWireRow := ⟨![16128, 14336, 13824, 13696], ![16384, 14592, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q464 : packedRowUnitsInt r464 = 3000245012948484 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r464) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r464) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r464)]
  decide +kernel

private def r465 : FourthWireRow := ⟨![16128, 14336, 14080, 12800], ![16384, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q465 : packedRowUnitsInt r465 = 2360933820085738 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r465) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r465) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r465)]
  decide +kernel

private def r466 : FourthWireRow := ⟨![16128, 14336, 14080, 12928], ![16384, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q466 : packedRowUnitsInt r466 = 2464729056463305 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r466) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r466) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r466)]
  decide +kernel

private def r467 : FourthWireRow := ⟨![16128, 14336, 14080, 13056], ![16384, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q467 : packedRowUnitsInt r467 = 2532174133879781 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r467) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r467) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r467)]
  decide +kernel

private def r468 : FourthWireRow := ⟨![16128, 14336, 14080, 13184], ![16384, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q468 : packedRowUnitsInt r468 = 2554225019678158 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r468) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r468) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r468)]
  decide +kernel

private def r469 : FourthWireRow := ⟨![16128, 14336, 14080, 13824], ![16384, 14592, 14208, 14080], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q469 : packedRowUnitsInt r469 = 1219166848910416 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r469) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r469) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r469)]
  decide +kernel

private def r470 : FourthWireRow := ⟨![16128, 14592, 13312, 12800], ![16384, 14848, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q470 : packedRowUnitsInt r470 = 429409839609357 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r470) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r470) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r470)]
  decide +kernel

private def r471 : FourthWireRow := ⟨![16128, 14592, 13312, 12928], ![16384, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q471 : packedRowUnitsInt r471 = 1574669395604478 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r471) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r471) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r471)]
  decide +kernel

private def r472 : FourthWireRow := ⟨![16128, 14592, 13312, 13056], ![16384, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q472 : packedRowUnitsInt r472 = 3212898689847793 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r472) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r472) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r472)]
  decide +kernel

private def r473 : FourthWireRow := ⟨![16128, 14592, 13568, 12800], ![16384, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q473 : packedRowUnitsInt r473 = 4733251908908787 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r473) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r473) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r473)]
  decide +kernel

private def r474 : FourthWireRow := ⟨![16128, 14592, 13824, 13312], ![16384, 14848, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q474 : packedRowUnitsInt r474 = 4340638095597995 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r474) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r474) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r474)]
  decide +kernel

private def r475 : FourthWireRow := ⟨![16128, 14592, 13824, 13568], ![16384, 14848, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q475 : packedRowUnitsInt r475 = 2322646253008762 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r475) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r475) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r475)]
  decide +kernel

private def r476 : FourthWireRow := ⟨![16128, 14592, 14080, 13568], ![16384, 14720, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q476 : packedRowUnitsInt r476 = 915853475236461 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r476) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r476) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r476)]
  decide +kernel

private def r477 : FourthWireRow := ⟨![16128, 14592, 14336, 12544], ![16384, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q477 : packedRowUnitsInt r477 = 1709371565923987 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r477) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r477) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r477)]
  decide +kernel

private def r478 : FourthWireRow := ⟨![16128, 14848, 13056, 12800], ![16384, 15104, 13312, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q478 : packedRowUnitsInt r478 = 561918795589011 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r478) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r478) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r478)]
  decide +kernel

private def r479 : FourthWireRow := ⟨![16128, 14848, 13056, 12928], ![16384, 15104, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q479 : packedRowUnitsInt r479 = 1488410756219067 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r479) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r479) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r479)]
  decide +kernel

private def r480 : FourthWireRow := ⟨![16128, 14848, 13312, 12544], ![16384, 15104, 13568, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q480 : packedRowUnitsInt r480 = 803562799388986 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r480) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r480) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r480)]
  decide +kernel

private def r481 : FourthWireRow := ⟨![16128, 14848, 13312, 12800], ![16384, 15360, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q481 : packedRowUnitsInt r481 = 4076276406682764 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r481) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r481) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r481)]
  decide +kernel

private def r482 : FourthWireRow := ⟨![16128, 14848, 13312, 12928], ![16384, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q482 : packedRowUnitsInt r482 = 4252953043313297 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r482) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r482) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r482)]
  decide +kernel

private def r483 : FourthWireRow := ⟨![16128, 14848, 13312, 13056], ![16384, 15360, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q483 : packedRowUnitsInt r483 = 4365060450887719 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r483) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r483) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r483)]
  decide +kernel

private def r484 : FourthWireRow := ⟨![16128, 14848, 13312, 13184], ![16384, 15360, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q484 : packedRowUnitsInt r484 = 4394009862196765 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r484) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r484) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r484)]
  decide +kernel

private def r485 : FourthWireRow := ⟨![16128, 14848, 13568, 13312], ![16384, 15104, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q485 : packedRowUnitsInt r485 = 2312699237210416 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r485) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r485) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r485)]
  decide +kernel

private def r486 : FourthWireRow := ⟨![16128, 14848, 13824, 12800], ![16384, 15104, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q486 : packedRowUnitsInt r486 = 3346887686018660 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r486) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r486) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r486)]
  decide +kernel

private def r487 : FourthWireRow := ⟨![16128, 14848, 13824, 13056], ![16384, 15104, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q487 : packedRowUnitsInt r487 = 3192897703073101 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r487) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r487) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r487)]
  decide +kernel

private def r488 : FourthWireRow := ⟨![16128, 14848, 13824, 13312], ![16384, 15104, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q488 : packedRowUnitsInt r488 = 1694016168527508 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r488) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r488) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r488)]
  decide +kernel

private def r489 : FourthWireRow := ⟨![16128, 14848, 14080, 12544], ![16384, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q489 : packedRowUnitsInt r489 = 1565559437029347 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r489) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r489) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r489)]
  decide +kernel

private def r490 : FourthWireRow := ⟨![16128, 14848, 14336, 12544], ![16384, 15104, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q490 : packedRowUnitsInt r490 = 1290569877423558 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r490) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r490) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r490)]
  decide +kernel

private def r491 : FourthWireRow := ⟨![16128, 14848, 14336, 12800], ![16384, 15104, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q491 : packedRowUnitsInt r491 = 1174576670486035 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r491) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r491) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r491)]
  decide +kernel

private def r492 : FourthWireRow := ⟨![16128, 14848, 14592, 12544], ![16384, 15104, 14848, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q492 : packedRowUnitsInt r492 = 957930376402803 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r492) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r492) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r492)]
  decide +kernel

private def r493 : FourthWireRow := ⟨![16128, 15104, 13056, 12800], ![16384, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q493 : packedRowUnitsInt r493 = 2302262972356719 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r493) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r493) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r493)]
  decide +kernel

private def r494 : FourthWireRow := ⟨![16128, 15104, 13824, 12544], ![16384, 15360, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q494 : packedRowUnitsInt r494 = 2435289626510801 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r494) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r494) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r494)]
  decide +kernel

private def r495 : FourthWireRow := ⟨![16128, 15104, 13824, 12800], ![16384, 15360, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q495 : packedRowUnitsInt r495 = 1408814014589014 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r495) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r495) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r495)]
  decide +kernel

private def r496 : FourthWireRow := ⟨![16128, 15360, 13312, 12544], ![16384, 15616, 13440, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q496 : packedRowUnitsInt r496 = 344861528019423 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r496) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r496) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r496)]
  decide +kernel

private def r497 : FourthWireRow := ⟨![16128, 15360, 13312, 12800], ![16384, 15616, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q497 : packedRowUnitsInt r497 = 2685539666848568 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r497) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r497) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r497)]
  decide +kernel

private def r498 : FourthWireRow := ⟨![16128, 15360, 13568, 12544], ![16384, 15872, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q498 : packedRowUnitsInt r498 = 2053778110288451 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r498) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r498) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r498)]
  decide +kernel

private def r499 : FourthWireRow := ⟨![16128, 15360, 13568, 12800], ![16384, 15616, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q499 : packedRowUnitsInt r499 = 1231990536992136 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r499) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r499) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r499)]
  decide +kernel

private def r500 : FourthWireRow := ⟨![16128, 15360, 13824, 12544], ![16384, 15616, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q500 : packedRowUnitsInt r500 = 998741969957975 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r500) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r500) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r500)]
  decide +kernel

private def r501 : FourthWireRow := ⟨![16128, 15616, 13056, 12544], ![16384, 15872, 13312, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q501 : packedRowUnitsInt r501 = 800523057490680 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r501) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r501) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r501)]
  decide +kernel

private def r502 : FourthWireRow := ⟨![16128, 15616, 13312, 12544], ![16384, 15872, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q502 : packedRowUnitsInt r502 = 1156245957254810 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r502) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r502) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r502)]
  decide +kernel

private def r503 : FourthWireRow := ⟨![16128, 15616, 13312, 12800], ![16384, 15872, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q503 : packedRowUnitsInt r503 = 1059186153737833 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r503) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r503) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r503)]
  decide +kernel

private def r504 : FourthWireRow := ⟨![16256, 13568, 13312, 13056], ![16384, 13824, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q504 : packedRowUnitsInt r504 = 237120606071844 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r504) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r504) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r504)]
  decide +kernel

private def r505 : FourthWireRow := ⟨![16256, 14336, 13312, 12800], ![16384, 14592, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q505 : packedRowUnitsInt r505 = 218978776484275 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r505) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r505) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r505)]
  decide +kernel

private def r506 : FourthWireRow := ⟨![16384, 13312, 13056, 12800], ![16640, 13824, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q506 : packedRowUnitsInt r506 = 1483566227493855 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r506) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r506) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r506)]
  decide +kernel

private def r507 : FourthWireRow := ⟨![16384, 13824, 13056, 12800], ![16640, 14080, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q507 : packedRowUnitsInt r507 = 974951202970602 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r507) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r507) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r507)]
  decide +kernel

private def r508 : FourthWireRow := ⟨![16384, 13824, 13312, 13184], ![16640, 14080, 13440, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q508 : packedRowUnitsInt r508 = 1245517927512106 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r508) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r508) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r508)]
  decide +kernel

private def r509 : FourthWireRow := ⟨![16384, 13824, 13440, 13056], ![16640, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q509 : packedRowUnitsInt r509 = 2175889155949278 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r509) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r509) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r509)]
  decide +kernel

private def r510 : FourthWireRow := ⟨![16384, 13824, 13568, 13056], ![16896, 14080, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q510 : packedRowUnitsInt r510 = 4147439313696422 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r510) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r510) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r510)]
  decide +kernel

private def r511 : FourthWireRow := ⟨![16384, 13824, 13568, 13184], ![16896, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q511 : packedRowUnitsInt r511 = 4492069745898230 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r511) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r511) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r511)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r448, r449, r450, r451, r452, r453, r454, r455, r456, r457, r458, r459, r460, r461, r462, r463, r464, r465, r466, r467, r468, r469, r470, r471, r472, r473, r474, r475, r476, r477, r478, r479, r480, r481, r482, r483, r484, r485, r486, r487, r488, r489, r490, r491, r492, r493, r494, r495, r496, r497, r498, r499, r500, r501, r502, r503, r504, r505, r506, r507, r508, r509, r510, r511]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 448 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 448).take 64 := by
  have h := decode_archiveBlock 448 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_448_512 :
    (((originalFourthWireRows.drop 448).take 64).map packedRowUnitsInt).sum = 137002538242902719 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q448, q449, q450, q451, q452, q453, q454, q455, q456, q457, q458, q459, q460, q461, q462, q463, q464, q465, q466, q467, q468, q469, q470, q471, q472, q473, q474, q475, q476, q477, q478, q479, q480, q481, q482, q483, q484, q485, q486, q487, q488, q489, q490, q491, q492, q493, q494, q495, q496, q497, q498, q499, q500, q501, q502, q503, q504, q505, q506, q507, q508, q509, q510, q511]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
