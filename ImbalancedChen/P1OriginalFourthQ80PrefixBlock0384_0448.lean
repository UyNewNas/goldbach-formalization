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
  (5787, 132841548326985711502485), (5816, 131119894162657952908791), (5893, 126634235408105322941629), (5913, 125489251692169240901861),
  (6000, 120603542280115158716395), (6009, 120106847199545973966428), (6029, 119008875558441631451749), (6106, 114855611443560079995205),
  (6120, 114112958274996604808676), (6135, 113321481626287650523738), (6164, 111803617917146474507933), (6243, 107750265527256847727636),
  (6271, 106341917858145829910069), (6272, 106291890906468364112823), (6299, 104948197913888581746773), (6351, 102398303676546782548246),
  (6381, 100949726246781821532324), (6400, 100040740134308953635778), (6413, 99422555993601410946032), (6422, 98996362625911933215619),
  (6460, 97212854474546988294236), (6519, 94494445353163636661682), (6528, 94085147282323025114247), (6538, 93632028993026903675543),
  (6574, 92015179958532969774784), (6587, 91436820003737553097244), (6606, 90596745768322688912388), (6656, 88415442776377413124320),
  (6667, 87941238754600732722786), (6686, 87126953421368369110732), (6696, 86700813101519538807149), (6700, 86530825069903348004844),
  (6726, 85432400590126485587477), (6747, 84553398088074996626393), (6771, 83557727735650586759876), (6787, 82899196636651239278252),
  (6827, 81271116696410006290857), (6853, 80226747180393000751294), (6887, 78877397931120648848326), (6907, 78092268502805719963493),
  (6912, 77896977204504847539986), (6925, 77391069169450602079709), (6930, 77197199066983151561244), (6955, 76233743157342688617250),
  (6968, 75736614680239428563226), (6970, 75660367523952782132535), (6988, 74976945135326342134263), (6998, 74599439911877068631356),
  (7014, 73998649453374993314013), (7015, 73961231253854694394077), (7024, 73625160560777438330898), (7028, 73476195799677258128703),
  (7048, 72735054068619437289210), (7059, 72330034299428980119013), (7068, 72000026658123434320287), (7072, 71853752208190129204084),
  (7083, 71452750275511599166633), (7088, 71271083080177915809013), (7097, 70945035241063802651190), (7102, 70764426223901178912479),
  (7128, 69831326419333451992682), (7134, 69617436523849286620940), (7139, 69439606416154521001790), (7148, 69120453305466132958851),
  (7158, 68767255012710251542013), (7163, 68591213811875657079223), (7168, 68415543959319955961856), (7179, 68030375160528878501715),
  (7189, 67681775318352966933298), (7214, 66816724538901345778910), (7220, 66610478554492326746658), (7229, 66302097908267177412341),
  (7239, 65960840865498111040007), (7240, 65926795393673010955170), (7249, 65621041513951198827982), (7269, 64945801508337347732020),
  (7271, 64878596304917513978535), (7276, 64710836322380669118522), (7281, 64543437449235753285804), (7289, 64276349249667596731801),
  (7290, 64243028053741125373815), (7302, 63844295469721084139646), (7312, 63513597312593430665641), (7326, 63053024339783531984178),
  (7329, 62954694285000611816882), (7332, 62856492544535517132589), (7338, 62660473628397789129740), (7343, 62497515769206570466339),
  (7349, 62302435170361781174039), (7351, 62237521839502457826356), (7353, 62172665229921171982929), (7367, 61720254822706459912684),
  (7384, 61174620298236145278738), (7394, 60855558817346974350113), (7409, 60379596458888708607433), (7414, 60221641922011255796296),
  (7430, 59718531114297150235107), (7435, 59562039846786747151147), (7436, 59530783281937457518926), (7445, 59250098765195325906113),
  (7452, 59032564750159819530194), (7455, 58939543466738065480215), (7465, 58630370574691784963342), (7470, 58476301478651702474758),
  (7476, 58291873055269839984067), (7480, 58169195887286452745098), (7484, 58046738560690255065195), (7486, 57985592271021385919658),
  (7490, 57863464305302219945652), (7496, 57680683490336524153662), (7508, 57316599303355941998589), (7524, 56834209615152667265091),
  (7537, 56444831057388640896313), (7539, 56385130109919706623879), (7544, 56236114711145202859745), (7545, 56206352228524875193271),
  (7550, 56057742620622622711751), (7555, 55909470720960179881387), (7578, 55231758085931294989111), (7581, 55143884894350186039503),
  (7586, 54997697676781078864992), (7594, 54764494294137689800109), (7599, 54619176652265464988488), (7603, 54503162839982003835925),
  (7609, 54329542139732428329716), (7613, 54214061384385352998340), (7618, 54070009753772799239058), (7619, 54041239304000650698428),
  (7629, 53754264931760655331926), (7630, 53725640436604251436971), (7639, 53468615819347547991180), (7640, 53440123674342512784513),
  (7650, 53155928658973115912062), (7660, 52873052206968633639263), (7670, 52591491144335931923578), (7680, 52311242306580915984101),
  (7691, 52004480439537162722409), (7696, 51865565722494475380514), (7701, 51726977015654611068931), (7710, 51478337639390663498918),
  (7712, 51423227487504155493032), (7714, 51368169297065537912388), (7722, 51148455650912512339586), (7726, 51038909948399361751129),
  (7733, 50847703300065893202379), (7742, 50602796635195829411361), (7743, 50575649310655546769157), (7754, 50277879070274735391099),
  (7762, 50062296499799881521123), (7764, 50008529273740986936835), (7770, 49847535401875400533771), (7783, 49500296614660561959590),
  (7785, 49447066998191251182373), (7795, 49181684330091386925237), (7803, 48970295229999680054572), (7811, 48759719584854854929259),
  (7814, 48680963119679483009693), (7816, 48628522198995526782640), (7821, 48497641583802854689548), (7824, 48419265107388308395743),
  (7827, 48341002450844221662595), (7837, 48080947916171009380618), (7841, 47977279280602309844534), (7848, 47796343978575675301348),
  (7855, 47616024825988863195437), (7858, 47538933551810014977503), (7863, 47410698946075331894732), (7865, 47359492832041765839450),
  (7869, 47257230864035714321893), (7875, 47104213204694912151826), (7879, 47002451349198054706025), (7889, 46748920035226947945335),
  (7929, 45747217618788244158408), (7936, 45573954051860253193747), (7947, 45302901449567874076544), (7948, 45278334054724297013220),
  (7952, 45180187238098190003202), (7957, 45057779715467342358798), (7967, 44813883285203232394749), (7973, 44668132367081759569934),
  (7984, 44402063228271873813924), (8015, 43660145474458199808311), (8025, 43423298930362304030105), (8029, 43328898086404247721831),
  (8053, 42766534219009598075038), (8059, 42627022827775076669007), (8070, 42372369897170687131445), (8088, 41958777250075662683484),
  (8103, 41617057723964216286528), (8109, 41481116250597534503981), (8130, 41008668588056709476997), (8132, 40963944535104397065069),
  (8151, 40541408632440187575255), (8152, 40519287122625172367631), (8182, 39861071413546351840813) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r384 : FourthWireRow := ⟨![15872, 14592, 13824, 12928], ![16128, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q384 : packedRowUnitsInt r384 = 2461495643211015 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r384) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r384) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r384)]
  decide +kernel

private def r385 : FourthWireRow := ⟨![15872, 14592, 13824, 13056], ![16128, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q385 : packedRowUnitsInt r385 = 2541312891082460 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r385) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r385) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r385)]
  decide +kernel

private def r386 : FourthWireRow := ⟨![15872, 14592, 13824, 13184], ![16128, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q386 : packedRowUnitsInt r386 = 2578379649995497 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r386) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r386) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r386)]
  decide +kernel

private def r387 : FourthWireRow := ⟨![15872, 14592, 13824, 13312], ![16128, 14848, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q387 : packedRowUnitsInt r387 = 2563199760270710 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r387) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r387) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r387)]
  decide +kernel

private def r388 : FourthWireRow := ⟨![15872, 14592, 13824, 13440], ![16128, 14848, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q388 : packedRowUnitsInt r388 = 2485158761772162 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r388) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r388) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r388)]
  decide +kernel

private def r389 : FourthWireRow := ⟨![15872, 14592, 13824, 13568], ![16128, 14848, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q389 : packedRowUnitsInt r389 = 2582652817320438 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r389) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r389) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r389)]
  decide +kernel

private def r390 : FourthWireRow := ⟨![15872, 14592, 14080, 13568], ![16128, 14720, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q390 : packedRowUnitsInt r390 = 1062206542019337 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r390) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r390) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r390)]
  decide +kernel

private def r391 : FourthWireRow := ⟨![15872, 14592, 14336, 12800], ![16384, 14848, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q391 : packedRowUnitsInt r391 = 3572350851287141 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r391) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r391) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r391)]
  decide +kernel

private def r392 : FourthWireRow := ⟨![15872, 14592, 14336, 13056], ![16384, 14848, 14592, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q392 : packedRowUnitsInt r392 = 3396771992438290 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r392) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r392) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r392)]
  decide +kernel

private def r393 : FourthWireRow := ⟨![15872, 14592, 14336, 13312], ![16128, 14848, 14464, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q393 : packedRowUnitsInt r393 = 869152371715953 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r393) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r393) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r393)]
  decide +kernel

private def r394 : FourthWireRow := ⟨![15872, 14592, 14464, 12544], ![16128, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q394 : packedRowUnitsInt r394 = 891142300720313 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r394) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r394) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r394)]
  decide +kernel

private def r395 : FourthWireRow := ⟨![15872, 14848, 13056, 12800], ![16128, 15360, 13312, 12864], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q395 : packedRowUnitsInt r395 = 794323692332883 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r395) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r395) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r395)]
  decide +kernel

private def r396 : FourthWireRow := ⟨![15872, 14848, 13056, 12864], ![16128, 15360, 13312, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q396 : packedRowUnitsInt r396 = 795992782801749 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r396) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r396) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r396)]
  decide +kernel

private def r397 : FourthWireRow := ⟨![15872, 14848, 13056, 12928], ![16128, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q397 : packedRowUnitsInt r397 = 2719373374981144 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r397) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r397) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r397)]
  decide +kernel

private def r398 : FourthWireRow := ⟨![15872, 14848, 13312, 12800], ![16128, 15104, 13568, 12928], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q398 : packedRowUnitsInt r398 = 644103004519518 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r398) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r398) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r398)]
  decide +kernel

private def r399 : FourthWireRow := ⟨![15872, 14848, 13312, 12928], ![16128, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q399 : packedRowUnitsInt r399 = 2555714901193241 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r399) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r399) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r399)]
  decide +kernel

private def r400 : FourthWireRow := ⟨![15872, 14848, 13312, 13056], ![16128, 15104, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q400 : packedRowUnitsInt r400 = 2678954274593873 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r400) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r400) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r400)]
  decide +kernel

private def r401 : FourthWireRow := ⟨![15872, 14848, 13312, 13184], ![16128, 15104, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q401 : packedRowUnitsInt r401 = 2767369426123547 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r401) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r401) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r401)]
  decide +kernel

private def r402 : FourthWireRow := ⟨![15872, 14848, 13568, 12544], ![16128, 15360, 13824, 12672], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q402 : packedRowUnitsInt r402 = 959618107034895 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r402) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r402) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r402)]
  decide +kernel

private def r403 : FourthWireRow := ⟨![15872, 14848, 13568, 12672], ![16128, 15360, 13824, 12736], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q403 : packedRowUnitsInt r403 = 478523584630052 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r403) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r403) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r403)]
  decide +kernel

private def r404 : FourthWireRow := ⟨![15872, 14848, 13568, 12736], ![16128, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q404 : packedRowUnitsInt r404 = 1062944619352522 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r404) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r404) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r404)]
  decide +kernel

private def r405 : FourthWireRow := ⟨![15872, 14848, 13568, 12800], ![16128, 15104, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q405 : packedRowUnitsInt r405 = 1218486320819636 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r405) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r405) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r405)]
  decide +kernel

private def r406 : FourthWireRow := ⟨![15872, 14848, 13568, 13312], ![16128, 15360, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q406 : packedRowUnitsInt r406 = 3985540190354624 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r406) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r406) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r406)]
  decide +kernel

private def r407 : FourthWireRow := ⟨![15872, 14848, 13824, 12800], ![16128, 15104, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q407 : packedRowUnitsInt r407 = 3562420390499671 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r407) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r407) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r407)]
  decide +kernel

private def r408 : FourthWireRow := ⟨![15872, 14848, 13824, 13056], ![16128, 15104, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q408 : packedRowUnitsInt r408 = 3511559338060936 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r408) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r408) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r408)]
  decide +kernel

private def r409 : FourthWireRow := ⟨![15872, 14848, 13824, 13312], ![16128, 15104, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q409 : packedRowUnitsInt r409 = 1915041793204983 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r409) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r409) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r409)]
  decide +kernel

private def r410 : FourthWireRow := ⟨![15872, 14848, 13824, 13568], ![16128, 14976, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q410 : packedRowUnitsInt r410 = 891348909829852 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r410) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r410) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r410)]
  decide +kernel

private def r411 : FourthWireRow := ⟨![15872, 14848, 14208, 12544], ![16128, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q411 : packedRowUnitsInt r411 = 817382123731976 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r411) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r411) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r411)]
  decide +kernel

private def r412 : FourthWireRow := ⟨![15872, 14848, 14336, 12544], ![16128, 15360, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q412 : packedRowUnitsInt r412 = 2212627172803188 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r412) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r412) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r412)]
  decide +kernel

private def r413 : FourthWireRow := ⟨![15872, 14848, 14336, 12800], ![16128, 15104, 14592, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q413 : packedRowUnitsInt r413 = 1322962565714497 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r413) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r413) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r413)]
  decide +kernel

private def r414 : FourthWireRow := ⟨![15872, 14848, 14592, 12544], ![16128, 15104, 14848, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q414 : packedRowUnitsInt r414 = 1077073962825302 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r414) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r414) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r414)]
  decide +kernel

private def r415 : FourthWireRow := ⟨![15872, 15104, 13312, 12800], ![16128, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q415 : packedRowUnitsInt r415 = 3807528825356027 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r415) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r415) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r415)]
  decide +kernel

private def r416 : FourthWireRow := ⟨![15872, 15104, 13312, 13056], ![16128, 15360, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q416 : packedRowUnitsInt r416 = 3952740543089931 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r416) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r416) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r416)]
  decide +kernel

private def r417 : FourthWireRow := ⟨![15872, 15104, 13824, 12800], ![16128, 15360, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q417 : packedRowUnitsInt r417 = 2541534436394994 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r417) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r417) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r417)]
  decide +kernel

private def r418 : FourthWireRow := ⟨![15872, 15104, 13824, 13056], ![16128, 15360, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q418 : packedRowUnitsInt r418 = 1376177887967022 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r418) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r418) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r418)]
  decide +kernel

private def r419 : FourthWireRow := ⟨![15872, 15104, 13952, 12544], ![16128, 15360, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q419 : packedRowUnitsInt r419 = 745576128634012 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r419) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r419) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r419)]
  decide +kernel

private def r420 : FourthWireRow := ⟨![15872, 15104, 14080, 12544], ![16128, 15360, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q420 : packedRowUnitsInt r420 = 1244359736226481 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r420) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r420) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r420)]
  decide +kernel

private def r421 : FourthWireRow := ⟨![15872, 15360, 13056, 12800], ![16384, 15872, 13312, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q421 : packedRowUnitsInt r421 = 3426224416729940 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r421) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r421) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r421)]
  decide +kernel

private def r422 : FourthWireRow := ⟨![15872, 15360, 13056, 12928], ![16384, 15872, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q422 : packedRowUnitsInt r422 = 3485238533269358 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r422) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r422) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r422)]
  decide +kernel

private def r423 : FourthWireRow := ⟨![15872, 15360, 13312, 12800], ![16128, 15616, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q423 : packedRowUnitsInt r423 = 2910095367021852 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r423) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r423) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r423)]
  decide +kernel

private def r424 : FourthWireRow := ⟨![15872, 15360, 13440, 12544], ![16128, 15616, 13568, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q424 : packedRowUnitsInt r424 = 492792023204673 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r424) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r424) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r424)]
  decide +kernel

private def r425 : FourthWireRow := ⟨![15872, 15360, 13568, 12544], ![16128, 15616, 13696, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q425 : packedRowUnitsInt r425 = 413788381782685 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r425) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r425) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r425)]
  decide +kernel

private def r426 : FourthWireRow := ⟨![15872, 15360, 13568, 12800], ![16128, 15616, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q426 : packedRowUnitsInt r426 = 1362375290319987 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r426) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r426) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r426)]
  decide +kernel

private def r427 : FourthWireRow := ⟨![15872, 15360, 13824, 12544], ![16128, 15616, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q427 : packedRowUnitsInt r427 = 1102649252424924 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r427) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r427) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r427)]
  decide +kernel

private def r428 : FourthWireRow := ⟨![15872, 15616, 13312, 12544], ![16128, 15872, 13568, 12800], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q428 : packedRowUnitsInt r428 = 931195358724480 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r428) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r428) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r428)]
  decide +kernel

private def r429 : FourthWireRow := ⟨![15872, 15616, 13312, 12800], ![16128, 15872, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q429 : packedRowUnitsInt r429 = 1192043135559513 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r429) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r429) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r429)]
  decide +kernel

private def r430 : FourthWireRow := ⟨![15872, 15616, 13568, 12544], ![16128, 15872, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q430 : packedRowUnitsInt r430 = 964026344115769 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r430) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r430) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r430)]
  decide +kernel

private def r431 : FourthWireRow := ⟨![16128, 13568, 13056, 12800], ![16384, 13824, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q431 : packedRowUnitsInt r431 = 1078650359363051 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r431) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r431) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r431)]
  decide +kernel

private def r432 : FourthWireRow := ⟨![16128, 13568, 13312, 12800], ![16384, 13824, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q432 : packedRowUnitsInt r432 = 1031691667057713 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r432) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r432) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r432)]
  decide +kernel

private def r433 : FourthWireRow := ⟨![16128, 13568, 13312, 13056], ![16256, 13824, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q433 : packedRowUnitsInt r433 = 277842848851936 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r433) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r433) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r433)]
  decide +kernel

private def r434 : FourthWireRow := ⟨![16128, 13568, 13312, 13184], ![16384, 13824, 13568, 13248], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q434 : packedRowUnitsInt r434 = 215531061534916 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r434) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r434) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r434)]
  decide +kernel

private def r435 : FourthWireRow := ⟨![16128, 13568, 13312, 13248], ![16384, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q435 : packedRowUnitsInt r435 = 1257422379732741 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r435) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r435) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r435)]
  decide +kernel

private def r436 : FourthWireRow := ⟨![16128, 13824, 13056, 12800], ![16384, 14336, 13312, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q436 : packedRowUnitsInt r436 = 2461882596883626 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r436) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r436) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r436)]
  decide +kernel

private def r437 : FourthWireRow := ⟨![16128, 13824, 13312, 12800], ![16384, 14080, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q437 : packedRowUnitsInt r437 = 1102281209726490 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r437) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r437) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r437)]
  decide +kernel

private def r438 : FourthWireRow := ⟨![16128, 13824, 13312, 13056], ![16384, 14080, 13440, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q438 : packedRowUnitsInt r438 = 295938287229246 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r438) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r438) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r438)]
  decide +kernel

private def r439 : FourthWireRow := ⟨![16128, 13824, 13312, 13184], ![16384, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q439 : packedRowUnitsInt r439 = 2395083176470179 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r439) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r439) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r439)]
  decide +kernel

private def r440 : FourthWireRow := ⟨![16128, 13824, 13440, 13056], ![16384, 14080, 13568, 13184], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q440 : packedRowUnitsInt r440 = 237617584999687 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r440) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r440) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r440)]
  decide +kernel

private def r441 : FourthWireRow := ⟨![16128, 13824, 13568, 13056], ![16384, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q441 : packedRowUnitsInt r441 = 4184141873482840 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r441) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r441) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r441)]
  decide +kernel

private def r442 : FourthWireRow := ⟨![16128, 13824, 13568, 13440], ![16384, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q442 : packedRowUnitsInt r442 = 2718400445951906 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r442) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r442) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r442)]
  decide +kernel

private def r443 : FourthWireRow := ⟨![16128, 14080, 13312, 12800], ![16384, 14336, 13568, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q443 : packedRowUnitsInt r443 = 1004980076695978 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r443) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r443) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r443)]
  decide +kernel

private def r444 : FourthWireRow := ⟨![16128, 14080, 13312, 13056], ![16384, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q444 : packedRowUnitsInt r444 = 3993872550989731 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r444) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r444) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r444)]
  decide +kernel

private def r445 : FourthWireRow := ⟨![16128, 14080, 13568, 12800], ![16256, 14336, 13696, 13056], 13⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q445 : packedRowUnitsInt r445 = 223180417922088 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r445) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r445) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r445)]
  decide +kernel

private def r446 : FourthWireRow := ⟨![16128, 14080, 13568, 13056], ![16384, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q446 : packedRowUnitsInt r446 = 3828071124369210 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r446) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r446) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r446)]
  decide +kernel

private def r447 : FourthWireRow := ⟨![16128, 14080, 13696, 12928], ![16384, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q447 : packedRowUnitsInt r447 = 934218250994162 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r447) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r447) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r447)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r384, r385, r386, r387, r388, r389, r390, r391, r392, r393, r394, r395, r396, r397, r398, r399, r400, r401, r402, r403, r404, r405, r406, r407, r408, r409, r410, r411, r412, r413, r414, r415, r416, r417, r418, r419, r420, r421, r422, r423, r424, r425, r426, r427, r428, r429, r430, r431, r432, r433, r434, r435, r436, r437, r438, r439, r440, r441, r442, r443, r444, r445, r446, r447]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 384 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 384).take 64 := by
  have h := decode_archiveBlock 384 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_384_448 :
    (((originalFourthWireRows.drop 384).take 64).map packedRowUnitsInt).sum = 118164335690318553 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q384, q385, q386, q387, q388, q389, q390, q391, q392, q393, q394, q395, q396, q397, q398, q399, q400, q401, q402, q403, q404, q405, q406, q407, q408, q409, q410, q411, q412, q413, q414, q415, q416, q417, q418, q419, q420, q421, q422, q423, q424, q425, q426, q427, q428, q429, q430, q431, q432, q433, q434, q435, q436, q437, q438, q439, q440, q441, q442, q443, q444, q445, q446, q447]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
