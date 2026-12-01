import ImbalancedChen.P1OriginalFourthQ80ArchiveRanges

/-!
The indexed source bytes check the exact packed row literals. One verified
sparse table supplies every derivative index used by these row checks.
-/
namespace ImbalancedChen.P1OriginalFourthManifest58Q80

open P1OriginalFourthIndexedArchive (archiveBlockBytesIndexed)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedArithmeticSoundness (encodeRows)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthQ80SparseLookup (checkSparse)
open P1OriginalFourthQ80ArchiveRanges

private def requests : List (ℕ × ℕ) := [
  (0, 1208925819614629174706176), (189, 1128360361991115921073354), (280, 1091683860714296030697774), (372, 1055914350645853740686691),
  (465, 1021033970569247680855034), (560, 986669919591670769599784), (655, 953528081956198389660948), (701, 937903258753466425447023),
  (752, 920892863602028988988320), (792, 907776611461361409083037), (850, 889101675682575175967917), (884, 878339576081109959038972),
  (949, 858137043745215510660613), (977, 849582086654879534419791), (1049, 827981864008653698703398), (1072, 821200432886962352890181),
  (1150, 798619396630025696615591), (1167, 793781864963024921577999), (1213, 780839663948523240760231), (1253, 769758153691593684679547),
  (1264, 766738487416829867170676), (1304, 755857467027059483376717), (1357, 741677154530479433651686), (1362, 740353140493319421082422),
  (1396, 731411900161101639308440), (1461, 714615095352905803964486), (1462, 714359683669006831163010), (1489, 707497491811665377955959),
  (1561, 689513726463305689215393), (1568, 687789415424879674079720), (1584, 683863966875298937511729), (1662, 665038516431081530304231),
  (1676, 661713435556512206171397), (1679, 661003022674831654735143), (1725, 650202238381229945161240), (1765, 640949295008512185413789),
  (1776, 638427114446681619127375), (1785, 636370634552859635757260), (1816, 629335933618780448831603), (1869, 617481653744944403845928),
  (1874, 616374447544877900000720), (1895, 611744902195686414946293), (1908, 608895680397470007949614), (1973, 594838494497051237137408),
  (1974, 594624663932100943267299), (2001, 588878777750353709256522), (2007, 587609094690256626809620), (2073, 573812701051368746720845),
  (2080, 572367553516694622525540), (2096, 569077248446122057194858), (2120, 564175211290468923382053), (2174, 553290494542126493873727),
  (2188, 550500888699661240896463), (2191, 549904833737727053472606), (2234, 541427491574945364437480), (2277, 533072359375393826432462),
  (2288, 530954389720677030378544), (2297, 529227334427283927255214), (2350, 519162334908078877349937), (2381, 513357843181039948422143),
  (2386, 512427279945735130278428), (2407, 508535916300886925100733), (2468, 497386514040256266850650), (2485, 494319651035346062837861),
  (2486, 494139789693779378433758), (2519, 488237960911570246390307), (2585, 476627562069570815360413), (2587, 476279704792307056808890),
  (2592, 475411074963400534788474), (2632, 468513855077027583724689), (2686, 459346993313143768165900), (2700, 456997126842689381476446),
  (2708, 455659242023823485572658), (2746, 449352566163387336980172), (2789, 442311239431063301191082), (2809, 439070220486243344355989),
  (2830, 435690163743992301978005), (2862, 430584541288833355777687), (2893, 425689707593305210521794), (2919, 421622837837757392626019),
  (2954, 416203036151113143484012), (2980, 412217215625118504548634), (2998, 409477749683043693627066), (3031, 404497406740479834960538),
  (3079, 397349215220117879440090), (3099, 394403972144631249462857), (3104, 393670684464497019932766), (3144, 387847591052447003204926),
  (3207, 378830068239859129346554), (3212, 378122353863446988462663), (3220, 376992425250783233961836), (3258, 371665610162202776933949),
  (3321, 362979375261831726347446), (3335, 361073359464115769227376), (3342, 360123628345179372168365), (3374, 355809654484927499317845),
  (3431, 348236598935789359852417), (3466, 343656095391726742691405), (3492, 340287278301261918548713), (3543, 333761977129117327316456),
  (3591, 327719296640540593805759), (3599, 326721386705290401779593), (3611, 325229415579159302109324), (3656, 319686456081480724167414),
  (3719, 312062282278161287931971), (3732, 310508525949286534755163), (3733, 310389280050249397289010), (3770, 306004530015216227401525),
  (3847, 297048154152769223182858), (3854, 296245088988970811227508), (3869, 294530427115995329902861), (3886, 292597308771613457229909),
  (3978, 282320658030637523334386), (4004, 279472161688604012223731), (4007, 279145050502042718847379), (4103, 268845846244732612912632),
  (4111, 268002152899776902867103), (4123, 266740766046379809021659), (4147, 264232875366108156200377), (4231, 255609597110287294052807),
  (4244, 254296227864345032250280), (4245, 254195432296942782095759), (4289, 249793161097366789680516), (4359, 242919929011358264789699),
  (4366, 242241303715227959158851), (4381, 240792382056637098493993), (4433, 235824731786435000079787), (4490, 230476768897667718039282),
  (4519, 227794409959180306999308), (4579, 222326005488010315725974), (4615, 219096926386778034376064), (4623, 218384591009005010932000),
  (4659, 215202464456182806889707), (4727, 209295022278486317101605), (4743, 207924424297617744564067), (4757, 206731151461619062549518),
  (4801, 203017060240083763889874), (4871, 197220046059015598502941), (4878, 196647804792990857018550), (4893, 195426100026643746495835),
  (4945, 191238303051995654992487), (5002, 186731431858067795093099), (5030, 184549131838005501600201), (5031, 184471574424461951308127),
  (5091, 179865913704787177062057), (5135, 176547573644421187776565), (5171, 173869295993607973652240), (5185, 172836590685608957817581),
  (5239, 168899251304377700711989), (5269, 166743084697780986023051), (5313, 163620590176997761489856), (5342, 161588263013249039708314),
  (5390, 158268738576359706255716), (5405, 157242623452845497986982), (5457, 153726406557052856537077), (5542, 148113800156407138228420),
  (5543, 148048754173861277706634), (5603, 144187338407716578051587), (5664, 140344009565552176683092), (5683, 139163667708299287147735),
  (5697, 138298992682071905819930), (5751, 135003641736631672465433), (5825, 130589197828279120447041), (5854, 128890738517243261482236),
  (5902, 126117973822685977000467), (5969, 122326837335390145672931), (5995, 120880185541643334087906), (6054, 117647597637615528501663),
  (6115, 114377753893923758589603), (6176, 111180264952267380835532), (6209, 109480223468959685167930), (6263, 106742805561926931220056),
  (6336, 103128750421714785520883), (6366, 101671967653867695054265), (6414, 99375129332461330124949), (6507, 95042380164078784614401),
  (6566, 92372541410339886866095), (6591, 91259447783702578076972), (6688, 87041591478636706378430), (6721, 85642763234636295952097),
  (6848, 80426742395343306475882), (6878, 79232781436146931809388), (7006, 74298550366034736674795), (7019, 73811712542892719267092),
  (7200, 67300019950015564394435), (7360, 61946113374747963628461), (7420, 60032557224471974638632), (7531, 56624259229039843833653),
  (7835, 48132857866887727971962), (7872, 47180665771724175339836) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r0 : FourthWireRow := ⟨![27392, 25856, 18304, 14336], ![27648, 25984, 18432, 14592], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q0 : packedUnits r0 = 28386009022793705 :=
  rowCheck_sound requests requests_checked r0 (by decide +kernel)

private def r1 : FourthWireRow := ⟨![27392, 25856, 18304, 14592], ![27648, 25984, 18432, 14848], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1 : packedUnits r1 = 26696057988605825 :=
  rowCheck_sound requests requests_checked r1 (by decide +kernel)

private def r2 : FourthWireRow := ⟨![27392, 25856, 18304, 14848], ![27648, 25984, 18432, 15104], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q2 : packedUnits r2 = 24990845712334360 :=
  rowCheck_sound requests requests_checked r2 (by decide +kernel)

private def r3 : FourthWireRow := ⟨![27392, 25856, 18304, 15104], ![27648, 25984, 18432, 15360], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q3 : packedUnits r3 = 23266378001732955 :=
  rowCheck_sound requests requests_checked r3 (by decide +kernel)

private def r4 : FourthWireRow := ⟨![27392, 25856, 18304, 15360], ![27648, 25984, 18432, 15616], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q4 : packedUnits r4 = 21518539916150883 :=
  rowCheck_sound requests requests_checked r4 (by decide +kernel)

private def r5 : FourthWireRow := ⟨![27392, 25856, 18304, 15616], ![27648, 25984, 18432, 15872], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q5 : packedUnits r5 = 19743067834851772 :=
  rowCheck_sound requests requests_checked r5 (by decide +kernel)

private def r6 : FourthWireRow := ⟨![27392, 25856, 18304, 15872], ![27648, 25984, 18432, 16128], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q6 : packedUnits r6 = 18460378827197073 :=
  rowCheck_sound requests requests_checked r6 (by decide +kernel)

private def r7 : FourthWireRow := ⟨![27392, 25856, 18304, 16128], ![27648, 25984, 18432, 16384], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q7 : packedUnits r7 = 19098556592783823 :=
  rowCheck_sound requests requests_checked r7 (by decide +kernel)

private def r8 : FourthWireRow := ⟨![27392, 25856, 18304, 16384], ![27648, 25984, 18432, 16640], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q8 : packedUnits r8 = 19739752402474261 :=
  rowCheck_sound requests requests_checked r8 (by decide +kernel)

private def r9 : FourthWireRow := ⟨![27392, 25856, 18304, 16640], ![27648, 25984, 18432, 16896], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q9 : packedUnits r9 = 20384515259504694 :=
  rowCheck_sound requests requests_checked r9 (by decide +kernel)

private def r10 : FourthWireRow := ⟨![27392, 25856, 18304, 16896], ![27648, 25984, 18432, 17152], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q10 : packedUnits r10 = 21033387554184101 :=
  rowCheck_sound requests requests_checked r10 (by decide +kernel)

private def r11 : FourthWireRow := ⟨![27392, 25856, 18304, 17152], ![27648, 25984, 18432, 17408], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q11 : packedUnits r11 = 21686906775964961 :=
  rowCheck_sound requests requests_checked r11 (by decide +kernel)

private def r12 : FourthWireRow := ⟨![27392, 25856, 18304, 17408], ![27648, 25984, 18432, 17664], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q12 : packedUnits r12 = 22345607145444714 :=
  rowCheck_sound requests requests_checked r12 (by decide +kernel)

private def r13 : FourthWireRow := ⟨![27392, 25856, 18304, 17664], ![27648, 25984, 18432, 17920], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q13 : packedUnits r13 = 23010021178832454 :=
  rowCheck_sound requests requests_checked r13 (by decide +kernel)

private def r14 : FourthWireRow := ⟨![27392, 25856, 18304, 17920], ![27648, 25984, 18432, 18176], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q14 : packedUnits r14 = 23680681196346096 :=
  rowCheck_sound requests requests_checked r14 (by decide +kernel)

private def r15 : FourthWireRow := ⟨![27392, 25856, 18304, 18176], ![27648, 26112, 18432, 18304], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q15 : packedUnits r15 = 24237233980689091 :=
  rowCheck_sound requests requests_checked r15 (by decide +kernel)

private def r16 : FourthWireRow := ⟨![27392, 25856, 18432, 8064], ![27648, 26112, 18560, 8192], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q16 : packedUnits r16 = 1269227192909768 :=
  rowCheck_sound requests requests_checked r16 (by decide +kernel)

private def r17 : FourthWireRow := ⟨![27392, 25856, 18432, 8192], ![27648, 26112, 18688, 8320], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q17 : packedUnits r17 = 3296492517108479 :=
  rowCheck_sound requests requests_checked r17 (by decide +kernel)

private def r18 : FourthWireRow := ⟨![27392, 25856, 18432, 8320], ![27648, 26112, 18688, 8448], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q18 : packedUnits r18 = 3920782588665392 :=
  rowCheck_sound requests requests_checked r18 (by decide +kernel)

private def r19 : FourthWireRow := ⟨![27392, 25856, 18432, 8448], ![27648, 26112, 18688, 8576], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q19 : packedUnits r19 = 4617662311678030 :=
  rowCheck_sound requests requests_checked r19 (by decide +kernel)

private def r20 : FourthWireRow := ⟨![27392, 25856, 18432, 8576], ![27648, 26112, 18688, 8640], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q20 : packedUnits r20 = 2705081467445335 :=
  rowCheck_sound requests requests_checked r20 (by decide +kernel)

private def r21 : FourthWireRow := ⟨![27392, 25856, 18432, 8640], ![27648, 26112, 18688, 8704], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q21 : packedUnits r21 = 2912550026915419 :=
  rowCheck_sound requests requests_checked r21 (by decide +kernel)

private def r22 : FourthWireRow := ⟨![27392, 25856, 18432, 8704], ![27648, 26112, 18688, 8768], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q22 : packedUnits r22 = 3130016014725062 :=
  rowCheck_sound requests requests_checked r22 (by decide +kernel)

private def r23 : FourthWireRow := ⟨![27392, 25856, 18432, 8768], ![27648, 26112, 18688, 8832], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q23 : packedUnits r23 = 3356132232658822 :=
  rowCheck_sound requests requests_checked r23 (by decide +kernel)

private def r24 : FourthWireRow := ⟨![27392, 25856, 18432, 8832], ![27648, 26112, 18688, 8896], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q24 : packedUnits r24 = 3593871818090255 :=
  rowCheck_sound requests requests_checked r24 (by decide +kernel)

private def r25 : FourthWireRow := ⟨![27392, 25856, 18432, 8896], ![27648, 26112, 18688, 8960], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q25 : packedUnits r25 = 3840319050137602 :=
  rowCheck_sound requests requests_checked r25 (by decide +kernel)

private def r26 : FourthWireRow := ⟨![27392, 25856, 18432, 8960], ![27648, 26112, 18688, 9024], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q26 : packedUnits r26 = 4097041610947776 :=
  rowCheck_sound requests requests_checked r26 (by decide +kernel)

private def r27 : FourthWireRow := ⟨![27392, 25856, 18432, 9024], ![27648, 26112, 18688, 9088], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q27 : packedUnits r27 = 4364130922978692 :=
  rowCheck_sound requests requests_checked r27 (by decide +kernel)

private def r28 : FourthWireRow := ⟨![27392, 25856, 18432, 9088], ![27648, 26112, 18688, 9152], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q28 : packedUnits r28 = 4641671208646774 :=
  rowCheck_sound requests requests_checked r28 (by decide +kernel)

private def r29 : FourthWireRow := ⟨![27392, 25856, 18432, 9152], ![27648, 26112, 18688, 9216], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q29 : packedUnits r29 = 4929738887927269 :=
  rowCheck_sound requests requests_checked r29 (by decide +kernel)

private def r30 : FourthWireRow := ⟨![27392, 25856, 18432, 9216], ![27648, 26112, 18688, 9280], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q30 : packedUnits r30 = 5228401949485696 :=
  rowCheck_sound requests requests_checked r30 (by decide +kernel)

private def r31 : FourthWireRow := ⟨![27392, 25856, 18432, 9280], ![27648, 26112, 18688, 9344], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q31 : packedUnits r31 = 5537719295254149 :=
  rowCheck_sound requests requests_checked r31 (by decide +kernel)

private def r32 : FourthWireRow := ⟨![27392, 25856, 18432, 9344], ![27648, 26112, 18688, 9408], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q32 : packedUnits r32 = 5857740058494951 :=
  rowCheck_sound requests requests_checked r32 (by decide +kernel)

private def r33 : FourthWireRow := ⟨![27392, 25856, 18432, 9408], ![27648, 26112, 18688, 9472], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q33 : packedUnits r33 = 6190937791282907 :=
  rowCheck_sound requests requests_checked r33 (by decide +kernel)

private def r34 : FourthWireRow := ⟨![27392, 25856, 18432, 9472], ![27648, 26112, 18688, 9536], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q34 : packedUnits r34 = 6535133487977433 :=
  rowCheck_sound requests requests_checked r34 (by decide +kernel)

private def r35 : FourthWireRow := ⟨![27392, 25856, 18432, 9536], ![27648, 26112, 18688, 9600], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q35 : packedUnits r35 = 6887685278898785 :=
  rowCheck_sound requests requests_checked r35 (by decide +kernel)

private def r36 : FourthWireRow := ⟨![27392, 25856, 18432, 9600], ![27648, 26112, 18688, 9664], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q36 : packedUnits r36 = 7256609402229356 :=
  rowCheck_sound requests requests_checked r36 (by decide +kernel)

private def r37 : FourthWireRow := ⟨![27392, 25856, 18432, 9664], ![27648, 26112, 18688, 9728], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q37 : packedUnits r37 = 7633902814121547 :=
  rowCheck_sound requests requests_checked r37 (by decide +kernel)

private def r38 : FourthWireRow := ⟨![27392, 25856, 18432, 9728], ![27648, 26112, 18560, 9792], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q38 : packedUnits r38 = 4040305011048741 :=
  rowCheck_sound requests requests_checked r38 (by decide +kernel)

private def r39 : FourthWireRow := ⟨![27392, 25856, 18432, 9792], ![27648, 26112, 18560, 9856], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q39 : packedUnits r39 = 4243003497592553 :=
  rowCheck_sound requests requests_checked r39 (by decide +kernel)

private def r40 : FourthWireRow := ⟨![27392, 25856, 18432, 9856], ![27648, 26112, 18560, 9920], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q40 : packedUnits r40 = 4453023462427460 :=
  rowCheck_sound requests requests_checked r40 (by decide +kernel)

private def r41 : FourthWireRow := ⟨![27392, 25856, 18432, 9920], ![27648, 26112, 18560, 9984], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q41 : packedUnits r41 = 4668812671432705 :=
  rowCheck_sound requests requests_checked r41 (by decide +kernel)

private def r42 : FourthWireRow := ⟨![27392, 25856, 18432, 9984], ![27648, 26112, 18560, 10048], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q42 : packedUnits r42 = 4892158951807409 :=
  rowCheck_sound requests requests_checked r42 (by decide +kernel)

private def r43 : FourthWireRow := ⟨![27392, 25856, 18432, 10048], ![27648, 26112, 18560, 10112], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q43 : packedUnits r43 = 5121361161374588 :=
  rowCheck_sound requests requests_checked r43 (by decide +kernel)

private def r44 : FourthWireRow := ⟨![27392, 25856, 18432, 10112], ![27648, 26112, 18560, 10176], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q44 : packedUnits r44 = 5356378309545305 :=
  rowCheck_sound requests requests_checked r44 (by decide +kernel)

private def r45 : FourthWireRow := ⟨![27392, 25856, 18432, 10176], ![27648, 26112, 18560, 10240], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q45 : packedUnits r45 = 5599212112737181 :=
  rowCheck_sound requests requests_checked r45 (by decide +kernel)

private def r46 : FourthWireRow := ⟨![27392, 25856, 18432, 10240], ![27648, 26112, 18560, 10304], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q46 : packedUnits r46 = 5850051986366295 :=
  rowCheck_sound requests requests_checked r46 (by decide +kernel)

private def r47 : FourthWireRow := ⟨![27392, 25856, 18432, 10304], ![27648, 26112, 18560, 10368], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q47 : packedUnits r47 = 6106866816757354 :=
  rowCheck_sound requests requests_checked r47 (by decide +kernel)

private def r48 : FourthWireRow := ⟨![27392, 25856, 18432, 10368], ![27648, 26112, 18560, 10432], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q48 : packedUnits r48 = 6371899370091599 :=
  rowCheck_sound requests requests_checked r48 (by decide +kernel)

private def r49 : FourthWireRow := ⟨![27392, 25856, 18432, 10432], ![27648, 26112, 18560, 10496], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q49 : packedUnits r49 = 6645343014656053 :=
  rowCheck_sound requests requests_checked r49 (by decide +kernel)

private def r50 : FourthWireRow := ⟨![27392, 25856, 18432, 10496], ![27648, 26112, 18560, 10560], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q50 : packedUnits r50 = 6924891373039068 :=
  rowCheck_sound requests requests_checked r50 (by decide +kernel)

private def r51 : FourthWireRow := ⟨![27392, 25856, 18432, 10560], ![27648, 26112, 18560, 10624], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q51 : packedUnits r51 = 7213051241991899 :=
  rowCheck_sound requests requests_checked r51 (by decide +kernel)

private def r52 : FourthWireRow := ⟨![27392, 25856, 18432, 10624], ![27648, 26112, 18560, 10688], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q52 : packedUnits r52 = 7510018312726832 :=
  rowCheck_sound requests requests_checked r52 (by decide +kernel)

private def r53 : FourthWireRow := ⟨![27392, 25856, 18432, 10688], ![27648, 26112, 18560, 10752], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q53 : packedUnits r53 = 7815992249789787 :=
  rowCheck_sound requests requests_checked r53 (by decide +kernel)

private def r54 : FourthWireRow := ⟨![27392, 25856, 18432, 10752], ![27648, 26112, 18560, 10816], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q54 : packedUnits r54 = 8128255054594352 :=
  rowCheck_sound requests requests_checked r54 (by decide +kernel)

private def r55 : FourthWireRow := ⟨![27392, 25856, 18432, 10816], ![27648, 26112, 18560, 10880], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q55 : packedUnits r55 = 8449708804738828 :=
  rowCheck_sound requests requests_checked r55 (by decide +kernel)

private def r56 : FourthWireRow := ⟨![27392, 25856, 18432, 10880], ![27648, 26112, 18560, 10944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q56 : packedUnits r56 = 8780553113799695 :=
  rowCheck_sound requests requests_checked r56 (by decide +kernel)

private def r57 : FourthWireRow := ⟨![27392, 25856, 18432, 10944], ![27648, 26112, 18560, 11008], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q57 : packedUnits r57 = 9120991127031490 :=
  rowCheck_sound requests requests_checked r57 (by decide +kernel)

private def r58 : FourthWireRow := ⟨![27392, 25856, 18432, 11008], ![27648, 26112, 18560, 11072], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q58 : packedUnits r58 = 9471229529424340 :=
  rowCheck_sound requests requests_checked r58 (by decide +kernel)

private def r59 : FourthWireRow := ⟨![27392, 25856, 18432, 11072], ![27648, 25984, 18560, 11136], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q59 : packedUnits r59 = 4938182016907233 :=
  rowCheck_sound requests requests_checked r59 (by decide +kernel)

private def r60 : FourthWireRow := ⟨![27392, 25856, 18432, 11136], ![27648, 25984, 18560, 11200], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q60 : packedUnits r60 = 5124263453916630 :=
  rowCheck_sound requests requests_checked r60 (by decide +kernel)

private def r61 : FourthWireRow := ⟨![27392, 25856, 18432, 11200], ![27648, 25984, 18560, 11264], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q61 : packedUnits r61 = 5313679026930171 :=
  rowCheck_sound requests requests_checked r61 (by decide +kernel)

private def r62 : FourthWireRow := ⟨![27392, 25856, 18432, 11264], ![27648, 25984, 18560, 11328], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q62 : packedUnits r62 = 5508304905377610 :=
  rowCheck_sound requests requests_checked r62 (by decide +kernel)

private def r63 : FourthWireRow := ⟨![27392, 25856, 18432, 11328], ![27648, 26112, 18560, 11392], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q63 : packedUnits r63 = 11360528640314310 :=
  rowCheck_sound requests requests_checked r63 (by decide +kernel)

private def archivedRows : List FourthWireRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem indexedBytes_eq : encodeRows archivedRows = archiveBlockBytesIndexed 870256 64 := by
  decide +kernel

theorem units_870256_870320 : unitsAt 870256 64 = 629088852534889755 := by
  apply unitsAt_eq_of_encode 870256 64 archivedRows indexedBytes_eq
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63]
  norm_num

end ImbalancedChen.P1OriginalFourthManifest58Q80
