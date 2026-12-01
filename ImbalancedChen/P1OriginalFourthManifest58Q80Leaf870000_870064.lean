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
  (0, 1208925819614629174706176), (44, 1189618290276415972599218), (96, 1167238913903248494518667), (145, 1146574499185400253095319),
  (182, 1131236762028344112449719), (184, 1130414116459171136474754), (187, 1129181374009532380829367), (210, 1119778985796968694549327),
  (274, 1094061746644493262826383), (335, 1070145458177564618098671), (340, 1068210313985676860075914), (364, 1058973985613790830755457),
  (377, 1054006908831907326264919), (379, 1053244969819058704827327), (455, 1024724676794164267354062), (502, 1007501136409616358392522),
  (547, 991298923823626321242983), (552, 989515820503073687372041), (640, 958682017967002665609128), (667, 949425896805725594262697),
  (729, 928523974529641960209781), (735, 926526909965326634721990), (798, 905825994272144977042184), (819, 899033030796562844527917),
  (830, 895495916746022090707528), (835, 893892906776358055659277), (909, 870512072663814359787085), (959, 855071610193703139879104),
  (1001, 842318793150783146553039), (1008, 840212314470043705368925), (1024, 835417682345575783341892), (1094, 814766667424412748860205),
  (1095, 814475442312106085729241), (1124, 806075661182549939930260), (1184, 788973894940893437444037), (1188, 787846880137937923437873),
  (1223, 778054358736599257436779), (1273, 764276677591973574241137), (1283, 761550609563915372343074), (1292, 759105463242047339563999),
  (1364, 739824193051657357691804), (1427, 723352958962721837927491), (1456, 715893506202580580169183), (1463, 714104362058338251493579),
  (1477, 710539295953372836079462), (1548, 692727261319065761527487), (1551, 691984376027009861909926), (1635, 671497127421554045069520),
  (1639, 670536457555683787273907), (1642, 669816833765258061603758), (1675, 661950404612036875602762), (1728, 649503810890388699147404),
  (1737, 647412881154734445359639), (1818, 628884661027084002672790), (1849, 621929570076879429624541), (1878, 615490051873317528684272),
  (1910, 608458465799140599251604), (1929, 604319851752256664823125), (2002, 588666983244932229519044), (2067, 575054141194868073268392),
  (2086, 571131591138294774723674), (2095, 569282368629495415991696), (2127, 562752959119092009759181), (2190, 550103451501328066845303),
  (2292, 530186163153776171333050), (2298, 529035762368223852375008), (2329, 523128902393003936994666), (2382, 513171605588599730113494),
  (2516, 488771806247228382718705), (2522, 487704650111651328665886), (2536, 485222916788720009912938), (2579, 477672525863636745474859),
  (2639, 467316253213165741892737), (2740, 450343079768472732062856), (2748, 449022832632047760789654), (2757, 447541734319306145377862),
  (2780, 443776715695121158059159), (2878, 428051914645222586894271), (2965, 414512555541899340489527), (2969, 413899354334270114454998),
  (2986, 411302253601295299271141), (2999, 409326033179397436933594), (3086, 396316174763002499112823), (3123, 390895163737234984709259),
  (3188, 381530007723369714667130), (3197, 380248988422121339217420), (3204, 379255255048701809512733), (3248, 373060967282954739144951),
  (3324, 362570206210869386414560), (3414, 350480442258229706070684), (3416, 350215811366337465410835), (3445, 346398091240954109504180),
  (3503, 338870625152001249167083), (3532, 335160189296985935256815), (3568, 330602894982610836244082), (3636, 322139911255849955314015),
  (3650, 320420805990385956423080), (3692, 315310531801263550935497), (3764, 306711965132013618166336), (3769, 306122339323611193383246),
  (3863, 295215280351060927843888), (3890, 292144020994449494170868), (3946, 285860026302010791793562), (3979, 282210650454592702229619),
  (4013, 278491793746639392626187), (4033, 276323541448950947093086), (4096, 269585900055344022090766), (4137, 265275424738044269082363),
  (4171, 261744705272821101306959), (4207, 258049105297943816668132), (4215, 257233792344690452488013), (4310, 247714491087297295275451),
  (4336, 245160778976779118492712), (4390, 239926471168627305468534), (4451, 234124980253973219353493), (4458, 233466697085303867643072),
  (4475, 231874350266200850354704), (4582, 222055436401514176244423), (4594, 220975855082838424325398), (4612, 219364541576557619299852),
  (4650, 215994421466005968444858), (4739, 208266386814874584013766), (4751, 207241869968444432033127), (4834, 200267209781059124808552),
  (4886, 195995461904424253185614), (4891, 195588638055730636478257), (4917, 193484153846140986316799), (5034, 184239059713254043267144),
  (5036, 184084181104455269091094), (5053, 182771941683219110841033), (5093, 179714000823621535902724), (5179, 173278574556346276382429),
  (5187, 172689463794997160438908), (5192, 172322085857285809034912), (5325, 162777165598855895512684), (5332, 162286774313367316539734),
  (5341, 161658005899730597684076), (5359, 160406304898789016110074), (5474, 152590564328381905286074), (5495, 151196700847881793621749),
  (5497, 151064482354074076058124), (5618, 143234603603449343103363), (5625, 142791708426578554247879), (5632, 142349901322925189184556),
  (5655, 140905884334068946641711), (5764, 134219693219415071417533), (5772, 133739059625255250691401), (5778, 133379480356448923493514),
  (5816, 131119894162657952908791), (5912, 125546305505007498532311), (5914, 125432218406029549510736), (5934, 124295854767198121217419),
  (6057, 117485075984330382026699), (6063, 117160565721512819552900), (6091, 115655550965636289637483), (6144, 112848685607236742176147),
  (6203, 109787780420596816011197), (6216, 109122269878684977794000), (6251, 107346381554926691549244), (6351, 102398303676546782548246),
  (6370, 101478970245988177805758), (6483, 96145835959202579841133), (6501, 95317294366395326523717), (6528, 94085147282323025114247),
  (6579, 91792389532535035673627), (6653, 88545125410452307497221), (6687, 87084264076153423577550), (6807, 82081908059597462399260),
  (6832, 81069430185181122596728), (6916, 77741028895059824744543), (6964, 75889296169822486350453), (7013, 74036083069332043950694),
  (7123, 70009980017125863757228), (7264, 65114067792664985731630), (7350, 62269971413032057402163), (7448, 59156786822268658952821),
  (7696, 51865565722494475380514), (7783, 49500296614660561959590), (8128, 41053439694923470671897) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r0 : FourthWireRow := ⟨![27392, 25856, 17792, 12544], ![27520, 26112, 17920, 12672], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q0 : packedUnits r0 = 13784889697365180 :=
  rowCheck_sound requests requests_checked r0 (by decide +kernel)

private def r1 : FourthWireRow := ⟨![27392, 25856, 17792, 12672], ![27520, 26112, 17920, 12800], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1 : packedUnits r1 = 13567204725382189 :=
  rowCheck_sound requests requests_checked r1 (by decide +kernel)

private def r2 : FourthWireRow := ⟨![27392, 25856, 17792, 12800], ![27648, 25984, 17920, 13056], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q2 : packedUnits r2 = 25677130978538509 :=
  rowCheck_sound requests requests_checked r2 (by decide +kernel)

private def r3 : FourthWireRow := ⟨![27392, 25856, 17792, 13056], ![27648, 25984, 17920, 13312], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q3 : packedUnits r3 = 26106381611044986 :=
  rowCheck_sound requests requests_checked r3 (by decide +kernel)

private def r4 : FourthWireRow := ⟨![27392, 25856, 17792, 13312], ![27648, 25984, 17920, 13568], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q4 : packedUnits r4 = 26538556156288125 :=
  rowCheck_sound requests requests_checked r4 (by decide +kernel)

private def r5 : FourthWireRow := ⟨![27392, 25856, 17792, 13568], ![27648, 25984, 17920, 13824], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q5 : packedUnits r5 = 26973987658015095 :=
  rowCheck_sound requests requests_checked r5 (by decide +kernel)

private def r6 : FourthWireRow := ⟨![27392, 25856, 17792, 13824], ![27648, 25984, 17920, 14080], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q6 : packedUnits r6 = 27256355425128013 :=
  rowCheck_sound requests requests_checked r6 (by decide +kernel)

private def r7 : FourthWireRow := ⟨![27392, 25856, 17792, 15616], ![27648, 25984, 17920, 15872], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q7 : packedUnits r7 = 16239882227953256 :=
  rowCheck_sound requests requests_checked r7 (by decide +kernel)

private def r8 : FourthWireRow := ⟨![27392, 25856, 17792, 16128], ![27648, 26112, 17920, 16384], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q8 : packedUnits r8 = 29492353066150018 :=
  rowCheck_sound requests requests_checked r8 (by decide +kernel)

private def r9 : FourthWireRow := ⟨![27392, 25856, 17792, 16384], ![27648, 26112, 17920, 16640], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q9 : packedUnits r9 = 30744220313039068 :=
  rowCheck_sound requests requests_checked r9 (by decide +kernel)

private def r10 : FourthWireRow := ⟨![27392, 25856, 17792, 16640], ![27648, 25984, 17920, 16896], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q10 : packedUnits r10 = 15575932818810189 :=
  rowCheck_sound requests requests_checked r10 (by decide +kernel)

private def r11 : FourthWireRow := ⟨![27392, 25856, 17792, 16896], ![27648, 25984, 17920, 17152], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q11 : packedUnits r11 = 16209668707337357 :=
  rowCheck_sound requests requests_checked r11 (by decide +kernel)

private def r12 : FourthWireRow := ⟨![27392, 25856, 17792, 17152], ![27648, 25984, 17920, 17408], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q12 : packedUnits r12 = 16845841849120197 :=
  rowCheck_sound requests requests_checked r12 (by decide +kernel)

private def r13 : FourthWireRow := ⟨![27392, 25856, 17792, 17408], ![27648, 25984, 17920, 17664], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q13 : packedUnits r13 = 17484977432009415 :=
  rowCheck_sound requests requests_checked r13 (by decide +kernel)

private def r14 : FourthWireRow := ⟨![27392, 25856, 17792, 17664], ![27648, 26112, 17920, 17792], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q14 : packedUnits r14 = 18501875792902571 :=
  rowCheck_sound requests requests_checked r14 (by decide +kernel)

private def r15 : FourthWireRow := ⟨![27392, 25856, 17920, 8192], ![27648, 26112, 18176, 8320], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q15 : packedUnits r15 = 2484180231942651 :=
  rowCheck_sound requests requests_checked r15 (by decide +kernel)

private def r16 : FourthWireRow := ⟨![27392, 25856, 17920, 8320], ![27648, 26112, 18176, 8448], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q16 : packedUnits r16 = 2985765173357927 :=
  rowCheck_sound requests requests_checked r16 (by decide +kernel)

private def r17 : FourthWireRow := ⟨![27392, 25856, 17920, 8448], ![27648, 26112, 18176, 8576], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q17 : packedUnits r17 = 3552225732797555 :=
  rowCheck_sound requests requests_checked r17 (by decide +kernel)

private def r18 : FourthWireRow := ⟨![27392, 25856, 17920, 8576], ![27648, 26112, 18176, 8640], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q18 : packedUnits r18 = 2099196978003854 :=
  rowCheck_sound requests requests_checked r18 (by decide +kernel)

private def r19 : FourthWireRow := ⟨![27392, 25856, 17920, 8640], ![27648, 26112, 18176, 8704], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q19 : packedUnits r19 = 2270248819310420 :=
  rowCheck_sound requests requests_checked r19 (by decide +kernel)

private def r20 : FourthWireRow := ⟨![27392, 25856, 17920, 8704], ![27648, 26112, 18176, 8768], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q20 : packedUnits r20 = 2449780342439055 :=
  rowCheck_sound requests requests_checked r20 (by decide +kernel)

private def r21 : FourthWireRow := ⟨![27392, 25856, 17920, 8768], ![27648, 26112, 18176, 8832], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q21 : packedUnits r21 = 2637874068966526 :=
  rowCheck_sound requests requests_checked r21 (by decide +kernel)

private def r22 : FourthWireRow := ⟨![27392, 25856, 17920, 8832], ![27648, 26112, 18176, 8896], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q22 : packedUnits r22 = 2834938811879924 :=
  rowCheck_sound requests requests_checked r22 (by decide +kernel)

private def r23 : FourthWireRow := ⟨![27392, 25856, 17920, 8896], ![27648, 26112, 18176, 8960], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q23 : packedUnits r23 = 3040691243679385 :=
  rowCheck_sound requests requests_checked r23 (by decide +kernel)

private def r24 : FourthWireRow := ⟨![27392, 25856, 17920, 8960], ![27648, 26112, 18176, 9024], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q24 : packedUnits r24 = 3255778054396767 :=
  rowCheck_sound requests requests_checked r24 (by decide +kernel)

private def r25 : FourthWireRow := ⟨![27392, 25856, 17920, 9024], ![27648, 26112, 18176, 9088], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q25 : packedUnits r25 = 3479251705226687 :=
  rowCheck_sound requests requests_checked r25 (by decide +kernel)

private def r26 : FourthWireRow := ⟨![27392, 25856, 17920, 9088], ![27648, 26112, 18176, 9152], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q26 : packedUnits r26 = 3712139778945961 :=
  rowCheck_sound requests requests_checked r26 (by decide +kernel)

private def r27 : FourthWireRow := ⟨![27392, 25856, 17920, 9152], ![27648, 26112, 18176, 9216], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q27 : packedUnits r27 = 3954685673620363 :=
  rowCheck_sound requests requests_checked r27 (by decide +kernel)

private def r28 : FourthWireRow := ⟨![27392, 25856, 17920, 9216], ![27648, 26112, 18176, 9280], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q28 : packedUnits r28 = 4206217236428839 :=
  rowCheck_sound requests requests_checked r28 (by decide +kernel)

private def r29 : FourthWireRow := ⟨![27392, 25856, 17920, 9280], ![27648, 26112, 18176, 9344], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q29 : packedUnits r29 = 4467787099788412 :=
  rowCheck_sound requests requests_checked r29 (by decide +kernel)

private def r30 : FourthWireRow := ⟨![27392, 25856, 17920, 9344], ![27648, 26112, 18048, 9472], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q30 : packedUnits r30 = 4698217540152959 :=
  rowCheck_sound requests requests_checked r30 (by decide +kernel)

private def r31 : FourthWireRow := ⟨![27392, 25856, 17920, 9472], ![27648, 26112, 18048, 9600], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q31 : packedUnits r31 = 5266616110321495 :=
  rowCheck_sound requests requests_checked r31 (by decide +kernel)

private def r32 : FourthWireRow := ⟨![27392, 25856, 17920, 9600], ![27648, 26112, 18048, 9728], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q32 : packedUnits r32 = 5875334199248982 :=
  rowCheck_sound requests requests_checked r32 (by decide +kernel)

private def r33 : FourthWireRow := ⟨![27392, 25856, 17920, 9728], ![27648, 26112, 18048, 9792], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q33 : packedUnits r33 = 3273179365936288 :=
  rowCheck_sound requests requests_checked r33 (by decide +kernel)

private def r34 : FourthWireRow := ⟨![27392, 25856, 17920, 9792], ![27648, 26112, 18048, 9856], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q34 : packedUnits r34 = 3444482973477513 :=
  rowCheck_sound requests requests_checked r34 (by decide +kernel)

private def r35 : FourthWireRow := ⟨![27392, 25856, 17920, 9856], ![27648, 26112, 18048, 9920], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q35 : packedUnits r35 = 3621929616196140 :=
  rowCheck_sound requests requests_checked r35 (by decide +kernel)

private def r36 : FourthWireRow := ⟨![27392, 25856, 17920, 9920], ![27648, 26112, 18048, 9984], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q36 : packedUnits r36 = 3804251399361947 :=
  rowCheck_sound requests requests_checked r36 (by decide +kernel)

private def r37 : FourthWireRow := ⟨![27392, 25856, 17920, 9984], ![27648, 26112, 18048, 10048], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q37 : packedUnits r37 = 3993027081673037 :=
  rowCheck_sound requests requests_checked r37 (by decide +kernel)

private def r38 : FourthWireRow := ⟨![27392, 25856, 17920, 10048], ![27648, 26112, 18048, 10112], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q38 : packedUnits r38 = 4186772036755238 :=
  rowCheck_sound requests requests_checked r38 (by decide +kernel)

private def r39 : FourthWireRow := ⟨![27392, 25856, 17920, 10112], ![27648, 25984, 18048, 10240], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q39 : packedUnits r39 = 4314902016832806 :=
  rowCheck_sound requests requests_checked r39 (by decide +kernel)

private def r40 : FourthWireRow := ⟨![27392, 25856, 17920, 10240], ![27648, 25984, 18048, 10368], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q40 : packedUnits r40 = 4727785525364694 :=
  rowCheck_sound requests requests_checked r40 (by decide +kernel)

private def r41 : FourthWireRow := ⟨![27392, 25856, 17920, 10368], ![27648, 25984, 18048, 10496], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q41 : packedUnits r41 = 5166895837631895 :=
  rowCheck_sound requests requests_checked r41 (by decide +kernel)

private def r42 : FourthWireRow := ⟨![27392, 25856, 17920, 10496], ![27648, 25984, 18048, 10624], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q42 : packedUnits r42 = 5630739825190033 :=
  rowCheck_sound requests requests_checked r42 (by decide +kernel)

private def r43 : FourthWireRow := ⟨![27392, 25856, 17920, 10624], ![27648, 25984, 18048, 10752], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q43 : packedUnits r43 = 6121924340125221 :=
  rowCheck_sound requests requests_checked r43 (by decide +kernel)

private def r44 : FourthWireRow := ⟨![27392, 25856, 17920, 10752], ![27648, 25984, 18048, 10880], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q44 : packedUnits r44 = 6641321297517877 :=
  rowCheck_sound requests requests_checked r44 (by decide +kernel)

private def r45 : FourthWireRow := ⟨![27392, 25856, 17920, 10880], ![27648, 25984, 18048, 11008], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q45 : packedUnits r45 = 7190731413618734 :=
  rowCheck_sound requests requests_checked r45 (by decide +kernel)

private def r46 : FourthWireRow := ⟨![27392, 25856, 17920, 11008], ![27648, 25984, 18048, 11136], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q46 : packedUnits r46 = 7771272984744781 :=
  rowCheck_sound requests requests_checked r46 (by decide +kernel)

private def r47 : FourthWireRow := ⟨![27392, 25856, 17920, 11136], ![27648, 25984, 18048, 11200], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q47 : packedUnits r47 = 4202480543642670 :=
  rowCheck_sound requests requests_checked r47 (by decide +kernel)

private def r48 : FourthWireRow := ⟨![27392, 25856, 17920, 11200], ![27648, 25984, 18048, 11264], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q48 : packedUnits r48 = 4362079655229347 :=
  rowCheck_sound requests requests_checked r48 (by decide +kernel)

private def r49 : FourthWireRow := ⟨![27392, 25856, 17920, 11264], ![27648, 25984, 18048, 11328], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q49 : packedUnits r49 = 4526398458264175 :=
  rowCheck_sound requests requests_checked r49 (by decide +kernel)

private def r50 : FourthWireRow := ⟨![27392, 25856, 17920, 11328], ![27648, 25984, 18048, 11392], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q50 : packedUnits r50 = 4694331234824378 :=
  rowCheck_sound requests requests_checked r50 (by decide +kernel)

private def r51 : FourthWireRow := ⟨![27392, 25856, 17920, 11392], ![27648, 25984, 18048, 11456], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q51 : packedUnits r51 = 4867507703052522 :=
  rowCheck_sound requests requests_checked r51 (by decide +kernel)

private def r52 : FourthWireRow := ⟨![27392, 25856, 17920, 11456], ![27648, 25984, 18048, 11520], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q52 : packedUnits r52 = 5044589599761512 :=
  rowCheck_sound requests requests_checked r52 (by decide +kernel)

private def r53 : FourthWireRow := ⟨![27392, 25856, 17920, 11520], ![27648, 25984, 18048, 11584], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q53 : packedUnits r53 = 5226514551577716 :=
  rowCheck_sound requests requests_checked r53 (by decide +kernel)

private def r54 : FourthWireRow := ⟨![27392, 25856, 17920, 11584], ![27648, 25984, 18048, 11648], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q54 : packedUnits r54 = 5414364557310828 :=
  rowCheck_sound requests requests_checked r54 (by decide +kernel)

private def r55 : FourthWireRow := ⟨![27392, 25856, 17920, 11648], ![27648, 25984, 18048, 11776], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q55 : packedUnits r55 = 11184615045328394 :=
  rowCheck_sound requests requests_checked r55 (by decide +kernel)

private def r56 : FourthWireRow := ⟨![27392, 25856, 17920, 11776], ![27648, 25984, 18048, 11904], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q56 : packedUnits r56 = 11866777907778784 :=
  rowCheck_sound requests requests_checked r56 (by decide +kernel)

private def r57 : FourthWireRow := ⟨![27392, 25856, 17920, 11904], ![27648, 25984, 18048, 12032], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q57 : packedUnits r57 = 12436696059532497 :=
  rowCheck_sound requests requests_checked r57 (by decide +kernel)

private def r58 : FourthWireRow := ⟨![27392, 25856, 17920, 12032], ![27648, 25984, 18048, 12160], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q58 : packedUnits r58 = 13035993953683387 :=
  rowCheck_sound requests requests_checked r58 (by decide +kernel)

private def r59 : FourthWireRow := ⟨![27392, 25856, 17920, 12160], ![27648, 25984, 18048, 12288], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q59 : packedUnits r59 = 13495247802975327 :=
  rowCheck_sound requests requests_checked r59 (by decide +kernel)

private def r60 : FourthWireRow := ⟨![27392, 25856, 17920, 12288], ![27648, 26112, 18176, 12544], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q60 : packedUnits r60 = 110339551744455619 :=
  rowCheck_sound requests requests_checked r60 (by decide +kernel)

private def r61 : FourthWireRow := ⟨![27392, 25856, 17920, 12544], ![27520, 26112, 18048, 12672], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q61 : packedUnits r61 = 14383943957051486 :=
  rowCheck_sound requests requests_checked r61 (by decide +kernel)

private def r62 : FourthWireRow := ⟨![27392, 25856, 17920, 12672], ![27520, 26112, 18048, 12800], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q62 : packedUnits r62 = 14172939439607116 :=
  rowCheck_sound requests requests_checked r62 (by decide +kernel)

private def r63 : FourthWireRow := ⟨![27392, 25856, 17920, 12800], ![27648, 25984, 18048, 13056], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q63 : packedUnits r63 = 26806031064665892 :=
  rowCheck_sound requests requests_checked r63 (by decide +kernel)

private def archivedRows : List FourthWireRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem indexedBytes_eq : encodeRows archivedRows = archiveBlockBytesIndexed 870000 64 := by
  decide +kernel

theorem units_870000_870064 : unitsAt 870000 64 = 720219466252759784 := by
  apply unitsAt_eq_of_encode 870000 64 archivedRows indexedBytes_eq
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63]
  norm_num

end ImbalancedChen.P1OriginalFourthManifest58Q80
