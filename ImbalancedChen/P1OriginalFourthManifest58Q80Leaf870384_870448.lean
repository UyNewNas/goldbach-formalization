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
  (0, 1208925819614629174706176), (45, 1189183472420840120061396), (52, 1186144666533091390304379), (71, 1177939665664337733718534),
  (129, 1153277515601648694971605), (142, 1147828050694427914676521), (149, 1144905432451467294963494), (214, 1118152526519437387076606),
  (229, 1112076198536213192123624), (233, 1110461925498048957753743), (300, 1083797937216496682159162), (310, 1079878120138535211181378),
  (325, 1074027105984766559839327), (351, 1063966267036983553289515), (387, 1050203128733779218793975), (391, 1048685748897766413758645),
  (418, 1038504776979332016269385), (427, 1035134707781094369328997), (474, 1017724463576112324762415), (475, 1017357447524772112116689),
  (504, 1006775094846225598348325), (512, 1003876488718471497234298), (557, 987736115177719035656748), (564, 985250220672306582950621),
  (583, 978536105511431138069078), (608, 969775314833710279174486), (641, 958337512639644486339208), (654, 953870769978988415406263),
  (661, 951474667861914135510821), (704, 936893613166395122224518), (726, 929524191902495530103156), (741, 924534328400645593346138),
  (745, 923208424998069759467399), (802, 904528001648457267402320), (812, 901291459751739283535032), (822, 898066929704862021342020),
  (837, 893252535067927117572541), (899, 873634413496209520821382), (900, 873321661052510716139100), (903, 872384095502638999514569),
  (930, 863992480409850683810573), (986, 846850872651239135616031), (987, 846547959594375982527429), (1000, 842620158876655214296243),
  (1024, 835417682345575783341892), (1069, 822081754194230585653033), (1076, 820026831271642104207862), (1101, 812730307652075874919132),
  (1120, 807229013607408104548585), (1153, 797763556696164592371603), (1166, 794065605170968250642810), (1203, 783634993589719566200074),
  (1216, 780003021814331205919298), (1238, 773895101143504970947413), (1257, 768658717078084751814964), (1307, 755047638825092519811488),
  (1314, 753161405892883770695275), (1324, 750474939029885882296306), (1349, 743800476761475180572611), (1411, 727501369165483127478171),
  (1412, 727241404885055964967533), (1442, 719485081966187109175339), (1499, 704972453792848528376945), (1512, 701703156662482102385868),
  (1518, 700199282554432473192964), (1536, 695706631599375334903370), (1588, 682886034024918679279225), (1613, 676804838943268017589400),
  (1625, 673904673176750674747081), (1632, 672218509637363184310658), (1678, 661239744621662048027361), (1715, 652535585087314114694436),
  (1728, 649503810890388699147404), (1734, 648109133162152097496740), (1769, 640031028122434593939914), (1819, 628659141427988979625497),
  (1826, 627082679656752081161185), (1844, 623046341172578563844640), (1861, 619257148351587917836016), (1924, 605406347893401978285143),
  (1954, 598915203315228584868479), (1955, 598699978291055008438769), (2024, 584025746557549164996058), (2030, 582765988600028398171651),
  (2048, 579002137507274789583736), (2068, 574847058444764515675171), (2125, 563158972154224505293969), (2137, 560727021630440535633638),
  (2144, 559312948677820403277163), (2182, 551694815522165100703903), (2227, 542799143027606028250707), (2240, 540254368294577194057072),
  (2246, 539083618932742414954340), (2298, 529035762368223852375008), (2331, 522749926230803079758377), (2338, 521425515136263352191799),
  (2356, 518034162953692387734016), (2415, 507060685763066631735202), (2436, 503206971904921515003386), (2467, 497567461385565173344312),
  (2534, 485576740463444393552234), (2536, 485222916788720009912938), (2542, 484162861598916905544431), (2580, 477498220111332780413062),
  (2637, 467658140667808457915274), (2649, 465610222989518655513900), (2654, 464759332902721959615483), (2694, 458002874942017185618935),
  (2739, 450508357056684477198552), (2758, 447377440435991635238457), (2776, 444429442157807382343092), (2810, 438908732170366350943311),
  (2843, 433609486040940254047776), (2868, 429633236457094303037448), (2927, 420378500893700206824651), (2948, 417127705159680670492969),
  (2979, 412369885337730487643869), (3046, 402251449791459758206950), (3054, 401058134442476075922105), (3092, 395432603366456027804589),
  (3161, 385395871607061127703468), (3166, 384677380807330612507896), (3206, 378971750629085619467911), (3270, 369997215809772924468045),
  (3288, 367506911175313958902269), (3322, 362842940840404111648563), (3380, 355005811138289236478617), (3439, 347184990420701945038027),
  (3491, 340416318271510396810428), (3558, 331863424606643791657334), (3604, 326099019409014746198166), (3678, 317006152036703950457916),
  (3718, 312182076258918165053150), (3755, 307775728442303646395896), (3800, 302488138624063449433922), (3834, 298544457749525202527154),
  (3892, 291917599930192986307967), (3951, 285304547696968223900704), (4032, 276431616233763157818236), (4070, 272349624717519102684569),
  (4173, 261538243315770174903280), (4190, 259788792827783227286443), (4267, 251986314032836025917779), (4312, 247517272676038544580028),
  (4316, 247123226160173441453173), (4404, 238584610162774323802604), (4461, 233185042627970012022398), (4544, 225502658044947928362927),
  (4608, 219721777719394999174683), (4685, 212927892868334659500819), (4758, 206646131333035915336916), (4779, 204867265617476203632075),
  (4828, 200764921246582514170871), (4910, 194048934882539068906477), (4916, 193564755356719485450492), (4973, 189013560185421634288666),
  (5056, 182541153886403948262976), (5064, 181926866338977528173852), (5120, 177673251436861299963880), (5197, 171955334759219156817287),
  (5270, 166671593743933386331813), (5291, 165175937942044279049750), (5340, 161727772822241885725473), (5422, 156086112954948047351642),
  (5428, 155679555599785250767467), (5485, 151859175578000405128813), (5568, 146429970714234024274939), (5576, 145914942391785047138226),
  (5632, 142349901322925189184556), (5709, 137561239400102108772074), (5782, 133140186777771257881417), (5852, 129007308916864570957436),
  (5934, 124295854767198121217419), (5997, 120769468039588595575969), (6088, 115816066675196269443526), (6144, 112848685607236742176147),
  (6294, 105196008444369600394855), (6446, 97866939657287020151241), (6559, 92686139632415656234055), (6600, 90861364053439622640975),
  (6822, 81473207226221595007330), (6888, 78837990514212944501943), (7071, 71890298019652068555497), (7235, 66097168557863766661340),
  (7301, 63877444163977746797590), (7583, 55085369808284681815984), (7647, 53241048569764804757032), (7714, 51368169297065537912388),
  (8060, 42603812810602771515639), (8095, 41798976068714647030048), (8126, 41098257877783758178040) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r0 : FourthWireRow := ⟨![27392, 25856, 18432, 18304], ![27648, 25984, 18688, 18432], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q0 : packedUnits r0 = 25147022870566679 :=
  rowCheck_sound requests requests_checked r0 (by decide +kernel)

private def r1 : FourthWireRow := ⟨![27392, 25856, 18560, 7936], ![27648, 26112, 18688, 8192], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1 : packedUnits r1 = 2148522053218612 :=
  rowCheck_sound requests requests_checked r1 (by decide +kernel)

private def r2 : FourthWireRow := ⟨![27392, 25856, 18560, 9728], ![27648, 26112, 18688, 9792], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q2 : packedUnits r2 = 4124320157708634 :=
  rowCheck_sound requests requests_checked r2 (by decide +kernel)

private def r3 : FourthWireRow := ⟨![27392, 25856, 18560, 9792], ![27648, 26112, 18688, 9856], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q3 : packedUnits r3 = 4330753750828627 :=
  rowCheck_sound requests requests_checked r3 (by decide +kernel)

private def r4 : FourthWireRow := ⟨![27392, 25856, 18560, 9856], ![27648, 26112, 18688, 9920], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q4 : packedUnits r4 = 4542950004339753 :=
  rowCheck_sound requests requests_checked r4 (by decide +kernel)

private def r5 : FourthWireRow := ⟨![27392, 25856, 18560, 9920], ![27648, 26112, 18688, 9984], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q5 : packedUnits r5 = 4762657799231327 :=
  rowCheck_sound requests requests_checked r5 (by decide +kernel)

private def r6 : FourthWireRow := ⟨![27392, 25856, 18560, 9984], ![27648, 26112, 18688, 10048], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q6 : packedUnits r6 = 4988221510319473 :=
  rowCheck_sound requests requests_checked r6 (by decide +kernel)

private def r7 : FourthWireRow := ⟨![27392, 25856, 18560, 10048], ![27648, 26112, 18688, 10112], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q7 : packedUnits r7 = 5221531087178598 :=
  rowCheck_sound requests requests_checked r7 (by decide +kernel)

private def r8 : FourthWireRow := ⟨![27392, 25856, 18560, 10112], ![27648, 26112, 18688, 10176], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q8 : packedUnits r8 = 5460774347344276 :=
  rowCheck_sound requests requests_checked r8 (by decide +kernel)

private def r9 : FourthWireRow := ⟨![27392, 25856, 18560, 10176], ![27648, 26112, 18688, 10240], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q9 : packedUnits r9 = 5707990804375454 :=
  rowCheck_sound requests requests_checked r9 (by decide +kernel)

private def r10 : FourthWireRow := ⟨![27392, 25856, 18560, 10240], ![27648, 26112, 18688, 10304], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q10 : packedUnits r10 = 5961200503341921 :=
  rowCheck_sound requests requests_checked r10 (by decide +kernel)

private def r11 : FourthWireRow := ⟨![27392, 25856, 18560, 10304], ![27648, 26112, 18688, 10368], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q11 : packedUnits r11 = 6222601415902599 :=
  rowCheck_sound requests requests_checked r11 (by decide +kernel)

private def r12 : FourthWireRow := ⟨![27392, 25856, 18560, 10368], ![27648, 26112, 18688, 10432], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q12 : packedUnits r12 = 6492389026176264 :=
  rowCheck_sound requests requests_checked r12 (by decide +kernel)

private def r13 : FourthWireRow := ⟨![27392, 25856, 18560, 10432], ![27648, 26112, 18688, 10496], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q13 : packedUnits r13 = 6768313101430962 :=
  rowCheck_sound requests requests_checked r13 (by decide +kernel)

private def r14 : FourthWireRow := ⟨![27392, 25856, 18560, 10496], ![27648, 26112, 18688, 10560], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q14 : packedUnits r14 = 7052832136822946 :=
  rowCheck_sound requests requests_checked r14 (by decide +kernel)

private def r15 : FourthWireRow := ⟨![27392, 25856, 18560, 10560], ![27648, 26112, 18688, 10624], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q15 : packedUnits r15 = 7346144647976178 :=
  rowCheck_sound requests requests_checked r15 (by decide +kernel)

private def r16 : FourthWireRow := ⟨![27392, 25856, 18560, 10624], ![27648, 26112, 18688, 10688], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q16 : packedUnits r16 = 7648453351749553 :=
  rowCheck_sound requests requests_checked r16 (by decide +kernel)

private def r17 : FourthWireRow := ⟨![27392, 25856, 18560, 10688], ![27648, 26112, 18688, 10752], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q17 : packedUnits r17 = 7957103593749732 :=
  rowCheck_sound requests requests_checked r17 (by decide +kernel)

private def r18 : FourthWireRow := ⟨![27392, 25856, 18560, 10752], ![27648, 26112, 18688, 10816], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q18 : packedUnits r18 = 8274944216548570 :=
  rowCheck_sound requests requests_checked r18 (by decide +kernel)

private def r19 : FourthWireRow := ⟨![27392, 25856, 18560, 10816], ![27648, 26112, 18688, 10880], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q19 : packedUnits r19 = 8602178759118760 :=
  rowCheck_sound requests requests_checked r19 (by decide +kernel)

private def r20 : FourthWireRow := ⟨![27392, 25856, 18560, 10880], ![27648, 26112, 18688, 10944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q20 : packedUnits r20 = 8935807338466061 :=
  rowCheck_sound requests requests_checked r20 (by decide +kernel)

private def r21 : FourthWireRow := ⟨![27392, 25856, 18560, 10944], ![27648, 26112, 18688, 11008], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q21 : packedUnits r21 = 9282331691946133 :=
  rowCheck_sound requests requests_checked r21 (by decide +kernel)

private def r22 : FourthWireRow := ⟨![27392, 25856, 18560, 11008], ![27648, 25984, 18688, 11072], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q22 : packedUnits r22 = 4841442936199334 :=
  rowCheck_sound requests requests_checked r22 (by decide +kernel)

private def r23 : FourthWireRow := ⟨![27392, 25856, 18560, 11072], ![27648, 25984, 18688, 11136], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q23 : packedUnits r23 = 5025674164298504 :=
  rowCheck_sound requests requests_checked r23 (by decide +kernel)

private def r24 : FourthWireRow := ⟨![27392, 25856, 18560, 11136], ![27648, 25984, 18688, 11200], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q24 : packedUnits r24 = 5213287883555705 :=
  rowCheck_sound requests requests_checked r24 (by decide +kernel)

private def r25 : FourthWireRow := ⟨![27392, 25856, 18560, 11200], ![27648, 25984, 18688, 11264], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q25 : packedUnits r25 = 5406128183235181 :=
  rowCheck_sound requests requests_checked r25 (by decide +kernel)

private def r26 : FourthWireRow := ⟨![27392, 25856, 18560, 11264], ![27648, 25984, 18688, 11328], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q26 : packedUnits r26 = 5604303025789870 :=
  rowCheck_sound requests requests_checked r26 (by decide +kernel)

private def r27 : FourthWireRow := ⟨![27392, 25856, 18560, 11328], ![27648, 26112, 18688, 11392], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q27 : packedUnits r27 = 11558903456220588 :=
  rowCheck_sound requests requests_checked r27 (by decide +kernel)

private def r28 : FourthWireRow := ⟨![27392, 25856, 18560, 11392], ![27648, 26112, 18688, 11456], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q28 : packedUnits r28 = 11975200793677997 :=
  rowCheck_sound requests requests_checked r28 (by decide +kernel)

private def r29 : FourthWireRow := ⟨![27392, 25856, 18560, 11456], ![27648, 26112, 18688, 11520], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q29 : packedUnits r29 = 12343158394037200 :=
  rowCheck_sound requests requests_checked r29 (by decide +kernel)

private def r30 : FourthWireRow := ⟨![27392, 25856, 18560, 11520], ![27648, 26112, 18688, 11584], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q30 : packedUnits r30 = 12636018876783107 :=
  rowCheck_sound requests requests_checked r30 (by decide +kernel)

private def r31 : FourthWireRow := ⟨![27392, 25856, 18560, 11584], ![27648, 26112, 18688, 11648], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q31 : packedUnits r31 = 12935883389211782 :=
  rowCheck_sound requests requests_checked r31 (by decide +kernel)

private def r32 : FourthWireRow := ⟨![27392, 25856, 18560, 11648], ![27648, 26112, 18688, 11712], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q32 : packedUnits r32 = 13242860464720135 :=
  rowCheck_sound requests requests_checked r32 (by decide +kernel)

private def r33 : FourthWireRow := ⟨![27392, 25856, 18560, 11712], ![27648, 26112, 18688, 11776], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q33 : packedUnits r33 = 13557058282445975 :=
  rowCheck_sound requests requests_checked r33 (by decide +kernel)

private def r34 : FourthWireRow := ⟨![27392, 25856, 18560, 11776], ![27648, 26112, 18688, 11840], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q34 : packedUnits r34 = 13878584502611592 :=
  rowCheck_sound requests requests_checked r34 (by decide +kernel)

private def r35 : FourthWireRow := ⟨![27392, 25856, 18560, 11840], ![27648, 26112, 18688, 11904], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q35 : packedUnits r35 = 14150190702355431 :=
  rowCheck_sound requests requests_checked r35 (by decide +kernel)

private def r36 : FourthWireRow := ⟨![27392, 25856, 18560, 11904], ![27648, 26112, 18688, 11968], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q36 : packedUnits r36 = 14361364407257785 :=
  rowCheck_sound requests requests_checked r36 (by decide +kernel)

private def r37 : FourthWireRow := ⟨![27392, 25856, 18560, 11968], ![27648, 26112, 18688, 12032], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q37 : packedUnits r37 = 14574637747270874 :=
  rowCheck_sound requests requests_checked r37 (by decide +kernel)

private def r38 : FourthWireRow := ⟨![27392, 25856, 18560, 12032], ![27648, 26112, 18688, 12096], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q38 : packedUnits r38 = 14794285302198958 :=
  rowCheck_sound requests requests_checked r38 (by decide +kernel)

private def r39 : FourthWireRow := ⟨![27392, 25856, 18560, 12096], ![27648, 26112, 18688, 12160], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q39 : packedUnits r39 = 15018270064550633 :=
  rowCheck_sound requests requests_checked r39 (by decide +kernel)

private def r40 : FourthWireRow := ⟨![27392, 25856, 18560, 12160], ![27648, 26112, 18688, 12224], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q40 : packedUnits r40 = 15244257517509969 :=
  rowCheck_sound requests requests_checked r40 (by decide +kernel)

private def r41 : FourthWireRow := ⟨![27392, 25856, 18560, 12224], ![27648, 26112, 18688, 12288], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q41 : packedUnits r41 = 15468214259899283 :=
  rowCheck_sound requests requests_checked r41 (by decide +kernel)

private def r42 : FourthWireRow := ⟨![27392, 25856, 18560, 12288], ![27648, 26112, 18688, 12352], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q42 : packedUnits r42 = 15595438387424236 :=
  rowCheck_sound requests requests_checked r42 (by decide +kernel)

private def r43 : FourthWireRow := ⟨![27392, 25856, 18560, 12352], ![27648, 26112, 18688, 12416], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q43 : packedUnits r43 = 15643297711011908 :=
  rowCheck_sound requests requests_checked r43 (by decide +kernel)

private def r44 : FourthWireRow := ⟨![27392, 25856, 18560, 12928], ![27648, 26112, 18688, 13056], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q44 : packedUnits r44 = 29756446006076010 :=
  rowCheck_sound requests requests_checked r44 (by decide +kernel)

private def r45 : FourthWireRow := ⟨![27392, 25856, 18560, 13056], ![27648, 26112, 18688, 13184], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q45 : packedUnits r45 = 29970675660226243 :=
  rowCheck_sound requests requests_checked r45 (by decide +kernel)

private def r46 : FourthWireRow := ⟨![27392, 25856, 18560, 13184], ![27648, 26112, 18688, 13312], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q46 : packedUnits r46 = 30186204651815189 :=
  rowCheck_sound requests requests_checked r46 (by decide +kernel)

private def r47 : FourthWireRow := ⟨![27392, 25856, 18560, 13312], ![27648, 26112, 18688, 13440], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q47 : packedUnits r47 = 30403069223770124 :=
  rowCheck_sound requests requests_checked r47 (by decide +kernel)

private def r48 : FourthWireRow := ⟨![27392, 25856, 18560, 13440], ![27648, 26112, 18688, 13568], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q48 : packedUnits r48 = 30621305504821115 :=
  rowCheck_sound requests requests_checked r48 (by decide +kernel)

private def r49 : FourthWireRow := ⟨![27392, 25856, 18560, 13568], ![27648, 26112, 18688, 13696], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q49 : packedUnits r49 = 30840949541116399 :=
  rowCheck_sound requests requests_checked r49 (by decide +kernel)

private def r50 : FourthWireRow := ⟨![27392, 25856, 18560, 13696], ![27648, 26112, 18688, 13824], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q50 : packedUnits r50 = 31062037326739246 :=
  rowCheck_sound requests requests_checked r50 (by decide +kernel)

private def r51 : FourthWireRow := ⟨![27392, 25856, 18560, 18432], ![27648, 26112, 18688, 18560], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q51 : packedUnits r51 = 25716343751671039 :=
  rowCheck_sound requests requests_checked r51 (by decide +kernel)

private def r52 : FourthWireRow := ⟨![27392, 25856, 18688, 7936], ![27648, 26112, 18944, 8064], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q52 : packedUnits r52 = 2221603403833640 :=
  rowCheck_sound requests requests_checked r52 (by decide +kernel)

private def r53 : FourthWireRow := ⟨![27392, 25856, 18688, 8064], ![27648, 26112, 18944, 8192], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q53 : packedUnits r53 = 2929265048549230 :=
  rowCheck_sound requests requests_checked r53 (by decide +kernel)

private def r54 : FourthWireRow := ⟨![27392, 25856, 18688, 8640], ![27648, 26112, 18944, 8704], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q54 : packedUnits r54 = 3074874004078111 :=
  rowCheck_sound requests requests_checked r54 (by decide +kernel)

private def r55 : FourthWireRow := ⟨![27392, 25856, 18688, 8704], ![27648, 26112, 18944, 8768], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q55 : packedUnits r55 = 3300618688050192 :=
  rowCheck_sound requests requests_checked r55 (by decide +kernel)

private def r56 : FourthWireRow := ⟨![27392, 25856, 18688, 8768], ![27648, 26112, 18944, 8832], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q56 : packedUnits r56 = 3536655113272415 :=
  rowCheck_sound requests requests_checked r56 (by decide +kernel)

private def r57 : FourthWireRow := ⟨![27392, 25856, 18688, 8832], ![27648, 26112, 18944, 8896], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q57 : packedUnits r57 = 3783101855293791 :=
  rowCheck_sound requests requests_checked r57 (by decide +kernel)

private def r58 : FourthWireRow := ⟨![27392, 25856, 18688, 8896], ![27648, 26112, 18944, 8960], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q58 : packedUnits r58 = 4038364568263766 :=
  rowCheck_sound requests requests_checked r58 (by decide +kernel)

private def r59 : FourthWireRow := ⟨![27392, 25856, 18688, 8960], ![27648, 26112, 18944, 9024], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q59 : packedUnits r59 = 4304074308398030 :=
  rowCheck_sound requests requests_checked r59 (by decide +kernel)

private def r60 : FourthWireRow := ⟨![27392, 25856, 18688, 9024], ![27648, 26112, 18944, 9088], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q60 : packedUnits r60 = 4580322493944548 :=
  rowCheck_sound requests requests_checked r60 (by decide +kernel)

private def r61 : FourthWireRow := ⟨![27392, 25856, 18688, 9088], ![27648, 26112, 18944, 9152], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q61 : packedUnits r61 = 4867193050246831 :=
  rowCheck_sound requests requests_checked r61 (by decide +kernel)

private def r62 : FourthWireRow := ⟨![27392, 25856, 18688, 9152], ![27648, 26112, 18944, 9216], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q62 : packedUnits r62 = 5166852912625236 :=
  rowCheck_sound requests requests_checked r62 (by decide +kernel)

private def r63 : FourthWireRow := ⟨![27392, 25856, 18688, 9216], ![27648, 26112, 18944, 9280], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q63 : packedUnits r63 = 5475290569046211 :=
  rowCheck_sound requests requests_checked r63 (by decide +kernel)

private def archivedRows : List FourthWireRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem indexedBytes_eq : encodeRows archivedRows = archiveBlockBytesIndexed 870384 64 := by
  decide +kernel

theorem units_870384_870448 : unitsAt 870384 64 = 705882752302444525 := by
  apply unitsAt_eq_of_encode 870384 64 archivedRows indexedBytes_eq
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63]
  norm_num

end ImbalancedChen.P1OriginalFourthManifest58Q80
