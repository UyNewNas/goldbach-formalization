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
  (0, 1208925819614629174706176), (63, 1181386734217081967110649), (64, 1180955241935785565972514), (80, 1174074980718163693055484),
  (169, 1136599944701300522435349), (223, 1114502401539326103919049), (251, 1103229182289824191550709), (259, 1100031082968722057850220),
  (308, 1080660855012706815232968), (351, 1063966267036983553289515), (394, 1047549259213060156340273), (402, 1044525079004372367482504),
  (443, 1029172344885781847073678), (481, 1015158312611298049634460), (536, 995233752847109061468130), (555, 988447590076335614359937),
  (569, 983478636971758583271710), (630, 962134246592836726939047), (658, 952500793698530661697115), (713, 933871493633018936864912),
  (726, 929524191902495530103156), (748, 922215299050215301056512), (798, 905825994272144977042184), (822, 898066929704862021342020),
  (839, 892612638286723107962094), (884, 878339576081109959038972), (920, 867090761761327911868775), (931, 863683278808507320058592),
  (971, 851407904574189839041384), (1018, 837212388177824538481940), (1024, 835417682345575783341892), (1059, 825026443401126531252370),
  (1118, 807806316250708344934886), (1119, 807517612687887794710072), (1147, 799476164091102901655721), (1203, 783634993589719566200074),
  (1214, 780560683051490356682355), (1220, 778888900341717184212556), (1237, 774171689276047673793699), (1287, 760462907325976166921847),
  (1310, 754238676716670079070202), (1328, 749403029435206518045204), (1373, 737448573179194731141685), (1408, 728281814404886862743474),
  (1420, 725164999401530248409210), (1425, 723870227134958430560563), (1460, 714870597148063019119739), (1506, 703210205929027296629014),
  (1513, 701452290696299296588092), (1548, 692727261319065761527487), (1606, 678502222211175413422492), (1607, 678259484728396163324010),
  (1636, 671256834336081089535253), (1637, 671016625019613523952322), (1702, 655581065247038993046136), (1707, 654408100082772376062131),
  (1726, 649969348491061217192409), (1798, 633411430080917084531519), (1817, 629110258413584254144882), (1853, 621037536246507565509903),
  (1896, 611525279563783799227201), (1909, 608677035594096065338127), (1913, 607803206166849053126921), (1994, 590363366150390711315146),
  (2002, 588666983244932229519044), (2074, 573606040652279028786394), (2094, 569487558537474171091124), (2096, 569077248446122057194858),
  (2123, 563565260865185578190567), (2191, 549904833737727053472606), (2195, 549111034319140661891813), (2287, 531146608175735983841596),
  (2301, 528461433123751903318374), (2339, 521236567894822646879965), (2384, 512799317868602749695174), (2400, 509829993112402099261046),
  (2482, 494859596011507196590367), (2534, 485576740463444393552234), (2560, 480995398011000700472936), (2582, 477149782814429286814021),
  (2610, 472295957783759886382858), (2682, 460020392934340686569503), (2773, 444919554958191934026810), (2787, 442636523405215296363032),
  (2826, 436332174527364200732004), (2887, 426633185871882637541630), (3019, 406302178591610941344872), (3020, 406151508297331342805915),
  (3047, 402102113417810017174833), (3097, 394697625100098896709564), (3259, 371526326188246668235112), (3270, 369997215809772924468045),
  (3273, 369581142867571378847314), (3313, 364072463189844120895945), (3504, 338742091458389374924492), (3506, 338485150353646055252430),
  (3529, 335542395032416107011062), (3533, 335032870824107092356382), (3744, 309080149911571323043789), (3755, 307775728442303646395896),
  (3759, 307302557529427415404527), (3795, 303071806288454706440623), (3931, 287531938871201246184257), (3989, 281112557934483656426985),
  (3991, 280893371544261772036069), (4013, 278491793746639392626187), (4068, 272563198477050461222677), (4207, 258049105297943816668132),
  (4229, 255812153675707200913197), (4240, 254699742448419767542623), (4279, 250788076533665443588371), (4349, 243892120231752963364158),
  (4414, 237629935062059443556876), (4474, 231967769641683808970953), (4492, 230290949240880049389948), (4498, 229734229061626252656320),
  (4552, 224773305985732072521801), (4638, 217054065632375637666446), (4691, 212405787375138043257021), (4725, 209466862972389910834812),
  (4763, 206221457139340760341244), (4785, 204361311144908413810371), (4832, 200433002270494726477953), (4898, 195020233170403606383434),
  (4935, 192037960576002784156311), (4975, 188855453149768402516530), (4982, 188302918835083589319488), (5035, 184161607294041386911772),
  (5087, 180170049241768704307343), (5120, 177673251436861299963880), (5174, 173647586469849144472692), (5241, 168754816232150739323459),
  (5247, 168322104218754858843507), (5268, 166814600182033846257752), (5315, 163479777465502021449800), (5382, 158818179578141652311949),
  (5397, 157789222425883644706007), (5417, 156425556802009846789285), (5458, 153659406492179978222671), (5519, 149616141706023851267071),
  (5556, 147205221197889798333799), (5569, 146365513285424669780963), (5603, 144187338407716578051587), (5658, 140718394758051994845232),
  (5723, 136704475634648474982684), (5750, 135064095457376338680370), (5798, 132186411892388646418902), (5879, 127440633199364924519283),
  (5881, 127325185277796936002743), (5900, 126232554361894028819132), (5941, 123900058562284864879889), (6038, 118517387322935422174266),
  (6051, 117810297162236964994840), (6086, 115923175063775926676105), (6205, 109685185507902160121823), (6215, 109173349274592310373714),
  (6233, 108256812423156114257702), (6361, 101913623910379440250691), (6362, 101865256233973493164806), (6382, 100901722012951827036499),
  (6519, 94494445353163636661682), (6533, 93858370329163518482846), (6560, 92641287998144762345211), (6687, 87084264076153423577550),
  (6696, 86700813101519538807149), (6842, 80667267171209939217697), (6843, 80627139483863140511028), (7000, 74524124732542017619299),
  (7040, 73030775328822679984378), (7176, 68135243450093803399070), (7324, 63118649042107653177856), (7520, 56954480256184871891597),
  (7657, 52957776882453254400102), (8000, 44017682335721967021381) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r0 : FourthWireRow := ⟨![27392, 25856, 18048, 16640], ![27648, 25984, 18176, 16896], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q0 : packedUnits r0 = 18432867765516035 :=
  rowCheck_sound requests requests_checked r0 (by decide +kernel)

private def r1 : FourthWireRow := ⟨![27392, 25856, 18048, 16896], ![27648, 25984, 18176, 17152], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1 : packedUnits r1 = 19072354570094380 :=
  rowCheck_sound requests requests_checked r1 (by decide +kernel)

private def r2 : FourthWireRow := ⟨![27392, 25856, 18048, 17152], ![27648, 25984, 18176, 17408], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q2 : packedUnits r2 = 19715510475094938 :=
  rowCheck_sound requests requests_checked r2 (by decide +kernel)

private def r3 : FourthWireRow := ⟨![27392, 25856, 18048, 17408], ![27648, 25984, 18176, 17664], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q3 : packedUnits r3 = 20362860635071997 :=
  rowCheck_sound requests requests_checked r3 (by decide +kernel)

private def r4 : FourthWireRow := ⟨![27392, 25856, 18048, 17664], ![27648, 25984, 18176, 17920], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q4 : packedUnits r4 = 21014926447880982 :=
  rowCheck_sound requests requests_checked r4 (by decide +kernel)

private def r5 : FourthWireRow := ⟨![27392, 25856, 18048, 17920], ![27648, 26112, 18176, 18048], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q5 : packedUnits r5 = 21803286338852047 :=
  rowCheck_sound requests requests_checked r5 (by decide +kernel)

private def r6 : FourthWireRow := ⟨![27392, 25856, 18176, 8192], ![27648, 26112, 18432, 8320], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q6 : packedUnits r6 = 2943169768075988 :=
  rowCheck_sound requests requests_checked r6 (by decide +kernel)

private def r7 : FourthWireRow := ⟨![27392, 25856, 18176, 8320], ![27648, 26112, 18432, 8448], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q7 : packedUnits r7 = 3516979940756136 :=
  rowCheck_sound requests requests_checked r7 (by decide +kernel)

private def r8 : FourthWireRow := ⟨![27392, 25856, 18176, 8448], ![27648, 26112, 18432, 8576], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q8 : packedUnits r8 = 4159621257596529 :=
  rowCheck_sound requests requests_checked r8 (by decide +kernel)

private def r9 : FourthWireRow := ⟨![27392, 25856, 18176, 8576], ![27648, 26112, 18432, 8640], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q9 : packedUnits r9 = 2446030635123234 :=
  rowCheck_sound requests requests_checked r9 (by decide +kernel)

private def r10 : FourthWireRow := ⟨![27392, 25856, 18176, 8640], ![27648, 26112, 18432, 8704], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q10 : packedUnits r10 = 2638938598843734 :=
  rowCheck_sound requests requests_checked r10 (by decide +kernel)

private def r11 : FourthWireRow := ⟨![27392, 25856, 18176, 8704], ![27648, 26112, 18432, 8768], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q11 : packedUnits r11 = 2840469046764427 :=
  rowCheck_sound requests requests_checked r11 (by decide +kernel)

private def r12 : FourthWireRow := ⟨![27392, 25856, 18176, 8768], ![27648, 26112, 18432, 8832], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q12 : packedUnits r12 = 3051860976338580 :=
  rowCheck_sound requests requests_checked r12 (by decide +kernel)

private def r13 : FourthWireRow := ⟨![27392, 25856, 18176, 8832], ![27648, 26112, 18432, 8896], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q13 : packedUnits r13 = 3272460980575725 :=
  rowCheck_sound requests requests_checked r13 (by decide +kernel)

private def r14 : FourthWireRow := ⟨![27392, 25856, 18176, 8896], ![27648, 26112, 18432, 8960], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q14 : packedUnits r14 = 3502787540995120 :=
  rowCheck_sound requests requests_checked r14 (by decide +kernel)

private def r15 : FourthWireRow := ⟨![27392, 25856, 18176, 8960], ![27648, 26112, 18432, 9024], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q15 : packedUnits r15 = 3742558451070771 :=
  rowCheck_sound requests requests_checked r15 (by decide +kernel)

private def r16 : FourthWireRow := ⟨![27392, 25856, 18176, 9024], ![27648, 26112, 18432, 9088], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q16 : packedUnits r16 = 3992383272961690 :=
  rowCheck_sound requests requests_checked r16 (by decide +kernel)

private def r17 : FourthWireRow := ⟨![27392, 25856, 18176, 9088], ![27648, 26112, 18432, 9152], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q17 : packedUnits r17 = 4251644145843878 :=
  rowCheck_sound requests requests_checked r17 (by decide +kernel)

private def r18 : FourthWireRow := ⟨![27392, 25856, 18176, 9152], ![27648, 26112, 18432, 9216], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q18 : packedUnits r18 = 4521260361992795 :=
  rowCheck_sound requests requests_checked r18 (by decide +kernel)

private def r19 : FourthWireRow := ⟨![27392, 25856, 18176, 9216], ![27648, 26112, 18432, 9280], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q19 : packedUnits r19 = 4800701457420221 :=
  rowCheck_sound requests requests_checked r19 (by decide +kernel)

private def r20 : FourthWireRow := ⟨![27392, 25856, 18176, 9280], ![27648, 26112, 18432, 9344], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q20 : packedUnits r20 = 5090873164756863 :=
  rowCheck_sound requests requests_checked r20 (by decide +kernel)

private def r21 : FourthWireRow := ⟨![27392, 25856, 18176, 9344], ![27648, 26112, 18304, 9472], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q21 : packedUnits r21 = 5401778251901528 :=
  rowCheck_sound requests requests_checked r21 (by decide +kernel)

private def r22 : FourthWireRow := ⟨![27392, 25856, 18176, 9472], ![27648, 25984, 18304, 9600], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q22 : packedUnits r22 = 3028623414244334 :=
  rowCheck_sound requests requests_checked r22 (by decide +kernel)

private def r23 : FourthWireRow := ⟨![27392, 25856, 18176, 9600], ![27648, 25984, 18304, 9728], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q23 : packedUnits r23 = 3369566708744451 :=
  rowCheck_sound requests requests_checked r23 (by decide +kernel)

private def r24 : FourthWireRow := ⟨![27392, 25856, 18176, 9728], ![27648, 25984, 18304, 9856], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q24 : packedUnits r24 = 3732978459725255 :=
  rowCheck_sound requests requests_checked r24 (by decide +kernel)

private def r25 : FourthWireRow := ⟨![27392, 25856, 18176, 9856], ![27648, 25984, 18304, 9984], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q25 : packedUnits r25 = 4121443097680683 :=
  rowCheck_sound requests requests_checked r25 (by decide +kernel)

private def r26 : FourthWireRow := ⟨![27392, 25856, 18176, 9984], ![27648, 25984, 18304, 10112], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q26 : packedUnits r26 = 4533933503448477 :=
  rowCheck_sound requests requests_checked r26 (by decide +kernel)

private def r27 : FourthWireRow := ⟨![27392, 25856, 18176, 10112], ![27648, 25984, 18304, 10240], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q27 : packedUnits r27 = 4972485404278482 :=
  rowCheck_sound requests requests_checked r27 (by decide +kernel)

private def r28 : FourthWireRow := ⟨![27392, 25856, 18176, 10240], ![27648, 25984, 18304, 10368], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q28 : packedUnits r28 = 5436887747861225 :=
  rowCheck_sound requests requests_checked r28 (by decide +kernel)

private def r29 : FourthWireRow := ⟨![27392, 25856, 18176, 10368], ![27648, 25984, 18304, 10496], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q29 : packedUnits r29 = 5928470182965335 :=
  rowCheck_sound requests requests_checked r29 (by decide +kernel)

private def r30 : FourthWireRow := ⟨![27392, 25856, 18176, 10496], ![27648, 25984, 18304, 10624], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q30 : packedUnits r30 = 6450815368100929 :=
  rowCheck_sound requests requests_checked r30 (by decide +kernel)

private def r31 : FourthWireRow := ⟨![27392, 25856, 18176, 10624], ![27648, 25984, 18304, 10752], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q31 : packedUnits r31 = 7001316280795123 :=
  rowCheck_sound requests requests_checked r31 (by decide +kernel)

private def r32 : FourthWireRow := ⟨![27392, 25856, 18176, 10752], ![27648, 25984, 18304, 10816], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q32 : packedUnits r32 = 3802428058036807 :=
  rowCheck_sound requests requests_checked r32 (by decide +kernel)

private def r33 : FourthWireRow := ⟨![27392, 25856, 18176, 10816], ![27648, 25984, 18304, 10880], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q33 : packedUnits r33 = 3954752549020880 :=
  rowCheck_sound requests requests_checked r33 (by decide +kernel)

private def r34 : FourthWireRow := ⟨![27392, 25856, 18176, 10880], ![27648, 25984, 18304, 10944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q34 : packedUnits r34 = 4111297248088327 :=
  rowCheck_sound requests requests_checked r34 (by decide +kernel)

private def r35 : FourthWireRow := ⟨![27392, 25856, 18176, 10944], ![27648, 25984, 18304, 11008], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q35 : packedUnits r35 = 4270865335017341 :=
  rowCheck_sound requests requests_checked r35 (by decide +kernel)

private def r36 : FourthWireRow := ⟨![27392, 25856, 18176, 11008], ![27648, 25984, 18304, 11072], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q36 : packedUnits r36 = 4436293487266620 :=
  rowCheck_sound requests requests_checked r36 (by decide +kernel)

private def r37 : FourthWireRow := ⟨![27392, 25856, 18176, 11072], ![27648, 25984, 18304, 11136], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q37 : packedUnits r37 = 4605076718502574 :=
  rowCheck_sound requests requests_checked r37 (by decide +kernel)

private def r38 : FourthWireRow := ⟨![27392, 25856, 18176, 11136], ![27648, 25984, 18304, 11200], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q38 : packedUnits r38 = 4779183820334460 :=
  rowCheck_sound requests requests_checked r38 (by decide +kernel)

private def r39 : FourthWireRow := ⟨![27392, 25856, 18176, 11200], ![27648, 25984, 18304, 11264], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q39 : packedUnits r39 = 4958015142317790 :=
  rowCheck_sound requests requests_checked r39 (by decide +kernel)

private def r40 : FourthWireRow := ⟨![27392, 25856, 18176, 11264], ![27648, 25984, 18304, 11328], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q40 : packedUnits r40 = 5141297519761696 :=
  rowCheck_sound requests requests_checked r40 (by decide +kernel)

private def r41 : FourthWireRow := ⟨![27392, 25856, 18176, 11328], ![27648, 25984, 18304, 11392], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q41 : packedUnits r41 = 5329592917066286 :=
  rowCheck_sound requests requests_checked r41 (by decide +kernel)

private def r42 : FourthWireRow := ⟨![27392, 25856, 18176, 11392], ![27648, 25984, 18304, 11456], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q42 : packedUnits r42 = 5523702571155760 :=
  rowCheck_sound requests requests_checked r42 (by decide +kernel)

private def r43 : FourthWireRow := ⟨![27392, 25856, 18176, 11456], ![27648, 25984, 18304, 11520], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q43 : packedUnits r43 = 5722010061968602 :=
  rowCheck_sound requests requests_checked r43 (by decide +kernel)

private def r44 : FourthWireRow := ⟨![27392, 25856, 18176, 11520], ![27648, 25984, 18304, 11584], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q44 : packedUnits r44 = 5925509007778690 :=
  rowCheck_sound requests requests_checked r44 (by decide +kernel)

private def r45 : FourthWireRow := ⟨![27392, 25856, 18176, 11584], ![27648, 25984, 18304, 11648], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q45 : packedUnits r45 = 6128537902463088 :=
  rowCheck_sound requests requests_checked r45 (by decide +kernel)

private def r46 : FourthWireRow := ⟨![27392, 25856, 18176, 11648], ![27648, 25984, 18304, 11712], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q46 : packedUnits r46 = 6273082351473824 :=
  rowCheck_sound requests requests_checked r46 (by decide +kernel)

private def r47 : FourthWireRow := ⟨![27392, 25856, 18176, 11712], ![27648, 25984, 18304, 11776], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q47 : packedUnits r47 = 6421017169010999 :=
  rowCheck_sound requests requests_checked r47 (by decide +kernel)

private def r48 : FourthWireRow := ⟨![27392, 25856, 18176, 11776], ![27648, 26112, 18432, 12288], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q48 : packedUnits r48 = 204631719647454723 :=
  rowCheck_sound requests requests_checked r48 (by decide +kernel)

private def r49 : FourthWireRow := ⟨![27392, 25856, 18176, 12288], ![27648, 25984, 18304, 12416], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q49 : packedUnits r49 = 15025692467043992 :=
  rowCheck_sound requests requests_checked r49 (by decide +kernel)

private def r50 : FourthWireRow := ⟨![27392, 25856, 18176, 12416], ![27648, 25984, 18304, 12544], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q50 : packedUnits r50 = 15123107129881501 :=
  rowCheck_sound requests requests_checked r50 (by decide +kernel)

private def r51 : FourthWireRow := ⟨![27392, 25856, 18176, 12544], ![27520, 26112, 18304, 12672], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q51 : packedUnits r51 = 15297091822913444 :=
  rowCheck_sound requests requests_checked r51 (by decide +kernel)

private def r52 : FourthWireRow := ⟨![27392, 25856, 18176, 12672], ![27520, 26112, 18304, 12800], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q52 : packedUnits r52 = 15093631923988703 :=
  rowCheck_sound requests requests_checked r52 (by decide +kernel)

private def r53 : FourthWireRow := ⟨![27392, 25856, 18176, 12800], ![27648, 25984, 18304, 13056], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q53 : packedUnits r53 = 28786597514231263 :=
  rowCheck_sound requests requests_checked r53 (by decide +kernel)

private def r54 : FourthWireRow := ⟨![27392, 25856, 18176, 13056], ![27648, 25984, 18304, 13312], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q54 : packedUnits r54 = 29209982293300225 :=
  rowCheck_sound requests requests_checked r54 (by decide +kernel)

private def r55 : FourthWireRow := ⟨![27392, 25856, 18176, 13312], ![27648, 25984, 18304, 13568], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q55 : packedUnits r55 = 29638012904647058 :=
  rowCheck_sound requests requests_checked r55 (by decide +kernel)

private def r56 : FourthWireRow := ⟨![27392, 25856, 18176, 13568], ![27648, 25984, 18304, 13824], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q56 : packedUnits r56 = 30070979138788377 :=
  rowCheck_sound requests requests_checked r56 (by decide +kernel)

private def r57 : FourthWireRow := ⟨![27392, 25856, 18176, 13824], ![27648, 25984, 18304, 13952], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q57 : packedUnits r57 = 15313934723820976 :=
  rowCheck_sound requests requests_checked r57 (by decide +kernel)

private def r58 : FourthWireRow := ⟨![27392, 25856, 18176, 13952], ![27648, 25984, 18304, 14080], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q58 : packedUnits r58 = 15344166540002754 :=
  rowCheck_sound requests requests_checked r58 (by decide +kernel)

private def r59 : FourthWireRow := ⟨![27392, 25856, 18176, 14080], ![27648, 25984, 18304, 14208], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q59 : packedUnits r59 = 15135372012790818 :=
  rowCheck_sound requests requests_checked r59 (by decide +kernel)

private def r60 : FourthWireRow := ⟨![27392, 25856, 18176, 14208], ![27648, 25984, 18304, 14336], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q60 : packedUnits r60 = 14741026849854718 :=
  rowCheck_sound requests requests_checked r60 (by decide +kernel)

private def r61 : FourthWireRow := ⟨![27392, 25856, 18176, 14336], ![27648, 25984, 18304, 14464], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q61 : packedUnits r61 = 14318223021767542 :=
  rowCheck_sound requests requests_checked r61 (by decide +kernel)

private def r62 : FourthWireRow := ⟨![27392, 25856, 18176, 14464], ![27648, 25984, 18304, 14592], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q62 : packedUnits r62 = 13894151953728276 :=
  rowCheck_sound requests requests_checked r62 (by decide +kernel)

private def r63 : FourthWireRow := ⟨![27392, 25856, 18176, 14592], ![27648, 25984, 18304, 14720], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q63 : packedUnits r63 = 13468570481880080 :=
  rowCheck_sound requests requests_checked r63 (by decide +kernel)

private def archivedRows : List FourthWireRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem indexedBytes_eq : encodeRows archivedRows = archiveBlockBytesIndexed 870128 64 := by
  decide +kernel

theorem units_870128_870192 : unitsAt 870128 64 = 795626766536730086 := by
  apply unitsAt_eq_of_encode 870128 64 archivedRows indexedBytes_eq
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63]
  norm_num

end ImbalancedChen.P1OriginalFourthManifest58Q80
