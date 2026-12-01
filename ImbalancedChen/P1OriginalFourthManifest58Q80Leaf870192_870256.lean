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
  (0, 1208925819614629174706176), (6, 1206272619643281899798377), (21, 1199667857176041464088002), (72, 1177509563619688853378945),
  (162, 1139499333584160443429316), (209, 1120186003652972416471678), (230, 1111672390891942589735675), (252, 1102828867956725546648708),
  (316, 1077533591188960316407927), (344, 1066664916196388152785481), (359, 1060891102065979081845306), (402, 1044525079004372367482504),
  (436, 1031776344953784785630474), (490, 1011869104084819459571278), (512, 1003876488718471497234298), (530, 997387003631201478318724),
  (578, 980298273467607221363953), (625, 963865265709010288935588), (668, 949084885437680369987193), (721, 931193722788967092045062),
  (736, 926194502060643576340258), (758, 918912915340511655547343), (818, 899355303875295347308805), (822, 898066929704862021342020),
  (850, 889101675682575175967917), (909, 870512072663814359787085), (916, 868333271227473120969349), (943, 859981713932870172599073),
  (996, 843826724270033054708669), (1015, 838111216087659621650280), (1036, 831840033521152972874220), (1085, 817392453329094722605096),
  (1116, 808384037008861817072178), (1131, 804061306323596198697965), (1174, 791798545073158131804645), (1218, 779445761027742671909349),
  (1227, 776943033688913949408694), (1243, 772513646952755352062800), (1265, 766464561396698845704539), (1321, 751279874148594709418710),
  (1324, 750474939029885882296306), (1328, 749403029435206518045204), (1356, 741942239734430228581789), (1415, 726462063894260628068670),
  (1422, 724646815700188150633023), (1425, 723870227134958430560563), (1449, 717687075135252547058561), (1502, 704216673365640684423519),
  (1521, 699448533692710911479193), (1530, 697201027954483426149278), (1542, 694215378676119880422018), (1591, 682153481713765912407618),
  (1622, 674628576247544594304865), (1637, 671016625019613523952322), (1680, 660766383030091737216803), (1724, 650435209041782061435160),
  (1733, 648341378071289544802814), (1745, 645559743332058653364186), (1771, 639572370850950463656596), (1826, 627082679656752081161185),
  (1830, 626183550874227777685769), (1855, 620591979670217829854363), (1862, 619034944245050760546725), (1928, 604537002031701777468169),
  (1931, 603885774409951987818442), (1955, 598699978291055008438769), (1965, 596551774204128818437891), (2027, 583395545390400400976549),
  (2036, 581508805126155402903739), (2048, 579002137507274789583736), (2077, 572986481121533274810090), (2128, 562550055913363429949043),
  (2143, 559514753643108155141462), (2191, 549904833737727053472606), (2229, 542406911641617117929662), (2239, 540449723839184484720496),
  (2251, 538109803962339090002607), (2306, 527505506028657307850605), (2332, 522560533720434488303892), (2336, 521803600256957195642912),
  (2360, 517283310814212321297268), (2423, 505589405913056041404501), (2434, 503572825229389673693881), (2436, 503206971904921515003386),
  (2471, 496844035057653972723877), (2533, 485753740888195870036070), (2541, 484339390107716104384686), (2542, 484162861598916905544431),
  (2583, 476975651227317621540467), (2634, 468171398505925838634487), (2648, 465780570823577492648432), (2660, 463740130071289050203857),
  (2697, 457499750437561424143932), (2735, 451170014610224995211435), (2756, 447706082669614409408064), (2781, 443613669177375916356230),
  (2812, 438585915850855558996117), (2838, 434408688051596225019371), (2866, 429950128458754177591144), (2904, 423964846410995297314775),
  (2928, 420223189692106698280986), (2942, 418054206395687340371813), (2976, 412828196614244387863960), (3028, 404947931117624331012050),
  (3046, 402251449791459758206950), (3048, 401952826208326477939196), (3089, 395874171025906053537894), (3154, 386403744312596648414481),
  (3166, 384677380807330612507896), (3202, 379538945762669929967284), (3262, 371108748454215629293874), (3287, 367644875890612534410733),
  (3317, 363525560678081685291098), (3371, 356212169497604274559838), (3409, 351142778893357653403678), (3412, 350745246670401467048874),
  (3434, 347841922631994053922201), (3482, 341579582326544648132580), (3534, 334905594047705330756284), (3551, 332748255075904359431825),
  (3594, 327344773984103971750987), (3660, 319197690541178847092079), (3671, 317856882157095040709954), (3676, 317249018800338259449198),
  (3708, 313382176595027171141964), (3792, 303422466131756857796055), (3823, 299815549511675230714892), (3915, 289324401810303054117142),
  (3917, 289099829243765901641198), (3939, 286639228540077285142816), (4039, 275675837484059676515126), (4057, 273740365744583729988015),
  (4165, 262364907048402279988636), (4176, 261228805059561331704321), (4181, 260713753073771408309700), (4297, 248999588182195968776193),
  (4420, 237058644198862844002222), (4422, 236868465816656308388263), (4544, 225502658044947928362927), (4670, 214237738193316774685653),
  (4686, 212840802677800508509118), (4927, 192679630340982671973853), (5191, 172395511269039779760025) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r0 : FourthWireRow := ⟨![27392, 25856, 18176, 14720], ![27648, 25984, 18304, 14848], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q0 : packedUnits r0 = 13041233164100341 :=
  rowCheck_sound requests requests_checked r0 (by decide +kernel)

private def r1 : FourthWireRow := ⟨![27392, 25856, 18176, 14848], ![27648, 25984, 18304, 15104], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1 : packedUnits r1 = 24522814640591905 :=
  rowCheck_sound requests requests_checked r1 (by decide +kernel)

private def r2 : FourthWireRow := ⟨![27392, 25856, 18176, 15104], ![27648, 25984, 18304, 15360], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q2 : packedUnits r2 = 22804426444684727 :=
  rowCheck_sound requests requests_checked r2 (by decide +kernel)

private def r3 : FourthWireRow := ⟨![27392, 25856, 18176, 15360], ![27648, 25984, 18304, 15616], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q3 : packedUnits r3 = 21063075481519879 :=
  rowCheck_sound requests requests_checked r3 (by decide +kernel)

private def r4 : FourthWireRow := ⟨![27392, 25856, 18176, 15616], ![27648, 25984, 18304, 15872], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q4 : packedUnits r4 = 19294552453067438 :=
  rowCheck_sound requests requests_checked r4 (by decide +kernel)

private def r5 : FourthWireRow := ⟨![27392, 25856, 18176, 15872], ![27648, 25984, 18304, 16128], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q5 : packedUnits r5 = 17703571996156612 :=
  rowCheck_sound requests requests_checked r5 (by decide +kernel)

private def r6 : FourthWireRow := ⟨![27392, 25856, 18176, 16128], ![27648, 25984, 18304, 16384], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q6 : packedUnits r6 = 18337709218377098 :=
  rowCheck_sound requests requests_checked r6 (by decide +kernel)

private def r7 : FourthWireRow := ⟨![27392, 25856, 18176, 16384], ![27648, 25984, 18304, 16640], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q7 : packedUnits r7 = 18974450907441879 :=
  rowCheck_sound requests requests_checked r7 (by decide +kernel)

private def r8 : FourthWireRow := ⟨![27392, 25856, 18176, 16640], ![27648, 25984, 18304, 16896], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q8 : packedUnits r8 = 19614342529546873 :=
  rowCheck_sound requests requests_checked r8 (by decide +kernel)

private def r9 : FourthWireRow := ⟨![27392, 25856, 18176, 16896], ![27648, 25984, 18304, 17152], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q9 : packedUnits r9 = 20257922041255738 :=
  rowCheck_sound requests requests_checked r9 (by decide +kernel)

private def r10 : FourthWireRow := ⟨![27392, 25856, 18176, 17152], ![27648, 25984, 18304, 17408], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q10 : packedUnits r10 = 20905721602920767 :=
  rowCheck_sound requests requests_checked r10 (by decide +kernel)

private def r11 : FourthWireRow := ⟨![27392, 25856, 18176, 17408], ![27648, 25984, 18304, 17664], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q11 : packedUnits r11 = 21558269207559483 :=
  rowCheck_sound requests requests_checked r11 (by decide +kernel)

private def r12 : FourthWireRow := ⟨![27392, 25856, 18176, 17664], ![27648, 25984, 18304, 17920], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q12 : packedUnits r12 = 22216090237833311 :=
  rowCheck_sound requests requests_checked r12 (by decide +kernel)

private def r13 : FourthWireRow := ⟨![27392, 25856, 18176, 17920], ![27648, 25984, 18304, 18176], 12⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q13 : packedUnits r13 = 22879708962663732 :=
  rowCheck_sound requests requests_checked r13 (by decide +kernel)

private def r14 : FourthWireRow := ⟨![27392, 25856, 18304, 9344], ![27648, 26112, 18432, 9472], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q14 : packedUnits r14 = 5699014823976456 :=
  rowCheck_sound requests requests_checked r14 (by decide +kernel)

private def r15 : FourthWireRow := ⟨![27392, 25856, 18304, 9472], ![27648, 26112, 18432, 9600], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q15 : packedUnits r15 = 6361233909367673 :=
  rowCheck_sound requests requests_checked r15 (by decide +kernel)

private def r16 : FourthWireRow := ⟨![27392, 25856, 18304, 9600], ![27648, 26112, 18432, 9664], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q16 : packedUnits r16 = 3546750810009344 :=
  rowCheck_sound requests requests_checked r16 (by decide +kernel)

private def r17 : FourthWireRow := ⟨![27392, 25856, 18304, 9664], ![27648, 26112, 18432, 9728], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q17 : packedUnits r17 = 3733239425218155 :=
  rowCheck_sound requests requests_checked r17 (by decide +kernel)

private def r18 : FourthWireRow := ⟨![27392, 25856, 18304, 9728], ![27648, 26112, 18432, 9792], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q18 : packedUnits r18 = 3925664792948125 :=
  rowCheck_sound requests requests_checked r18 (by decide +kernel)

private def r19 : FourthWireRow := ⟨![27392, 25856, 18304, 9792], ![27648, 26112, 18432, 9856], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q19 : packedUnits r19 = 4124360516632316 :=
  rowCheck_sound requests requests_checked r19 (by decide +kernel)

private def r20 : FourthWireRow := ⟨![27392, 25856, 18304, 9856], ![27648, 26112, 18432, 9920], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q20 : packedUnits r20 = 4329098262399823 :=
  rowCheck_sound requests requests_checked r20 (by decide +kernel)

private def r21 : FourthWireRow := ⟨![27392, 25856, 18304, 9920], ![27648, 26112, 18432, 9984], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q21 : packedUnits r21 = 4540276986789217 :=
  rowCheck_sound requests requests_checked r21 (by decide +kernel)

private def r22 : FourthWireRow := ⟨![27392, 25856, 18304, 9984], ![27648, 26112, 18432, 10048], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q22 : packedUnits r22 = 4757640572574821 :=
  rowCheck_sound requests requests_checked r22 (by decide +kernel)

private def r23 : FourthWireRow := ⟨![27392, 25856, 18304, 10048], ![27648, 26112, 18432, 10112], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q23 : packedUnits r23 = 4982095370287287 :=
  rowCheck_sound requests requests_checked r23 (by decide +kernel)

private def r24 : FourthWireRow := ⟨![27392, 25856, 18304, 10112], ![27648, 26112, 18432, 10176], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q24 : packedUnits r24 = 5213137977366102 :=
  rowCheck_sound requests requests_checked r24 (by decide +kernel)

private def r25 : FourthWireRow := ⟨![27392, 25856, 18304, 10176], ![27648, 26112, 18432, 10240], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q25 : packedUnits r25 = 5451513617082174 :=
  rowCheck_sound requests requests_checked r25 (by decide +kernel)

private def r26 : FourthWireRow := ⟨![27392, 25856, 18304, 10240], ![27648, 26112, 18432, 10304], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q26 : packedUnits r26 = 5696613756896524 :=
  rowCheck_sound requests requests_checked r26 (by decide +kernel)

private def r27 : FourthWireRow := ⟨![27392, 25856, 18304, 10304], ![27648, 26112, 18432, 10368], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q27 : packedUnits r27 = 5948045681596256 :=
  rowCheck_sound requests requests_checked r27 (by decide +kernel)

private def r28 : FourthWireRow := ⟨![27392, 25856, 18304, 10368], ![27648, 26112, 18432, 10432], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q28 : packedUnits r28 = 6207813604944454 :=
  rowCheck_sound requests requests_checked r28 (by decide +kernel)

private def r29 : FourthWireRow := ⟨![27392, 25856, 18304, 10432], ![27648, 26112, 18432, 10496], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q29 : packedUnits r29 = 6474544597756448 :=
  rowCheck_sound requests requests_checked r29 (by decide +kernel)

private def r30 : FourthWireRow := ⟨![27392, 25856, 18304, 10496], ![27648, 26112, 18432, 10560], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q30 : packedUnits r30 = 6748710560194558 :=
  rowCheck_sound requests requests_checked r30 (by decide +kernel)

private def r31 : FourthWireRow := ⟨![27392, 25856, 18304, 10560], ![27648, 26112, 18432, 10624], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q31 : packedUnits r31 = 7030759411218096 :=
  rowCheck_sound requests requests_checked r31 (by decide +kernel)

private def r32 : FourthWireRow := ⟨![27392, 25856, 18304, 10624], ![27648, 26112, 18432, 10688], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q32 : packedUnits r32 = 7321148332252125 :=
  rowCheck_sound requests requests_checked r32 (by decide +kernel)

private def r33 : FourthWireRow := ⟨![27392, 25856, 18304, 10688], ![27648, 26112, 18432, 10752], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q33 : packedUnits r33 = 7618851803194856 :=
  rowCheck_sound requests requests_checked r33 (by decide +kernel)

private def r34 : FourthWireRow := ⟨![27392, 25856, 18304, 10752], ![27648, 26112, 18432, 10816], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q34 : packedUnits r34 = 7925132262705284 :=
  rowCheck_sound requests requests_checked r34 (by decide +kernel)

private def r35 : FourthWireRow := ⟨![27392, 25856, 18304, 10816], ![27648, 26112, 18432, 10880], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q35 : packedUnits r35 = 8241590010884907 :=
  rowCheck_sound requests requests_checked r35 (by decide +kernel)

private def r36 : FourthWireRow := ⟨![27392, 25856, 18304, 10880], ![27648, 26112, 18432, 10944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q36 : packedUnits r36 = 8564310864684937 :=
  rowCheck_sound requests requests_checked r36 (by decide +kernel)

private def r37 : FourthWireRow := ⟨![27392, 25856, 18304, 10944], ![27648, 26112, 18432, 11008], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q37 : packedUnits r37 = 8896338029112392 :=
  rowCheck_sound requests requests_checked r37 (by decide +kernel)

private def r38 : FourthWireRow := ⟨![27392, 25856, 18304, 11008], ![27648, 25984, 18432, 11072], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q38 : packedUnits r38 = 4641687199128917 :=
  rowCheck_sound requests requests_checked r38 (by decide +kernel)

private def r39 : FourthWireRow := ⟨![27392, 25856, 18304, 11072], ![27648, 25984, 18432, 11136], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q39 : packedUnits r39 = 4818167993191316 :=
  rowCheck_sound requests requests_checked r39 (by decide +kernel)

private def r40 : FourthWireRow := ⟨![27392, 25856, 18304, 11136], ![27648, 25984, 18432, 11200], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q40 : packedUnits r40 = 4999625254859302 :=
  rowCheck_sound requests requests_checked r40 (by decide +kernel)

private def r41 : FourthWireRow := ⟨![27392, 25856, 18304, 11200], ![27648, 25984, 18432, 11264], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q41 : packedUnits r41 = 5184962208165135 :=
  rowCheck_sound requests requests_checked r41 (by decide +kernel)

private def r42 : FourthWireRow := ⟨![27392, 25856, 18304, 11264], ![27648, 25984, 18432, 11328], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q42 : packedUnits r42 = 5375950861218742 :=
  rowCheck_sound requests requests_checked r42 (by decide +kernel)

private def r43 : FourthWireRow := ⟨![27392, 25856, 18304, 11328], ![27648, 25984, 18432, 11392], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q43 : packedUnits r43 = 5572146104150199 :=
  rowCheck_sound requests requests_checked r43 (by decide +kernel)

private def r44 : FourthWireRow := ⟨![27392, 25856, 18304, 11392], ![27648, 25984, 18432, 11456], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q44 : packedUnits r44 = 5773144537051218 :=
  rowCheck_sound requests requests_checked r44 (by decide +kernel)

private def r45 : FourthWireRow := ⟨![27392, 25856, 18304, 11456], ![27648, 26112, 18432, 11520], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q45 : packedUnits r45 = 11901591353472180 :=
  rowCheck_sound requests requests_checked r45 (by decide +kernel)

private def r46 : FourthWireRow := ⟨![27392, 25856, 18304, 11520], ![27648, 26112, 18432, 11584], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q46 : packedUnits r46 = 12297772145006018 :=
  rowCheck_sound requests requests_checked r46 (by decide +kernel)

private def r47 : FourthWireRow := ⟨![27392, 25856, 18304, 11584], ![27648, 26112, 18432, 11648], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q47 : packedUnits r47 = 12587485743303482 :=
  rowCheck_sound requests requests_checked r47 (by decide +kernel)

private def r48 : FourthWireRow := ⟨![27392, 25856, 18304, 11648], ![27648, 26112, 18432, 11712], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q48 : packedUnits r48 = 12884489077314749 :=
  rowCheck_sound requests requests_checked r48 (by decide +kernel)

private def r49 : FourthWireRow := ⟨![27392, 25856, 18304, 11712], ![27648, 26112, 18432, 11776], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q49 : packedUnits r49 = 13189017407826629 :=
  rowCheck_sound requests requests_checked r49 (by decide +kernel)

private def r50 : FourthWireRow := ⟨![27392, 25856, 18304, 12288], ![27648, 25984, 18432, 12416], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q50 : packedUnits r50 = 15386390558769943 :=
  rowCheck_sound requests requests_checked r50 (by decide +kernel)

private def r51 : FourthWireRow := ⟨![27392, 25856, 18304, 12416], ![27520, 26112, 18432, 12544], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q51 : packedUnits r51 = 15646259733201450 :=
  rowCheck_sound requests requests_checked r51 (by decide +kernel)

private def r52 : FourthWireRow := ⟨![27392, 25856, 18304, 12544], ![27520, 26112, 18432, 12672], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q52 : packedUnits r52 = 15585625224343016 :=
  rowCheck_sound requests requests_checked r52 (by decide +kernel)

private def r53 : FourthWireRow := ⟨![27392, 25856, 18304, 12672], ![27520, 26112, 18432, 12800], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q53 : packedUnits r53 = 15384889405820696 :=
  rowCheck_sound requests requests_checked r53 (by decide +kernel)

private def r54 : FourthWireRow := ⟨![27392, 25856, 18304, 12800], ![27648, 26112, 18432, 12928], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q54 : packedUnits r54 = 29407765092348644 :=
  rowCheck_sound requests requests_checked r54 (by decide +kernel)

private def r55 : FourthWireRow := ⟨![27392, 25856, 18304, 12928], ![27648, 26112, 18432, 13056], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q55 : packedUnits r55 = 29618654979799613 :=
  rowCheck_sound requests requests_checked r55 (by decide +kernel)

private def r56 : FourthWireRow := ⟨![27392, 25856, 18304, 13056], ![27648, 26112, 18432, 13184], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q56 : packedUnits r56 = 29830764605100346 :=
  rowCheck_sound requests requests_checked r56 (by decide +kernel)

private def r57 : FourthWireRow := ⟨![27392, 25856, 18304, 13184], ![27648, 26112, 18432, 13312], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q57 : packedUnits r57 = 30044129798367989 :=
  rowCheck_sound requests requests_checked r57 (by decide +kernel)

private def r58 : FourthWireRow := ⟨![27392, 25856, 18304, 13312], ![27648, 26112, 18432, 13440], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q58 : packedUnits r58 = 30258786221408845 :=
  rowCheck_sound requests requests_checked r58 (by decide +kernel)

private def r59 : FourthWireRow := ⟨![27392, 25856, 18304, 13440], ![27648, 26112, 18432, 13568], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q59 : packedUnits r59 = 30474769400391898 :=
  rowCheck_sound requests requests_checked r59 (by decide +kernel)

private def r60 : FourthWireRow := ⟨![27392, 25856, 18304, 13568], ![27648, 26112, 18432, 13696], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q60 : packedUnits r60 = 30692114757300520 :=
  rowCheck_sound requests requests_checked r60 (by decide +kernel)

private def r61 : FourthWireRow := ⟨![27392, 25856, 18304, 13696], ![27648, 26112, 18432, 13824], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q61 : packedUnits r61 = 30910857640259117 :=
  rowCheck_sound requests requests_checked r61 (by decide +kernel)

private def r62 : FourthWireRow := ⟨![27392, 25856, 18304, 13824], ![27648, 25984, 18432, 14080], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q62 : packedUnits r62 = 30839154656617557 :=
  rowCheck_sound requests requests_checked r62 (by decide +kernel)

private def r63 : FourthWireRow := ⟨![27392, 25856, 18304, 14080], ![27648, 25984, 18432, 14336], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q63 : packedUnits r63 = 30009515844761103 :=
  rowCheck_sound requests requests_checked r63 (by decide +kernel)

private def archivedRows : List FourthWireRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem indexedBytes_eq : encodeRows archivedRows = archiveBlockBytesIndexed 870192 64 := by
  decide +kernel

theorem units_870192_870256 : unitsAt 870192 64 = 889827492670990737 := by
  apply unitsAt_eq_of_encode 870192 64 archivedRows indexedBytes_eq
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63]
  norm_num

end ImbalancedChen.P1OriginalFourthManifest58Q80
