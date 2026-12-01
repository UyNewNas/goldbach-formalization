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
  (0, 1208925819614629174706176), (6, 1206272619643281899798377), (27, 1197037192847907021437614), (84, 1172361835386941751194914),
  (96, 1167238913903248494518667), (106, 1162988649218986184297817), (158, 1141159763302030782842900), (169, 1136599944701300522435349),
  (186, 1129592124818511278766151), (187, 1129181374009532380829367), (233, 1110461925498048957753743), (255, 1101628871748221625952283),
  (266, 1097241005094816468751923), (278, 1092475866068499107183916), (308, 1080660855012706815232968), (342, 1067437313494452974775096),
  (347, 1065507449907936464595618), (371, 1056296284337116449760141), (384, 1051342711378807317560696), (429, 1034387395109368285670304),
  (430, 1034013955378452059578512), (465, 1021033970569247680855034), (512, 1003876488718471497234298), (518, 1001708357041524274410486),
  (539, 994158977608698234953170), (560, 986669919591670769599784), (596, 973970114260527645348223), (608, 969775314833710279174486),
  (618, 966294205200254660334107), (656, 953185523276336341273035), (681, 944663412876163622040690), (698, 938914043237875662729811),
  (699, 938576988432304838908198), (753, 920562563724268019625353), (767, 915951304251529009431673), (778, 912345046787863583269695),
  (790, 908427786532512727550030), (852, 888464855229570976221522), (854, 887828506417656384168765), (859, 886239694958768036154057),
  (883, 878654181060313109801011), (941, 860597508137893450185090), (942, 860289554466375519339728), (951, 857523056453268564702524),
  (977, 849582086654879534419791), (1024, 835417682345575783341892), (1030, 833626900986277057072580), (1052, 827094108167818477590398),
  (1072, 821200432886962352890181), (1108, 810699108621739606924761), (1120, 807229013607408104548585), (1154, 797478482623123676673376),
  (1168, 793498227043872956450811), (1193, 786440391642323654921922), (1211, 781397926518698505308790), (1257, 768658717078084751814964),
  (1265, 766464561396698845704539), (1279, 762639867580177205100930), (1302, 756397834212173973162658), (1362, 740353140493319421082422),
  (1364, 739824193051657357691804), (1366, 739295621226223791543571), (1395, 731673341794790935446809), (1454, 716405502387687182270190),
  (1463, 714104362058338251493579), (1467, 713083975588158992621223), (1489, 707497491811665377955959), (1542, 694215378676119880422018),
  (1564, 688774218265550429596719), (1574, 686314795265816436428298), (1584, 683863966875298937511729), (1632, 672218509637363184310658),
  (1666, 664086839840957078753113), (1680, 660766383030091737216803), (1683, 660056957571441150215762), (1723, 650668260505611097535367),
  (1769, 640031028122434593939914), (1777, 638198300642263760896840), (1792, 634775565802142742335142), (1814, 629787517610507041399965),
  (1874, 616374447544877900000720), (1876, 615932097707617507747344), (1904, 609771010291729079400037), (1907, 609114400239079569068910),
  (1975, 594410906470654295531762), (1979, 593556607084066470637044), (2001, 588878777750353709256522), (2016, 585709439052958015959632),
  (2076, 573192930714702876773313), (2086, 571131591138294774723674), (2096, 569077248446122057194858), (2130, 562144455992504558260647),
  (2178, 552492114828443173007997), (2192, 549706283163464162242325), (2195, 549111034319140661891813), (2245, 539278579201230745727739),
  (2281, 532301280028749768265976), (2289, 530762236015481004321434), (2304, 527887683766047136426805), (2362, 516908262924388962897944),
  (2386, 512427279945735130278428), (2388, 512055491632900286773706), (2416, 506876559970507539236281), (2481, 495039698061661229181098),
  (2487, 493959988473676701189598), (2491, 493241384363039925138482), (2528, 486639629756129981522359), (2588, 476105863055837478139436),
  (2598, 474370627058401411178290), (2601, 473851182275762478225087), (2642, 466803848273698798736386), (2690, 458674487746549249793716),
  (2707, 455826283389991072133396), (2722, 453326474588262345351622), (2757, 447541734319306145377862), (2793, 441661317482684652152361),
  (2816, 437940923927360679121276), (2845, 433290175103828749708664), (2874, 428683816323595778544502), (2898, 424904902877301325618813),
  (2928, 420223189692106698280986), (2970, 413746180380193693927049), (2993, 410237082718095182709616), (3003, 408719666926787825978755),
  (3040, 403148501438811298057882), (3097, 394697625100098896709564), (3110, 392792329743726215343318), (3113, 392353801992340905428792),
  (3154, 386403744312596648414481), (3219, 377133504042288876333848), (3225, 376287725772476222255897), (3234, 375022178553375145581361),
  (3269, 370135997845497682747841), (3328, 362025273382229077558965), (3355, 358365615537933462481584), (3357, 358095816564592485041966),
  (3386, 354203547375288819357633), (3440, 347053733093296950159438), (3482, 341579582326544648132580), (3486, 341062152615840688447134),
  (3505, 338613599863590157291852), (3552, 332621726484721261516167), (3609, 325477670421740854328024), (3620, 324114278873083148728276),
  (3625, 323496177269953532349033), (3666, 318465741737958690244544), (3737, 309912686862866467767733), (3746, 308842632631541844166611),
  (3781, 304711171734454984132266), (3867, 294758561881587845064091), (3869, 294530427115995329902861), (3898, 291239226896968258516415),
  (3994, 280564861602978330607908), (3998, 280127351206098047909431), (4017, 278057003537250784196916), (4121, 266950651740696981709369),
  (4132, 265797986651628423300580), (4137, 265275424738044269082363), (4249, 253792582033773924084323), (4258, 252888108381314288194903),
  (4379, 240985156819402090005011), (4381, 240792382056637098493993), (4506, 228993656558638956125927), (4510, 228624106572194839115446),
  (4633, 217496835785545724157408), (4644, 216523713976209117908759), (4761, 206391241560581721686475), (4891, 195588638055730636478257),
  (5022, 185170537416485834531128), (5156, 174981252802169276034692) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r0 : FourthWireRow := ⟨![27392, 25856, 18688, 9280], ![27648, 26112, 18944, 9344], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q0 : packedUnits r0 = 5794554278464259 :=
  rowCheck_sound requests requests_checked r0 (by decide +kernel)

private def r1 : FourthWireRow := ⟨![27392, 25856, 18688, 9344], ![27648, 26112, 18944, 9408], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q1 : packedUnits r1 = 6127104383281643 :=
  rowCheck_sound requests requests_checked r1 (by decide +kernel)

private def r2 : FourthWireRow := ⟨![27392, 25856, 18688, 9408], ![27648, 26112, 18944, 9472], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q2 : packedUnits r2 = 6468265481423663 :=
  rowCheck_sound requests requests_checked r2 (by decide +kernel)

private def r3 : FourthWireRow := ⟨![27392, 25856, 18688, 9472], ![27648, 26112, 18944, 9536], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q3 : packedUnits r3 = 6823009640837697 :=
  rowCheck_sound requests requests_checked r3 (by decide +kernel)

private def r4 : FourthWireRow := ⟨![27392, 25856, 18688, 9536], ![27648, 26112, 18944, 9600], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q4 : packedUnits r4 = 7188947154308159 :=
  rowCheck_sound requests requests_checked r4 (by decide +kernel)

private def r5 : FourthWireRow := ⟨![27392, 25856, 18688, 9600], ![27648, 26112, 18944, 9664], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q5 : packedUnits r5 = 7568980372375264 :=
  rowCheck_sound requests requests_checked r5 (by decide +kernel)

private def r6 : FourthWireRow := ⟨![27392, 25856, 18688, 9664], ![27648, 26112, 18816, 9728], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q6 : packedUnits r6 = 4007312549808442 :=
  rowCheck_sound requests requests_checked r6 (by decide +kernel)

private def r7 : FourthWireRow := ⟨![27392, 25856, 18688, 9728], ![27648, 26112, 18816, 9792], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q7 : packedUnits r7 = 4210154821348607 :=
  rowCheck_sound requests requests_checked r7 (by decide +kernel)

private def r8 : FourthWireRow := ⟨![27392, 25856, 18688, 9792], ![27648, 26112, 18816, 9856], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q8 : packedUnits r8 = 4418750518757994 :=
  rowCheck_sound requests requests_checked r8 (by decide +kernel)

private def r9 : FourthWireRow := ⟨![27392, 25856, 18688, 9856], ![27648, 26112, 18816, 9920], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q9 : packedUnits r9 = 4634810021395411 :=
  rowCheck_sound requests requests_checked r9 (by decide +kernel)

private def r10 : FourthWireRow := ⟨![27392, 25856, 18688, 9920], ![27648, 26112, 18816, 9984], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q10 : packedUnits r10 = 4858526945495682 :=
  rowCheck_sound requests requests_checked r10 (by decide +kernel)

private def r11 : FourthWireRow := ⟨![27392, 25856, 18688, 9984], ![27648, 26112, 18816, 10048], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q11 : packedUnits r11 = 5088218341630253 :=
  rowCheck_sound requests requests_checked r11 (by decide +kernel)

private def r12 : FourthWireRow := ⟨![27392, 25856, 18688, 10048], ![27648, 26112, 18816, 10112], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q12 : packedUnits r12 = 5323849771619180 :=
  rowCheck_sound requests requests_checked r12 (by decide +kernel)

private def r13 : FourthWireRow := ⟨![27392, 25856, 18688, 10112], ![27648, 26112, 18816, 10176], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q13 : packedUnits r13 = 5567418596406944 :=
  rowCheck_sound requests requests_checked r13 (by decide +kernel)

private def r14 : FourthWireRow := ⟨![27392, 25856, 18688, 10176], ![27648, 26112, 18816, 10240], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q14 : packedUnits r14 = 5816995244375175 :=
  rowCheck_sound requests requests_checked r14 (by decide +kernel)

private def r15 : FourthWireRow := ⟨![27392, 25856, 18688, 10240], ![27648, 26112, 18816, 10304], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q15 : packedUnits r15 = 6076947109976469 :=
  rowCheck_sound requests requests_checked r15 (by decide +kernel)

private def r16 : FourthWireRow := ⟨![27392, 25856, 18688, 10304], ![27648, 26112, 18816, 10368], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q16 : packedUnits r16 = 6340830183114991 :=
  rowCheck_sound requests requests_checked r16 (by decide +kernel)

private def r17 : FourthWireRow := ⟨![27392, 25856, 18688, 10368], ![27648, 26112, 18816, 10432], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q17 : packedUnits r17 = 6615487953534299 :=
  rowCheck_sound requests requests_checked r17 (by decide +kernel)

private def r18 : FourthWireRow := ⟨![27392, 25856, 18688, 10432], ![27648, 26112, 18816, 10496], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q18 : packedUnits r18 = 6896419460026398 :=
  rowCheck_sound requests requests_checked r18 (by decide +kernel)

private def r19 : FourthWireRow := ⟨![27392, 25856, 18688, 10496], ![27648, 26112, 18816, 10560], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q19 : packedUnits r19 = 7183537293902857 :=
  rowCheck_sound requests requests_checked r19 (by decide +kernel)

private def r20 : FourthWireRow := ⟨![27392, 25856, 18688, 10560], ![27648, 26112, 18816, 10624], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q20 : packedUnits r20 = 7482129450521994 :=
  rowCheck_sound requests requests_checked r20 (by decide +kernel)

private def r21 : FourthWireRow := ⟨![27392, 25856, 18688, 10624], ![27648, 26112, 18816, 10688], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q21 : packedUnits r21 = 7787110662381356 :=
  rowCheck_sound requests requests_checked r21 (by decide +kernel)

private def r22 : FourthWireRow := ⟨![27392, 25856, 18688, 10688], ![27648, 26112, 18816, 10752], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q22 : packedUnits r22 = 8101276889382179 :=
  rowCheck_sound requests requests_checked r22 (by decide +kernel)

private def r23 : FourthWireRow := ⟨![27392, 25856, 18688, 10752], ![27648, 26112, 18816, 10816], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q23 : packedUnits r23 = 8424835342688763 :=
  rowCheck_sound requests requests_checked r23 (by decide +kernel)

private def r24 : FourthWireRow := ⟨![27392, 25856, 18688, 10816], ![27648, 26112, 18816, 10880], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q24 : packedUnits r24 = 8754854515992563 :=
  rowCheck_sound requests requests_checked r24 (by decide +kernel)

private def r25 : FourthWireRow := ⟨![27392, 25856, 18688, 10880], ![27648, 26112, 18816, 10944], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q25 : packedUnits r25 = 9097713267720245 :=
  rowCheck_sound requests requests_checked r25 (by decide +kernel)

private def r26 : FourthWireRow := ⟨![27392, 25856, 18688, 10944], ![27648, 26112, 18816, 11008], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q26 : packedUnits r26 = 9447215702198361 :=
  rowCheck_sound requests requests_checked r26 (by decide +kernel)

private def r27 : FourthWireRow := ⟨![27392, 25856, 18688, 11008], ![27648, 25984, 18816, 11072], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q27 : packedUnits r27 = 4927511867591381 :=
  rowCheck_sound requests requests_checked r27 (by decide +kernel)

private def r28 : FourthWireRow := ⟨![27392, 25856, 18688, 11072], ![27648, 25984, 18816, 11136], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q28 : packedUnits r28 = 5113277210953872 :=
  rowCheck_sound requests requests_checked r28 (by decide +kernel)

private def r29 : FourthWireRow := ⟨![27392, 25856, 18688, 11136], ![27648, 25984, 18816, 11200], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q29 : packedUnits r29 = 5304282043506289 :=
  rowCheck_sound requests requests_checked r29 (by decide +kernel)

private def r30 : FourthWireRow := ⟨![27392, 25856, 18688, 11200], ![27648, 25984, 18816, 11264], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q30 : packedUnits r30 = 5500637296176914 :=
  rowCheck_sound requests requests_checked r30 (by decide +kernel)

private def r31 : FourthWireRow := ⟨![27392, 25856, 18688, 11264], ![27648, 26112, 18816, 11328], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q31 : packedUnits r31 = 11344917571519422 :=
  rowCheck_sound requests requests_checked r31 (by decide +kernel)

private def r32 : FourthWireRow := ⟨![27392, 25856, 18688, 11328], ![27648, 26112, 18816, 11392], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q32 : packedUnits r32 = 11757521000077757 :=
  rowCheck_sound requests requests_checked r32 (by decide +kernel)

private def r33 : FourthWireRow := ⟨![27392, 25856, 18688, 11392], ![27648, 26112, 18816, 11456], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q33 : packedUnits r33 = 12181450449721983 :=
  rowCheck_sound requests requests_checked r33 (by decide +kernel)

private def r34 : FourthWireRow := ⟨![27392, 25856, 18688, 11456], ![27648, 26112, 18816, 11520], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q34 : packedUnits r34 = 12478905979357750 :=
  rowCheck_sound requests requests_checked r34 (by decide +kernel)

private def r35 : FourthWireRow := ⟨![27392, 25856, 18688, 11520], ![27648, 26112, 18816, 11584], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q35 : packedUnits r35 = 12776669087858154 :=
  rowCheck_sound requests requests_checked r35 (by decide +kernel)

private def r36 : FourthWireRow := ⟨![27392, 25856, 18688, 11584], ![27648, 26112, 18816, 11648], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q36 : packedUnits r36 = 13081599705111177 :=
  rowCheck_sound requests requests_checked r36 (by decide +kernel)

private def r37 : FourthWireRow := ⟨![27392, 25856, 18688, 11648], ![27648, 26112, 18816, 11712], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q37 : packedUnits r37 = 13393811773221462 :=
  rowCheck_sound requests requests_checked r37 (by decide +kernel)

private def r38 : FourthWireRow := ⟨![27392, 25856, 18688, 11712], ![27648, 26112, 18816, 11776], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q38 : packedUnits r38 = 13713419044472018 :=
  rowCheck_sound requests requests_checked r38 (by decide +kernel)

private def r39 : FourthWireRow := ⟨![27392, 25856, 18688, 11776], ![27648, 26112, 18816, 11840], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q39 : packedUnits r39 = 14040534920042042 :=
  rowCheck_sound requests requests_checked r39 (by decide +kernel)

private def r40 : FourthWireRow := ⟨![27392, 25856, 18688, 11840], ![27648, 26112, 18816, 11904], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q40 : packedUnits r40 = 14248760079784729 :=
  rowCheck_sound requests requests_checked r40 (by decide +kernel)

private def r41 : FourthWireRow := ⟨![27392, 25856, 18688, 11904], ![27648, 26112, 18816, 11968], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q41 : packedUnits r41 = 14461150855968007 :=
  rowCheck_sound requests requests_checked r41 (by decide +kernel)

private def r42 : FourthWireRow := ⟨![27392, 25856, 18688, 11968], ![27648, 26112, 18816, 12032], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q42 : packedUnits r42 = 14677749988293763 :=
  rowCheck_sound requests requests_checked r42 (by decide +kernel)

private def r43 : FourthWireRow := ⟨![27392, 25856, 18688, 12032], ![27648, 26112, 18816, 12096], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q43 : packedUnits r43 = 14898598710785384 :=
  rowCheck_sound requests requests_checked r43 (by decide +kernel)

private def r44 : FourthWireRow := ⟨![27392, 25856, 18688, 12096], ![27648, 26112, 18816, 12160], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q44 : packedUnits r44 = 15126074765447209 :=
  rowCheck_sound requests requests_checked r44 (by decide +kernel)

private def r45 : FourthWireRow := ⟨![27392, 25856, 18688, 12160], ![27648, 25984, 18816, 12288], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q45 : packedUnits r45 = 15393604251774571 :=
  rowCheck_sound requests requests_checked r45 (by decide +kernel)

private def r46 : FourthWireRow := ⟨![27392, 25856, 18688, 12288], ![27648, 26112, 18816, 12352], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q46 : packedUnits r46 = 15651346948099723 :=
  rowCheck_sound requests requests_checked r46 (by decide +kernel)

private def r47 : FourthWireRow := ⟨![27392, 25856, 18688, 12352], ![27648, 26112, 18816, 12416], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q47 : packedUnits r47 = 15700620805679359 :=
  rowCheck_sound requests requests_checked r47 (by decide +kernel)

private def r48 : FourthWireRow := ⟨![27392, 25856, 18688, 12416], ![27520, 26112, 18944, 12480], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q48 : packedUnits r48 = 15880958006194344 :=
  rowCheck_sound requests requests_checked r48 (by decide +kernel)

private def r49 : FourthWireRow := ⟨![27392, 25856, 18688, 12480], ![27520, 26112, 18944, 12544], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q49 : packedUnits r49 = 15934700452373160 :=
  rowCheck_sound requests requests_checked r49 (by decide +kernel)

private def r50 : FourthWireRow := ⟨![27392, 25856, 18688, 12544], ![27520, 26112, 18944, 12672], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q50 : packedUnits r50 = 31409331873966778 :=
  rowCheck_sound requests requests_checked r50 (by decide +kernel)

private def r51 : FourthWireRow := ⟨![27392, 25856, 18688, 12672], ![27520, 26112, 18944, 12800], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q51 : packedUnits r51 = 30765960964297488 :=
  rowCheck_sound requests requests_checked r51 (by decide +kernel)

private def r52 : FourthWireRow := ⟨![27392, 25856, 18688, 12800], ![27520, 26112, 18944, 12928], 9⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q52 : packedUnits r52 = 29857782469642724 :=
  rowCheck_sound requests requests_checked r52 (by decide +kernel)

private def r53 : FourthWireRow := ⟨![27392, 25856, 18688, 12928], ![27648, 26112, 18816, 13056], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q53 : packedUnits r53 = 29778004359718507 :=
  rowCheck_sound requests requests_checked r53 (by decide +kernel)

private def r54 : FourthWireRow := ⟨![27392, 25856, 18688, 13056], ![27648, 26112, 18816, 13184], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q54 : packedUnits r54 = 29993072864570309 :=
  rowCheck_sound requests requests_checked r54 (by decide +kernel)

private def r55 : FourthWireRow := ⟨![27392, 25856, 18688, 13184], ![27648, 26112, 18816, 13312], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q55 : packedUnits r55 = 30209456310476204 :=
  rowCheck_sound requests requests_checked r55 (by decide +kernel)

private def r56 : FourthWireRow := ⟨![27392, 25856, 18688, 13312], ![27648, 26112, 18816, 13440], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q56 : packedUnits r56 = 30427191218109975 :=
  rowCheck_sound requests requests_checked r56 (by decide +kernel)

private def r57 : FourthWireRow := ⟨![27392, 25856, 18688, 13440], ![27648, 26112, 18816, 13568], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q57 : packedUnits r57 = 30646314000994564 :=
  rowCheck_sound requests requests_checked r57 (by decide +kernel)

private def r58 : FourthWireRow := ⟨![27392, 25856, 18688, 13568], ![27648, 26112, 18816, 13696], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q58 : packedUnits r58 = 30866860997265958 :=
  rowCheck_sound requests requests_checked r58 (by decide +kernel)

private def r59 : FourthWireRow := ⟨![27392, 25856, 18688, 13696], ![27648, 26112, 18816, 13824], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q59 : packedUnits r59 = 31088868500345051 :=
  rowCheck_sound requests requests_checked r59 (by decide +kernel)

private def r60 : FourthWireRow := ⟨![27392, 25856, 18688, 13824], ![27648, 25984, 18944, 13952], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q60 : packedUnits r60 = 31092070758306372 :=
  rowCheck_sound requests requests_checked r60 (by decide +kernel)

private def r61 : FourthWireRow := ⟨![27392, 25856, 18688, 13952], ![27648, 25984, 18944, 14080], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q61 : packedUnits r61 = 31155768829737274 :=
  rowCheck_sound requests requests_checked r61 (by decide +kernel)

private def r62 : FourthWireRow := ⟨![27392, 25856, 18688, 14080], ![27648, 25984, 18944, 14208], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q62 : packedUnits r62 = 30739182175057851 :=
  rowCheck_sound requests requests_checked r62 (by decide +kernel)

private def r63 : FourthWireRow := ⟨![27392, 25856, 18688, 14208], ![27648, 25984, 18944, 14336], 10⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q63 : packedUnits r63 = 29952200526955931 :=
  rowCheck_sound requests requests_checked r63 (by decide +kernel)

private def archivedRows : List FourthWireRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem indexedBytes_eq : encodeRows archivedRows = archiveBlockBytesIndexed 870448 64 := by
  decide +kernel

theorem units_870448_870512 : unitsAt 870448 64 = 891675424616424304 := by
  apply unitsAt_eq_of_encode 870448 64 archivedRows indexedBytes_eq
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63]
  norm_num

end ImbalancedChen.P1OriginalFourthManifest58Q80
