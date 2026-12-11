import RowBatchBinding
import DFS260ConcreteProviderPilot

/-! Design-only alternative to 71 per-read statements. No compilation or acceptance.
Exact candidate inputs from DFS260_EXACT_CANDIDATE_INPUTS_20261211.json.
All 46 local checks are explicit inputs; canonical equality is separate.
No import of an unbuilt global canonical root. No unconditional claim. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DCap
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31DFS260Batched
open F031V31

def localT0470 : List (ℕ × HistoricNode) := [(69, ⟨1925861479652951928436211, 1925861482591861585233199, 1926898511518312868809032, 1926898513257854555112750⟩), (70, ⟨1925882279078564002066850, 1925882282017532176865983, 1926919141095621189896666, 1926919142835212388712449⟩)]
def localT0502 : List (ℕ × HistoricNode) := [(90, ⟨2011398401607538639646931, 2011398404790745165241603, 2011922317429440977958920, 2011922319375521185543274⟩), (91, ⟨2011419159601328718808529, 2011419162784595389445239, 2011942987493043048889826, 2011942989439174073094272⟩)]
def localT0509 : List (ℕ × HistoricNode) := [(24, ⟨2028625179988358573408241, 2028625183221617357573004, 2029080812262576556150296, 2029080814250941942955241⟩), (25, ⟨2028645932420574185457378, 2028645935653893432238389, 2029101487859343483734902, 2029101489847759946006053⟩)]
def localT0512 : List (ℕ × HistoricNode) := [(40, ⟨2036925663515702836170110, 2036925666773176980807805, 2037351539829368142674881, 2037351541838188517554776⟩), (41, ⟨2036946413521065674350047, 2036946416778600433420378, 2037372217851646315895127, 2037372219860517890508168⟩)]
def localT0520 : List (ℕ × HistoricNode) := [(77, ⟨2058938296051562247335993, 2058938299373560190130556, 2059294054257134372323142, 2059294056320451759738232⟩), (78, ⟨2058959040327223404662276, 2058959043649282360752294, 2059314738032837119308378, 2059314740096206034576878⟩)]
def localT0546 : List (ℕ × HistoricNode) := [(7, ⟨2126500921373002373891564, 2126500924895735270090972, 2126704282371648343248403, 2126704284604467837116833⟩), (8, ⟨2126521653096319447027707, 2126521656619114548011271, 2126724978869036312678589, 2126724981101908328485891⟩)]
def localT0552 : List (ℕ × HistoricNode) := [(40, ⟨2143106133124174576479623, 2143106136696847932071734, 2143283092192613087761927, 2143283094467599261535882⟩), (41, ⟨2143126862648603400513162, 2143126866221339246490947, 2143303790930233254943393, 2143303793205272191970991⟩)]
def localT0558 : List (ℕ × HistoricNode) := [(50, ⟨2159232957898412895318825, 2159232961519810679598938, 2159387469588754668948578, 2159387471904881336327710⟩), (51, ⟨2159253685544290063608065, 2159253689165750613026201, 2159408170240974934872586, 2159408172557154598731277⟩)]
def localT0564 : List (ℕ × HistoricNode) := [(107, ⟨2176332529285191793060598, 2176332532958489898921326, 2176466258122095047922388, 2176466260482045279772690⟩), (108, ⟨2176353255182817022970171, 2176353258856178182530895, 2176486960555591255049214, 2176486962915594729448961⟩)]
def localT0571 : List (ℕ × HistoricNode) := [(70, ⟨2194135378874537060060369, 2194135382602126125053833, 2194250357578518204692863, 2194250359984313217014877⟩), (71, ⟨2194156103185929490517277, 2194156106913581906682871, 2194271061626619580776563, 2194271064032468090499614⟩)]
def localT0600 : List (ℕ × HistoricNode) := [(57, ⟨2270784912637579410203189, 2270784916601827903967442, 2270844463634619915412120, 2270844466240309677515991⟩), (58, ⟨2270805632189564660018461, 2270805636153877752804087, 2270865172501709739914139, 2270865175107454081077762⟩), (79, ⟨2271240742566422136594851, 2271240746532091885139216, 2271300058926616349443963, 2271300061533506917611390⟩), (80, ⟨2271261462097960264359870, 2271261466063694619192910, 2271320767814266020483620, 2271320770421211174067691⟩)]
def localT0613 : List (ℕ × HistoricNode) := [(78, ⟨2305696153012730172858605, 2305696157086293863635524, 2305740113612930875050987, 2305740116310994854854516⟩), (79, ⟨2305716871198550609202039, 2305716875272179450570769, 2305760823849567594825607, 2305760826547686637966832⟩)]
def localT0883 : List (ℕ × HistoricNode) := [(42, ⟨3020855149691486361403685, 3020855156187787258578047, 3020855207398935922970702, 3020855212156147623638700⟩), (43, ⟨3020875863895835082564082, 3020875870392210700505383, 3020875921592100477618817, 3020875926349376070553474⟩)]
def localT0919 : List (ℕ × HistoricNode) := [(95, ⟨3117404046905415705264983, 3117404053752565464989653, 3117404070970964333044411, 3117404076028433190765381⟩), (96, ⟨3117424761106322429020853, 3117424767953548008721167, 3117424785167563879497687, 3117424790225097678246722⟩)]
def localT0937 : List (ℕ × HistoricNode) := [(121, ⟨3165668133980691362482893, 3165668141005127624411849, 3165668150085721919515142, 3165668155295102366719459⟩), (122, ⟨3165688848180772263687843, 3165688855205284881681188, 3165688864283147771130581, 3165688869492593672533613⟩)]
def localT0974 : List (ℕ × HistoricNode) := [(46, ⟨3262217018315558311530561, 3262217025698342765390951, 3262217026532478429233136, 3262217032049294001570095⟩), (47, ⟨3262237732514807525072705, 3262237739897669382107979, 3262237740730736833890399, 3262237746247618865684874⟩)]
def localT0978 : List (ℕ × HistoricNode) := [(20, ⟨3272284119138546923912067, 3272284126558975357063584, 3272284126898189557472381, 3272284132447329470261852⟩), (21, ⟨3272304833337746944847082, 3272304840758252888481941, 3272304841096497140266641, 3272304846645703615738907⟩)]
def localT1059 : List (ℕ × HistoricNode) := [(77, ⟨3488229642943627398410111, 3488229651183814755537973, 3488229647098238585346716, 3488229653352589321849473⟩), (78, ⟨3488250357142417691901402, 3488250365382684782044943, 3488250361296953303186939, 3488250367551372748054116⟩)]
def localT1072 : List (ℕ × HistoricNode) := [(104, ⟨3523257353084150911442717, 3523257361459460521823366, 3523257357138277325444669, 3523257363509098463733548⟩), (105, ⟨3523278067282925718089841, 3523278075658315408490014, 3523278071337007045404915, 3523278077707897228283986⟩)]
def localT1113 : List (ℕ × HistoricNode) := [(80, ⟨3631468327409319395715561, 3631468336205723129916308, 3631468331373027247279310, 3631468338107211380833460⟩), (81, ⟨3631489041608070033794629, 3631489050404554897921391, 3631489045571779726560274, 3631489052306033923791050⟩)]
def localT1142 : List (ℕ × HistoricNode) := [(88, ⟨3708525146747796174583657, 3708525155847362128666336, 3708525150744363038048759, 3708525157740505456821869⟩), (89, ⟨3708545860946540169023693, 3708545870046187981194025, 3708545864943121205789636, 3708545871939334396506545⟩)]
def localT1161 : List (ℕ × HistoricNode) := [(80, ⟨3758736364500212442475845, 3758736373798768447751392, 3758736368536446128907869, 3758736375704690951735323⟩), (81, ⟨3758757078698954118719228, 3758757087997592448236359, 3758757082735206003825736, 3758757089903522052609349⟩)]
def localT1279 : List (ℕ × HistoricNode) := [(127, ⟨4072577189591136134353447, 4072577200158305708266192, 4072577193963467001384096, 4072577202231668165706581⟩)]

structure TableChecks (canonicalT : ℕ → Array HistoricNode) : Prop where
  c0470 : (localT0470).all (tableReadCheck (canonicalT 470))=true
  c0502 : (localT0502).all (tableReadCheck (canonicalT 502))=true
  c0509 : (localT0509).all (tableReadCheck (canonicalT 509))=true
  c0512 : (localT0512).all (tableReadCheck (canonicalT 512))=true
  c0520 : (localT0520).all (tableReadCheck (canonicalT 520))=true
  c0546 : (localT0546).all (tableReadCheck (canonicalT 546))=true
  c0552 : (localT0552).all (tableReadCheck (canonicalT 552))=true
  c0558 : (localT0558).all (tableReadCheck (canonicalT 558))=true
  c0564 : (localT0564).all (tableReadCheck (canonicalT 564))=true
  c0571 : (localT0571).all (tableReadCheck (canonicalT 571))=true
  c0600 : (localT0600).all (tableReadCheck (canonicalT 600))=true
  c0613 : (localT0613).all (tableReadCheck (canonicalT 613))=true
  c0883 : (localT0883).all (tableReadCheck (canonicalT 883))=true
  c0919 : (localT0919).all (tableReadCheck (canonicalT 919))=true
  c0937 : (localT0937).all (tableReadCheck (canonicalT 937))=true
  c0974 : (localT0974).all (tableReadCheck (canonicalT 974))=true
  c0978 : (localT0978).all (tableReadCheck (canonicalT 978))=true
  c1059 : (localT1059).all (tableReadCheck (canonicalT 1059))=true
  c1072 : (localT1072).all (tableReadCheck (canonicalT 1072))=true
  c1113 : (localT1113).all (tableReadCheck (canonicalT 1113))=true
  c1142 : (localT1142).all (tableReadCheck (canonicalT 1142))=true
  c1161 : (localT1161).all (tableReadCheck (canonicalT 1161))=true
  c1279 : (localT1279).all (tableReadCheck (canonicalT 1279))=true

def localA0470 : List (ℕ × Pair) := [(70, (1056865708831210521274557, 1056865710758884860460136))]
def localA0502 : List (ℕ × Pair) := [(91, (1142129773897866657645212, 1142129775982470464869383))]
def localA0509 : List (ℕ × Pair) := [(25, (1159320485313354769009389, 1159320487430052754772663))]
def localA0512 : List (ℕ × Pair) := [(41, (1167605270059662788750173, 1167605272191882332947602))]
def localA0520 : List (ℕ × Pair) := [(78, (1189580949907468958584845, 1189580952081030735136376))]
def localA0546 : List (ℕ × Pair) := [(8, (1257063414795575494455610, 1257063417097634030646531))]
def localA0552 : List (ℕ × Pair) := [(41, (1273654750664606893970187, 1273654752998612824041676))]
def localA0558 : List (ℕ × Pair) := [(51, (1289769777485110613372454, 1289769779850280242048760))]
def localA0564 : List (ℕ × Pair) := [(108, (1306858424108378583358934, 1306858426506738014398050))]
def localA0571 : List (ℕ × Pair) := [(71, (1324651415016449051019663, 1324651417449522562629931))]
def localA0600 : List (ℕ × Pair) := [(58, (1401271783713633210891911, 1401271786298002668067144)), (80, (1401727490110269578629079, 1401727492695547618498539))]
def localA0613 : List (ℕ × Pair) := [(79, (1436174815827747660361044, 1436174818482003384447086))]
def localA0883 : List (ℕ × Pair) := [(43, (2151310793956562870501699, 2151310798168490640723757))]
def localA0919 : List (ℕ × Pair) := [(96, (2247859673848334470120725, 2247859678287827531333696))]
def localA0937 : List (ℕ × Pair) := [(122, (2296123756843253791338948, 2296123761397948805477129))]
def localA0974 : List (ℕ × Pair) := [(47, (2392672637159990914389340, 2392672641947976720169204))]
def localA0978 : List (ℕ × Pair) := [(21, (2402739737752156557993087, 2402739742564682848538246))]
def localA1059 : List (ℕ × Pair) := [(78, (2618685259800459206238227, 2618685265148963476398933))]
def localA1072 : List (ℕ × Pair) := [(105, (2653712969905397473402485, 2653712975342532638760392))]
def localA1113 : List (ℕ × Pair) := [(81, (2761923944233877911301212, 2761923949947728769724112))]
def localA1142 : List (ℕ × Pair) := [(89, (2838980763624756678524217, 2838980769538294646272797))]
def localA1161 : List (ℕ × Pair) := [(81, (2889191981420722366647510, 2889191987465541103978026))]
def localA1279 : List (ℕ × Pair) := [(128, (3203032806829737077676944, 3203032813715287682814504))]

structure PrefixChecks (canonicalA : ℕ → Array Pair) : Prop where
  c0470 : (localA0470).all (prefixReadCheck (canonicalA 470))=true
  c0502 : (localA0502).all (prefixReadCheck (canonicalA 502))=true
  c0509 : (localA0509).all (prefixReadCheck (canonicalA 509))=true
  c0512 : (localA0512).all (prefixReadCheck (canonicalA 512))=true
  c0520 : (localA0520).all (prefixReadCheck (canonicalA 520))=true
  c0546 : (localA0546).all (prefixReadCheck (canonicalA 546))=true
  c0552 : (localA0552).all (prefixReadCheck (canonicalA 552))=true
  c0558 : (localA0558).all (prefixReadCheck (canonicalA 558))=true
  c0564 : (localA0564).all (prefixReadCheck (canonicalA 564))=true
  c0571 : (localA0571).all (prefixReadCheck (canonicalA 571))=true
  c0600 : (localA0600).all (prefixReadCheck (canonicalA 600))=true
  c0613 : (localA0613).all (prefixReadCheck (canonicalA 613))=true
  c0883 : (localA0883).all (prefixReadCheck (canonicalA 883))=true
  c0919 : (localA0919).all (prefixReadCheck (canonicalA 919))=true
  c0937 : (localA0937).all (prefixReadCheck (canonicalA 937))=true
  c0974 : (localA0974).all (prefixReadCheck (canonicalA 974))=true
  c0978 : (localA0978).all (prefixReadCheck (canonicalA 978))=true
  c1059 : (localA1059).all (prefixReadCheck (canonicalA 1059))=true
  c1072 : (localA1072).all (prefixReadCheck (canonicalA 1072))=true
  c1113 : (localA1113).all (prefixReadCheck (canonicalA 1113))=true
  c1142 : (localA1142).all (prefixReadCheck (canonicalA 1142))=true
  c1161 : (localA1161).all (prefixReadCheck (canonicalA 1161))=true
  c1279 : (localA1279).all (prefixReadCheck (canonicalA 1279))=true

def keysT0470 : List (ℕ × HistoricNode) := tableKeys 470 localT0470
theorem boundT0470 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0470, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 470 (by decide) (canonicalT 470) rfl localT0470 checks.c0470

def keysT0502 : List (ℕ × HistoricNode) := tableKeys 502 localT0502
theorem boundT0502 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0502, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 502 (by decide) (canonicalT 502) rfl localT0502 checks.c0502

def keysT0509 : List (ℕ × HistoricNode) := tableKeys 509 localT0509
theorem boundT0509 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0509, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 509 (by decide) (canonicalT 509) rfl localT0509 checks.c0509

def keysT0512 : List (ℕ × HistoricNode) := tableKeys 512 localT0512
theorem boundT0512 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0512, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 512 (by decide) (canonicalT 512) rfl localT0512 checks.c0512

def keysT0520 : List (ℕ × HistoricNode) := tableKeys 520 localT0520
theorem boundT0520 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0520, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 520 (by decide) (canonicalT 520) rfl localT0520 checks.c0520

def keysT0546 : List (ℕ × HistoricNode) := tableKeys 546 localT0546
theorem boundT0546 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0546, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 546 (by decide) (canonicalT 546) rfl localT0546 checks.c0546

def keysT0552 : List (ℕ × HistoricNode) := tableKeys 552 localT0552
theorem boundT0552 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0552, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 552 (by decide) (canonicalT 552) rfl localT0552 checks.c0552

def keysT0558 : List (ℕ × HistoricNode) := tableKeys 558 localT0558
theorem boundT0558 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0558, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 558 (by decide) (canonicalT 558) rfl localT0558 checks.c0558

def keysT0564 : List (ℕ × HistoricNode) := tableKeys 564 localT0564
theorem boundT0564 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0564, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 564 (by decide) (canonicalT 564) rfl localT0564 checks.c0564

def keysT0571 : List (ℕ × HistoricNode) := tableKeys 571 localT0571
theorem boundT0571 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0571, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 571 (by decide) (canonicalT 571) rfl localT0571 checks.c0571

def keysT0600 : List (ℕ × HistoricNode) := tableKeys 600 localT0600
theorem boundT0600 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0600, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 600 (by decide) (canonicalT 600) rfl localT0600 checks.c0600

def keysT0613 : List (ℕ × HistoricNode) := tableKeys 613 localT0613
theorem boundT0613 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0613, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 613 (by decide) (canonicalT 613) rfl localT0613 checks.c0613

def keysT0883 : List (ℕ × HistoricNode) := tableKeys 883 localT0883
theorem boundT0883 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0883, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 883 (by decide) (canonicalT 883) rfl localT0883 checks.c0883

def keysT0919 : List (ℕ × HistoricNode) := tableKeys 919 localT0919
theorem boundT0919 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0919, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 919 (by decide) (canonicalT 919) rfl localT0919 checks.c0919

def keysT0937 : List (ℕ × HistoricNode) := tableKeys 937 localT0937
theorem boundT0937 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0937, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 937 (by decide) (canonicalT 937) rfl localT0937 checks.c0937

def keysT0974 : List (ℕ × HistoricNode) := tableKeys 974 localT0974
theorem boundT0974 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0974, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 974 (by decide) (canonicalT 974) rfl localT0974 checks.c0974

def keysT0978 : List (ℕ × HistoricNode) := tableKeys 978 localT0978
theorem boundT0978 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT0978, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 978 (by decide) (canonicalT 978) rfl localT0978 checks.c0978

def keysT1059 : List (ℕ × HistoricNode) := tableKeys 1059 localT1059
theorem boundT1059 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT1059, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1059 (by decide) (canonicalT 1059) rfl localT1059 checks.c1059

def keysT1072 : List (ℕ × HistoricNode) := tableKeys 1072 localT1072
theorem boundT1072 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT1072, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1072 (by decide) (canonicalT 1072) rfl localT1072 checks.c1072

def keysT1113 : List (ℕ × HistoricNode) := tableKeys 1113 localT1113
theorem boundT1113 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT1113, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1113 (by decide) (canonicalT 1113) rfl localT1113 checks.c1113

def keysT1142 : List (ℕ × HistoricNode) := tableKeys 1142 localT1142
theorem boundT1142 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT1142, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1142 (by decide) (canonicalT 1142) rfl localT1142 checks.c1142

def keysT1161 : List (ℕ × HistoricNode) := tableKeys 1161 localT1161
theorem boundT1161 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT1161, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1161 (by decide) (canonicalT 1161) rfl localT1161 checks.c1161

def keysT1279 : List (ℕ × HistoricNode) := tableKeys 1279 localT1279
theorem boundT1279 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysT1279, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1279 (by decide) (canonicalT 1279) rfl localT1279 checks.c1279

def keysTjoin01 : List (ℕ × HistoricNode) := keysT0470 ++ keysT0502
theorem boundTjoin01 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin01, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0470 keysT0502 (boundT0470 canonicalT checks) (boundT0502 canonicalT checks)

def keysTjoin02 : List (ℕ × HistoricNode) := keysT0512 ++ keysT0520
theorem boundTjoin02 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin02, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0512 keysT0520 (boundT0512 canonicalT checks) (boundT0520 canonicalT checks)

def keysTjoin03 : List (ℕ × HistoricNode) := keysT0509 ++ keysTjoin02
theorem boundTjoin03 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin03, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0509 keysTjoin02 (boundT0509 canonicalT checks) (boundTjoin02 canonicalT checks)

def keysTjoin04 : List (ℕ × HistoricNode) := keysTjoin01 ++ keysTjoin03
theorem boundTjoin04 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin04, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin01 keysTjoin03 (boundTjoin01 canonicalT checks) (boundTjoin03 canonicalT checks)

def keysTjoin05 : List (ℕ × HistoricNode) := keysT0552 ++ keysT0558
theorem boundTjoin05 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin05, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0552 keysT0558 (boundT0552 canonicalT checks) (boundT0558 canonicalT checks)

def keysTjoin06 : List (ℕ × HistoricNode) := keysT0546 ++ keysTjoin05
theorem boundTjoin06 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin06, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0546 keysTjoin05 (boundT0546 canonicalT checks) (boundTjoin05 canonicalT checks)

def keysTjoin07 : List (ℕ × HistoricNode) := keysT0571 ++ keysT0600
theorem boundTjoin07 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin07, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0571 keysT0600 (boundT0571 canonicalT checks) (boundT0600 canonicalT checks)

def keysTjoin08 : List (ℕ × HistoricNode) := keysT0564 ++ keysTjoin07
theorem boundTjoin08 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin08, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0564 keysTjoin07 (boundT0564 canonicalT checks) (boundTjoin07 canonicalT checks)

def keysTjoin09 : List (ℕ × HistoricNode) := keysTjoin06 ++ keysTjoin08
theorem boundTjoin09 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin09, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin06 keysTjoin08 (boundTjoin06 canonicalT checks) (boundTjoin08 canonicalT checks)

def keysTjoin10 : List (ℕ × HistoricNode) := keysTjoin04 ++ keysTjoin09
theorem boundTjoin10 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin10, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin04 keysTjoin09 (boundTjoin04 canonicalT checks) (boundTjoin09 canonicalT checks)

def keysTjoin11 : List (ℕ × HistoricNode) := keysT0883 ++ keysT0919
theorem boundTjoin11 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin11, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0883 keysT0919 (boundT0883 canonicalT checks) (boundT0919 canonicalT checks)

def keysTjoin12 : List (ℕ × HistoricNode) := keysT0613 ++ keysTjoin11
theorem boundTjoin12 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin12, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0613 keysTjoin11 (boundT0613 canonicalT checks) (boundTjoin11 canonicalT checks)

def keysTjoin13 : List (ℕ × HistoricNode) := keysT0974 ++ keysT0978
theorem boundTjoin13 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin13, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0974 keysT0978 (boundT0974 canonicalT checks) (boundT0978 canonicalT checks)

def keysTjoin14 : List (ℕ × HistoricNode) := keysT0937 ++ keysTjoin13
theorem boundTjoin14 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin14, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0937 keysTjoin13 (boundT0937 canonicalT checks) (boundTjoin13 canonicalT checks)

def keysTjoin15 : List (ℕ × HistoricNode) := keysTjoin12 ++ keysTjoin14
theorem boundTjoin15 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin15, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin12 keysTjoin14 (boundTjoin12 canonicalT checks) (boundTjoin14 canonicalT checks)

def keysTjoin16 : List (ℕ × HistoricNode) := keysT1072 ++ keysT1113
theorem boundTjoin16 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin16, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1072 keysT1113 (boundT1072 canonicalT checks) (boundT1113 canonicalT checks)

def keysTjoin17 : List (ℕ × HistoricNode) := keysT1059 ++ keysTjoin16
theorem boundTjoin17 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin17, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1059 keysTjoin16 (boundT1059 canonicalT checks) (boundTjoin16 canonicalT checks)

def keysTjoin18 : List (ℕ × HistoricNode) := keysT1161 ++ keysT1279
theorem boundTjoin18 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin18, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1161 keysT1279 (boundT1161 canonicalT checks) (boundT1279 canonicalT checks)

def keysTjoin19 : List (ℕ × HistoricNode) := keysT1142 ++ keysTjoin18
theorem boundTjoin19 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin19, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1142 keysTjoin18 (boundT1142 canonicalT checks) (boundTjoin18 canonicalT checks)

def keysTjoin20 : List (ℕ × HistoricNode) := keysTjoin17 ++ keysTjoin19
theorem boundTjoin20 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin20, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin17 keysTjoin19 (boundTjoin17 canonicalT checks) (boundTjoin19 canonicalT checks)

def keysTjoin21 : List (ℕ × HistoricNode) := keysTjoin15 ++ keysTjoin20
theorem boundTjoin21 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin21, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin15 keysTjoin20 (boundTjoin15 canonicalT checks) (boundTjoin20 canonicalT checks)

def keysTjoin22 : List (ℕ × HistoricNode) := keysTjoin10 ++ keysTjoin21
theorem boundTjoin22 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ keysTjoin22, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin10 keysTjoin21 (boundTjoin10 canonicalT checks) (boundTjoin21 canonicalT checks)

theorem TCatalogIdentity : keysTjoin22 = F031V31DFS260.tableValues := by rfl
theorem TBound (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) : ∀ e ∈ F031V31DFS260.tableValues, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e := by
  rw [← TCatalogIdentity]
  exact (boundTjoin22 canonicalT checks)

def keysA0470 : List (ℕ × Pair) := prefixKeys 470 localA0470
theorem boundA0470 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0470, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 470 (by decide) (canonicalA 470) rfl localA0470 checks.c0470

def keysA0502 : List (ℕ × Pair) := prefixKeys 502 localA0502
theorem boundA0502 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0502, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 502 (by decide) (canonicalA 502) rfl localA0502 checks.c0502

def keysA0509 : List (ℕ × Pair) := prefixKeys 509 localA0509
theorem boundA0509 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0509, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 509 (by decide) (canonicalA 509) rfl localA0509 checks.c0509

def keysA0512 : List (ℕ × Pair) := prefixKeys 512 localA0512
theorem boundA0512 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0512, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 512 (by decide) (canonicalA 512) rfl localA0512 checks.c0512

def keysA0520 : List (ℕ × Pair) := prefixKeys 520 localA0520
theorem boundA0520 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0520, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 520 (by decide) (canonicalA 520) rfl localA0520 checks.c0520

def keysA0546 : List (ℕ × Pair) := prefixKeys 546 localA0546
theorem boundA0546 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0546, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 546 (by decide) (canonicalA 546) rfl localA0546 checks.c0546

def keysA0552 : List (ℕ × Pair) := prefixKeys 552 localA0552
theorem boundA0552 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0552, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 552 (by decide) (canonicalA 552) rfl localA0552 checks.c0552

def keysA0558 : List (ℕ × Pair) := prefixKeys 558 localA0558
theorem boundA0558 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0558, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 558 (by decide) (canonicalA 558) rfl localA0558 checks.c0558

def keysA0564 : List (ℕ × Pair) := prefixKeys 564 localA0564
theorem boundA0564 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0564, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 564 (by decide) (canonicalA 564) rfl localA0564 checks.c0564

def keysA0571 : List (ℕ × Pair) := prefixKeys 571 localA0571
theorem boundA0571 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0571, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 571 (by decide) (canonicalA 571) rfl localA0571 checks.c0571

def keysA0600 : List (ℕ × Pair) := prefixKeys 600 localA0600
theorem boundA0600 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0600, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 600 (by decide) (canonicalA 600) rfl localA0600 checks.c0600

def keysA0613 : List (ℕ × Pair) := prefixKeys 613 localA0613
theorem boundA0613 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0613, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 613 (by decide) (canonicalA 613) rfl localA0613 checks.c0613

def keysA0883 : List (ℕ × Pair) := prefixKeys 883 localA0883
theorem boundA0883 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0883, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 883 (by decide) (canonicalA 883) rfl localA0883 checks.c0883

def keysA0919 : List (ℕ × Pair) := prefixKeys 919 localA0919
theorem boundA0919 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0919, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 919 (by decide) (canonicalA 919) rfl localA0919 checks.c0919

def keysA0937 : List (ℕ × Pair) := prefixKeys 937 localA0937
theorem boundA0937 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0937, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 937 (by decide) (canonicalA 937) rfl localA0937 checks.c0937

def keysA0974 : List (ℕ × Pair) := prefixKeys 974 localA0974
theorem boundA0974 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0974, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 974 (by decide) (canonicalA 974) rfl localA0974 checks.c0974

def keysA0978 : List (ℕ × Pair) := prefixKeys 978 localA0978
theorem boundA0978 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA0978, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 978 (by decide) (canonicalA 978) rfl localA0978 checks.c0978

def keysA1059 : List (ℕ × Pair) := prefixKeys 1059 localA1059
theorem boundA1059 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA1059, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 1059 (by decide) (canonicalA 1059) rfl localA1059 checks.c1059

def keysA1072 : List (ℕ × Pair) := prefixKeys 1072 localA1072
theorem boundA1072 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA1072, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 1072 (by decide) (canonicalA 1072) rfl localA1072 checks.c1072

def keysA1113 : List (ℕ × Pair) := prefixKeys 1113 localA1113
theorem boundA1113 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA1113, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 1113 (by decide) (canonicalA 1113) rfl localA1113 checks.c1113

def keysA1142 : List (ℕ × Pair) := prefixKeys 1142 localA1142
theorem boundA1142 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA1142, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 1142 (by decide) (canonicalA 1142) rfl localA1142 checks.c1142

def keysA1161 : List (ℕ × Pair) := prefixKeys 1161 localA1161
theorem boundA1161 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA1161, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 1161 (by decide) (canonicalA 1161) rfl localA1161 checks.c1161

def keysA1279 : List (ℕ × Pair) := prefixKeys 1279 localA1279
theorem boundA1279 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysA1279, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA hJoin 1279 (by decide) (canonicalA 1279) rfl localA1279 checks.c1279

def keysAjoin01 : List (ℕ × Pair) := keysA0470 ++ keysA0502
theorem boundAjoin01 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin01, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0470 keysA0502 (boundA0470 canonicalA hJoin checks) (boundA0502 canonicalA hJoin checks)

def keysAjoin02 : List (ℕ × Pair) := keysA0512 ++ keysA0520
theorem boundAjoin02 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin02, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0512 keysA0520 (boundA0512 canonicalA hJoin checks) (boundA0520 canonicalA hJoin checks)

def keysAjoin03 : List (ℕ × Pair) := keysA0509 ++ keysAjoin02
theorem boundAjoin03 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin03, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0509 keysAjoin02 (boundA0509 canonicalA hJoin checks) (boundAjoin02 canonicalA hJoin checks)

def keysAjoin04 : List (ℕ × Pair) := keysAjoin01 ++ keysAjoin03
theorem boundAjoin04 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin04, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin01 keysAjoin03 (boundAjoin01 canonicalA hJoin checks) (boundAjoin03 canonicalA hJoin checks)

def keysAjoin05 : List (ℕ × Pair) := keysA0552 ++ keysA0558
theorem boundAjoin05 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin05, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0552 keysA0558 (boundA0552 canonicalA hJoin checks) (boundA0558 canonicalA hJoin checks)

def keysAjoin06 : List (ℕ × Pair) := keysA0546 ++ keysAjoin05
theorem boundAjoin06 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin06, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0546 keysAjoin05 (boundA0546 canonicalA hJoin checks) (boundAjoin05 canonicalA hJoin checks)

def keysAjoin07 : List (ℕ × Pair) := keysA0571 ++ keysA0600
theorem boundAjoin07 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin07, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0571 keysA0600 (boundA0571 canonicalA hJoin checks) (boundA0600 canonicalA hJoin checks)

def keysAjoin08 : List (ℕ × Pair) := keysA0564 ++ keysAjoin07
theorem boundAjoin08 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin08, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0564 keysAjoin07 (boundA0564 canonicalA hJoin checks) (boundAjoin07 canonicalA hJoin checks)

def keysAjoin09 : List (ℕ × Pair) := keysAjoin06 ++ keysAjoin08
theorem boundAjoin09 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin09, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin06 keysAjoin08 (boundAjoin06 canonicalA hJoin checks) (boundAjoin08 canonicalA hJoin checks)

def keysAjoin10 : List (ℕ × Pair) := keysAjoin04 ++ keysAjoin09
theorem boundAjoin10 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin10, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin04 keysAjoin09 (boundAjoin04 canonicalA hJoin checks) (boundAjoin09 canonicalA hJoin checks)

def keysAjoin11 : List (ℕ × Pair) := keysA0883 ++ keysA0919
theorem boundAjoin11 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin11, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0883 keysA0919 (boundA0883 canonicalA hJoin checks) (boundA0919 canonicalA hJoin checks)

def keysAjoin12 : List (ℕ × Pair) := keysA0613 ++ keysAjoin11
theorem boundAjoin12 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin12, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0613 keysAjoin11 (boundA0613 canonicalA hJoin checks) (boundAjoin11 canonicalA hJoin checks)

def keysAjoin13 : List (ℕ × Pair) := keysA0974 ++ keysA0978
theorem boundAjoin13 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin13, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0974 keysA0978 (boundA0974 canonicalA hJoin checks) (boundA0978 canonicalA hJoin checks)

def keysAjoin14 : List (ℕ × Pair) := keysA0937 ++ keysAjoin13
theorem boundAjoin14 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin14, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0937 keysAjoin13 (boundA0937 canonicalA hJoin checks) (boundAjoin13 canonicalA hJoin checks)

def keysAjoin15 : List (ℕ × Pair) := keysAjoin12 ++ keysAjoin14
theorem boundAjoin15 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin15, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin12 keysAjoin14 (boundAjoin12 canonicalA hJoin checks) (boundAjoin14 canonicalA hJoin checks)

def keysAjoin16 : List (ℕ × Pair) := keysA1072 ++ keysA1113
theorem boundAjoin16 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin16, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1072 keysA1113 (boundA1072 canonicalA hJoin checks) (boundA1113 canonicalA hJoin checks)

def keysAjoin17 : List (ℕ × Pair) := keysA1059 ++ keysAjoin16
theorem boundAjoin17 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin17, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1059 keysAjoin16 (boundA1059 canonicalA hJoin checks) (boundAjoin16 canonicalA hJoin checks)

def keysAjoin18 : List (ℕ × Pair) := keysA1161 ++ keysA1279
theorem boundAjoin18 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin18, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1161 keysA1279 (boundA1161 canonicalA hJoin checks) (boundA1279 canonicalA hJoin checks)

def keysAjoin19 : List (ℕ × Pair) := keysA1142 ++ keysAjoin18
theorem boundAjoin19 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin19, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1142 keysAjoin18 (boundA1142 canonicalA hJoin checks) (boundAjoin18 canonicalA hJoin checks)

def keysAjoin20 : List (ℕ × Pair) := keysAjoin17 ++ keysAjoin19
theorem boundAjoin20 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin20, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin17 keysAjoin19 (boundAjoin17 canonicalA hJoin checks) (boundAjoin19 canonicalA hJoin checks)

def keysAjoin21 : List (ℕ × Pair) := keysAjoin15 ++ keysAjoin20
theorem boundAjoin21 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin21, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin15 keysAjoin20 (boundAjoin15 canonicalA hJoin checks) (boundAjoin20 canonicalA hJoin checks)

def keysAjoin22 : List (ℕ × Pair) := keysAjoin10 ++ keysAjoin21
theorem boundAjoin22 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ keysAjoin22, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin10 keysAjoin21 (boundAjoin10 canonicalA hJoin checks) (boundAjoin21 canonicalA hJoin checks)

theorem ACatalogIdentity : keysAjoin22 = F031V31DFS260.prefixValues := by rfl
theorem ABound (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) : ∀ e ∈ F031V31DFS260.prefixValues, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e := by
  rw [← ACatalogIdentity]
  exact (boundAjoin22 canonicalA hJoin checks)

theorem groupFromBoundReaders
    (canonicalT : ℕ → Array HistoricNode)
    (canonicalA : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b)
    (tChecks : TableChecks canonicalT) (aChecks : PrefixChecks canonicalA)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=tileReader canonicalT i)
    (hA : ∀ n, n ≤ 163840 → fastPrimitive n=prefixReader canonicalA n) :
    GroupFacts F031V31DFS260.rows ((rows_443.take 1).map toRect)
      (919131887298703802 : ℤ) :=
  F031V31DFS260.group_of_actual_readers (tileReader canonicalT)
    (prefixReader canonicalA) hT hA
    (TBound canonicalT tChecks) (ABound canonicalA hJoin aChecks)

end F031V31DFS260Batched
#print axioms F031V31DFS260Batched.TBound
#print axioms F031V31DFS260Batched.ABound
#print axioms F031V31DFS260Batched.groupFromBoundReaders
