import V31CanonicalRoot
import RowBatchBinding
import DFS260ConcreteProviderPilot

/-! Design-only alternative to 71 per-read statements. No compilation or acceptance.
Exact candidate inputs from DFS260_EXACT_CANDIDATE_INPUTS_20261211.json.
All closed checks use local arrays; canonical equality is separate. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DCap
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31DFS260Batched
open F031V31

theorem joinBound : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b := by
  intro b hb
  exact joinB0000_1279 b (Nat.zero_le b) (by omega)

def localT0470 : List (ℕ × HistoricNode) := [(69, ⟨1925861479652951928436211, 1925861482591861585233199, 1926898511518312868809032, 1926898513257854555112750⟩), (70, ⟨1925882279078564002066850, 1925882282017532176865983, 1926919141095621189896666, 1926919142835212388712449⟩)]
def keysT0470 : List (ℕ × HistoricNode) := tableKeys 470 localT0470
theorem boundT0470 : ∀ e ∈ keysT0470, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 470 (by decide) T0470 rfl localT0470 (by decide +kernel)

def localT0502 : List (ℕ × HistoricNode) := [(90, ⟨2011398401607538639646931, 2011398404790745165241603, 2011922317429440977958920, 2011922319375521185543274⟩), (91, ⟨2011419159601328718808529, 2011419162784595389445239, 2011942987493043048889826, 2011942989439174073094272⟩)]
def keysT0502 : List (ℕ × HistoricNode) := tableKeys 502 localT0502
theorem boundT0502 : ∀ e ∈ keysT0502, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 502 (by decide) T0502 rfl localT0502 (by decide +kernel)

def localT0509 : List (ℕ × HistoricNode) := [(24, ⟨2028625179988358573408241, 2028625183221617357573004, 2029080812262576556150296, 2029080814250941942955241⟩), (25, ⟨2028645932420574185457378, 2028645935653893432238389, 2029101487859343483734902, 2029101489847759946006053⟩)]
def keysT0509 : List (ℕ × HistoricNode) := tableKeys 509 localT0509
theorem boundT0509 : ∀ e ∈ keysT0509, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 509 (by decide) T0509 rfl localT0509 (by decide +kernel)

def localT0512 : List (ℕ × HistoricNode) := [(40, ⟨2036925663515702836170110, 2036925666773176980807805, 2037351539829368142674881, 2037351541838188517554776⟩), (41, ⟨2036946413521065674350047, 2036946416778600433420378, 2037372217851646315895127, 2037372219860517890508168⟩)]
def keysT0512 : List (ℕ × HistoricNode) := tableKeys 512 localT0512
theorem boundT0512 : ∀ e ∈ keysT0512, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 512 (by decide) T0512 rfl localT0512 (by decide +kernel)

def localT0520 : List (ℕ × HistoricNode) := [(77, ⟨2058938296051562247335993, 2058938299373560190130556, 2059294054257134372323142, 2059294056320451759738232⟩), (78, ⟨2058959040327223404662276, 2058959043649282360752294, 2059314738032837119308378, 2059314740096206034576878⟩)]
def keysT0520 : List (ℕ × HistoricNode) := tableKeys 520 localT0520
theorem boundT0520 : ∀ e ∈ keysT0520, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 520 (by decide) T0520 rfl localT0520 (by decide +kernel)

def localT0546 : List (ℕ × HistoricNode) := [(7, ⟨2126500921373002373891564, 2126500924895735270090972, 2126704282371648343248403, 2126704284604467837116833⟩), (8, ⟨2126521653096319447027707, 2126521656619114548011271, 2126724978869036312678589, 2126724981101908328485891⟩)]
def keysT0546 : List (ℕ × HistoricNode) := tableKeys 546 localT0546
theorem boundT0546 : ∀ e ∈ keysT0546, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 546 (by decide) T0546 rfl localT0546 (by decide +kernel)

def localT0552 : List (ℕ × HistoricNode) := [(40, ⟨2143106133124174576479623, 2143106136696847932071734, 2143283092192613087761927, 2143283094467599261535882⟩), (41, ⟨2143126862648603400513162, 2143126866221339246490947, 2143303790930233254943393, 2143303793205272191970991⟩)]
def keysT0552 : List (ℕ × HistoricNode) := tableKeys 552 localT0552
theorem boundT0552 : ∀ e ∈ keysT0552, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 552 (by decide) T0552 rfl localT0552 (by decide +kernel)

def localT0558 : List (ℕ × HistoricNode) := [(50, ⟨2159232957898412895318825, 2159232961519810679598938, 2159387469588754668948578, 2159387471904881336327710⟩), (51, ⟨2159253685544290063608065, 2159253689165750613026201, 2159408170240974934872586, 2159408172557154598731277⟩)]
def keysT0558 : List (ℕ × HistoricNode) := tableKeys 558 localT0558
theorem boundT0558 : ∀ e ∈ keysT0558, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 558 (by decide) T0558 rfl localT0558 (by decide +kernel)

def localT0564 : List (ℕ × HistoricNode) := [(107, ⟨2176332529285191793060598, 2176332532958489898921326, 2176466258122095047922388, 2176466260482045279772690⟩), (108, ⟨2176353255182817022970171, 2176353258856178182530895, 2176486960555591255049214, 2176486962915594729448961⟩)]
def keysT0564 : List (ℕ × HistoricNode) := tableKeys 564 localT0564
theorem boundT0564 : ∀ e ∈ keysT0564, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 564 (by decide) T0564 rfl localT0564 (by decide +kernel)

def localT0571 : List (ℕ × HistoricNode) := [(70, ⟨2194135378874537060060369, 2194135382602126125053833, 2194250357578518204692863, 2194250359984313217014877⟩), (71, ⟨2194156103185929490517277, 2194156106913581906682871, 2194271061626619580776563, 2194271064032468090499614⟩)]
def keysT0571 : List (ℕ × HistoricNode) := tableKeys 571 localT0571
theorem boundT0571 : ∀ e ∈ keysT0571, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 571 (by decide) T0571 rfl localT0571 (by decide +kernel)

def localT0600 : List (ℕ × HistoricNode) := [(57, ⟨2270784912637579410203189, 2270784916601827903967442, 2270844463634619915412120, 2270844466240309677515991⟩), (58, ⟨2270805632189564660018461, 2270805636153877752804087, 2270865172501709739914139, 2270865175107454081077762⟩), (79, ⟨2271240742566422136594851, 2271240746532091885139216, 2271300058926616349443963, 2271300061533506917611390⟩), (80, ⟨2271261462097960264359870, 2271261466063694619192910, 2271320767814266020483620, 2271320770421211174067691⟩)]
def keysT0600 : List (ℕ × HistoricNode) := tableKeys 600 localT0600
theorem boundT0600 : ∀ e ∈ keysT0600, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 600 (by decide) T0600 rfl localT0600 (by decide +kernel)

def localT0613 : List (ℕ × HistoricNode) := [(78, ⟨2305696153012730172858605, 2305696157086293863635524, 2305740113612930875050987, 2305740116310994854854516⟩), (79, ⟨2305716871198550609202039, 2305716875272179450570769, 2305760823849567594825607, 2305760826547686637966832⟩)]
def keysT0613 : List (ℕ × HistoricNode) := tableKeys 613 localT0613
theorem boundT0613 : ∀ e ∈ keysT0613, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 613 (by decide) T0613 rfl localT0613 (by decide +kernel)

def localT0883 : List (ℕ × HistoricNode) := [(42, ⟨3020855149691486361403685, 3020855156187787258578047, 3020855207398935922970702, 3020855212156147623638700⟩), (43, ⟨3020875863895835082564082, 3020875870392210700505383, 3020875921592100477618817, 3020875926349376070553474⟩)]
def keysT0883 : List (ℕ × HistoricNode) := tableKeys 883 localT0883
theorem boundT0883 : ∀ e ∈ keysT0883, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 883 (by decide) T0883 rfl localT0883 (by decide +kernel)

def localT0919 : List (ℕ × HistoricNode) := [(95, ⟨3117404046905415705264983, 3117404053752565464989653, 3117404070970964333044411, 3117404076028433190765381⟩), (96, ⟨3117424761106322429020853, 3117424767953548008721167, 3117424785167563879497687, 3117424790225097678246722⟩)]
def keysT0919 : List (ℕ × HistoricNode) := tableKeys 919 localT0919
theorem boundT0919 : ∀ e ∈ keysT0919, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 919 (by decide) T0919 rfl localT0919 (by decide +kernel)

def localT0937 : List (ℕ × HistoricNode) := [(121, ⟨3165668133980691362482893, 3165668141005127624411849, 3165668150085721919515142, 3165668155295102366719459⟩), (122, ⟨3165688848180772263687843, 3165688855205284881681188, 3165688864283147771130581, 3165688869492593672533613⟩)]
def keysT0937 : List (ℕ × HistoricNode) := tableKeys 937 localT0937
theorem boundT0937 : ∀ e ∈ keysT0937, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 937 (by decide) T0937 rfl localT0937 (by decide +kernel)

def localT0974 : List (ℕ × HistoricNode) := [(46, ⟨3262217018315558311530561, 3262217025698342765390951, 3262217026532478429233136, 3262217032049294001570095⟩), (47, ⟨3262237732514807525072705, 3262237739897669382107979, 3262237740730736833890399, 3262237746247618865684874⟩)]
def keysT0974 : List (ℕ × HistoricNode) := tableKeys 974 localT0974
theorem boundT0974 : ∀ e ∈ keysT0974, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 974 (by decide) T0974 rfl localT0974 (by decide +kernel)

def localT0978 : List (ℕ × HistoricNode) := [(20, ⟨3272284119138546923912067, 3272284126558975357063584, 3272284126898189557472381, 3272284132447329470261852⟩), (21, ⟨3272304833337746944847082, 3272304840758252888481941, 3272304841096497140266641, 3272304846645703615738907⟩)]
def keysT0978 : List (ℕ × HistoricNode) := tableKeys 978 localT0978
theorem boundT0978 : ∀ e ∈ keysT0978, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 978 (by decide) T0978 rfl localT0978 (by decide +kernel)

def localT1059 : List (ℕ × HistoricNode) := [(77, ⟨3488229642943627398410111, 3488229651183814755537973, 3488229647098238585346716, 3488229653352589321849473⟩), (78, ⟨3488250357142417691901402, 3488250365382684782044943, 3488250361296953303186939, 3488250367551372748054116⟩)]
def keysT1059 : List (ℕ × HistoricNode) := tableKeys 1059 localT1059
theorem boundT1059 : ∀ e ∈ keysT1059, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1059 (by decide) T1059 rfl localT1059 (by decide +kernel)

def localT1072 : List (ℕ × HistoricNode) := [(104, ⟨3523257353084150911442717, 3523257361459460521823366, 3523257357138277325444669, 3523257363509098463733548⟩), (105, ⟨3523278067282925718089841, 3523278075658315408490014, 3523278071337007045404915, 3523278077707897228283986⟩)]
def keysT1072 : List (ℕ × HistoricNode) := tableKeys 1072 localT1072
theorem boundT1072 : ∀ e ∈ keysT1072, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1072 (by decide) T1072 rfl localT1072 (by decide +kernel)

def localT1113 : List (ℕ × HistoricNode) := [(80, ⟨3631468327409319395715561, 3631468336205723129916308, 3631468331373027247279310, 3631468338107211380833460⟩), (81, ⟨3631489041608070033794629, 3631489050404554897921391, 3631489045571779726560274, 3631489052306033923791050⟩)]
def keysT1113 : List (ℕ × HistoricNode) := tableKeys 1113 localT1113
theorem boundT1113 : ∀ e ∈ keysT1113, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1113 (by decide) T1113 rfl localT1113 (by decide +kernel)

def localT1142 : List (ℕ × HistoricNode) := [(88, ⟨3708525146747796174583657, 3708525155847362128666336, 3708525150744363038048759, 3708525157740505456821869⟩), (89, ⟨3708545860946540169023693, 3708545870046187981194025, 3708545864943121205789636, 3708545871939334396506545⟩)]
def keysT1142 : List (ℕ × HistoricNode) := tableKeys 1142 localT1142
theorem boundT1142 : ∀ e ∈ keysT1142, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1142 (by decide) T1142 rfl localT1142 (by decide +kernel)

def localT1161 : List (ℕ × HistoricNode) := [(80, ⟨3758736364500212442475845, 3758736373798768447751392, 3758736368536446128907869, 3758736375704690951735323⟩), (81, ⟨3758757078698954118719228, 3758757087997592448236359, 3758757082735206003825736, 3758757089903522052609349⟩)]
def keysT1161 : List (ℕ × HistoricNode) := tableKeys 1161 localT1161
theorem boundT1161 : ∀ e ∈ keysT1161, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1161 (by decide) T1161 rfl localT1161 (by decide +kernel)

def localT1279 : List (ℕ × HistoricNode) := [(127, ⟨4072577189591136134353447, 4072577200158305708266192, 4072577193963467001384096, 4072577202231668165706581⟩)]
def keysT1279 : List (ℕ × HistoricNode) := tableKeys 1279 localT1279
theorem boundT1279 : ∀ e ∈ keysT1279, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_bound canonicalT 1279 (by decide) T1279 rfl localT1279 (by decide +kernel)

def keysTjoin01 : List (ℕ × HistoricNode) := keysT0470 ++ keysT0502
theorem boundTjoin01 : ∀ e ∈ keysTjoin01, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0470 keysT0502 boundT0470 boundT0502

def keysTjoin02 : List (ℕ × HistoricNode) := keysT0512 ++ keysT0520
theorem boundTjoin02 : ∀ e ∈ keysTjoin02, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0512 keysT0520 boundT0512 boundT0520

def keysTjoin03 : List (ℕ × HistoricNode) := keysT0509 ++ keysTjoin02
theorem boundTjoin03 : ∀ e ∈ keysTjoin03, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0509 keysTjoin02 boundT0509 boundTjoin02

def keysTjoin04 : List (ℕ × HistoricNode) := keysTjoin01 ++ keysTjoin03
theorem boundTjoin04 : ∀ e ∈ keysTjoin04, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin01 keysTjoin03 boundTjoin01 boundTjoin03

def keysTjoin05 : List (ℕ × HistoricNode) := keysT0552 ++ keysT0558
theorem boundTjoin05 : ∀ e ∈ keysTjoin05, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0552 keysT0558 boundT0552 boundT0558

def keysTjoin06 : List (ℕ × HistoricNode) := keysT0546 ++ keysTjoin05
theorem boundTjoin06 : ∀ e ∈ keysTjoin06, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0546 keysTjoin05 boundT0546 boundTjoin05

def keysTjoin07 : List (ℕ × HistoricNode) := keysT0571 ++ keysT0600
theorem boundTjoin07 : ∀ e ∈ keysTjoin07, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0571 keysT0600 boundT0571 boundT0600

def keysTjoin08 : List (ℕ × HistoricNode) := keysT0564 ++ keysTjoin07
theorem boundTjoin08 : ∀ e ∈ keysTjoin08, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0564 keysTjoin07 boundT0564 boundTjoin07

def keysTjoin09 : List (ℕ × HistoricNode) := keysTjoin06 ++ keysTjoin08
theorem boundTjoin09 : ∀ e ∈ keysTjoin09, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin06 keysTjoin08 boundTjoin06 boundTjoin08

def keysTjoin10 : List (ℕ × HistoricNode) := keysTjoin04 ++ keysTjoin09
theorem boundTjoin10 : ∀ e ∈ keysTjoin10, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin04 keysTjoin09 boundTjoin04 boundTjoin09

def keysTjoin11 : List (ℕ × HistoricNode) := keysT0883 ++ keysT0919
theorem boundTjoin11 : ∀ e ∈ keysTjoin11, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0883 keysT0919 boundT0883 boundT0919

def keysTjoin12 : List (ℕ × HistoricNode) := keysT0613 ++ keysTjoin11
theorem boundTjoin12 : ∀ e ∈ keysTjoin12, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0613 keysTjoin11 boundT0613 boundTjoin11

def keysTjoin13 : List (ℕ × HistoricNode) := keysT0974 ++ keysT0978
theorem boundTjoin13 : ∀ e ∈ keysTjoin13, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0974 keysT0978 boundT0974 boundT0978

def keysTjoin14 : List (ℕ × HistoricNode) := keysT0937 ++ keysTjoin13
theorem boundTjoin14 : ∀ e ∈ keysTjoin14, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0937 keysTjoin13 boundT0937 boundTjoin13

def keysTjoin15 : List (ℕ × HistoricNode) := keysTjoin12 ++ keysTjoin14
theorem boundTjoin15 : ∀ e ∈ keysTjoin15, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin12 keysTjoin14 boundTjoin12 boundTjoin14

def keysTjoin16 : List (ℕ × HistoricNode) := keysT1072 ++ keysT1113
theorem boundTjoin16 : ∀ e ∈ keysTjoin16, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1072 keysT1113 boundT1072 boundT1113

def keysTjoin17 : List (ℕ × HistoricNode) := keysT1059 ++ keysTjoin16
theorem boundTjoin17 : ∀ e ∈ keysTjoin17, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1059 keysTjoin16 boundT1059 boundTjoin16

def keysTjoin18 : List (ℕ × HistoricNode) := keysT1161 ++ keysT1279
theorem boundTjoin18 : ∀ e ∈ keysTjoin18, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1161 keysT1279 boundT1161 boundT1279

def keysTjoin19 : List (ℕ × HistoricNode) := keysT1142 ++ keysTjoin18
theorem boundTjoin19 : ∀ e ∈ keysTjoin19, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT1142 keysTjoin18 boundT1142 boundTjoin18

def keysTjoin20 : List (ℕ × HistoricNode) := keysTjoin17 ++ keysTjoin19
theorem boundTjoin20 : ∀ e ∈ keysTjoin20, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin17 keysTjoin19 boundTjoin17 boundTjoin19

def keysTjoin21 : List (ℕ × HistoricNode) := keysTjoin15 ++ keysTjoin20
theorem boundTjoin21 : ∀ e ∈ keysTjoin21, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin15 keysTjoin20 boundTjoin15 boundTjoin20

def keysTjoin22 : List (ℕ × HistoricNode) := keysTjoin10 ++ keysTjoin21
theorem boundTjoin22 : ∀ e ∈ keysTjoin22, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin10 keysTjoin21 boundTjoin10 boundTjoin21

theorem TCatalogIdentity : keysTjoin22 = F031V31DFS260.tableValues := by rfl
theorem TBound : ∀ e ∈ F031V31DFS260.tableValues, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e := by
  rw [← TCatalogIdentity]
  exact boundTjoin22

def localA0470 : List (ℕ × Pair) := [(70, (1056865708831210521274557, 1056865710758884860460136))]
def keysA0470 : List (ℕ × Pair) := prefixKeys 470 localA0470
theorem boundA0470 : ∀ e ∈ keysA0470, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 470 (by decide) A0470 rfl localA0470 (by decide +kernel)

def localA0502 : List (ℕ × Pair) := [(91, (1142129773897866657645212, 1142129775982470464869383))]
def keysA0502 : List (ℕ × Pair) := prefixKeys 502 localA0502
theorem boundA0502 : ∀ e ∈ keysA0502, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 502 (by decide) A0502 rfl localA0502 (by decide +kernel)

def localA0509 : List (ℕ × Pair) := [(25, (1159320485313354769009389, 1159320487430052754772663))]
def keysA0509 : List (ℕ × Pair) := prefixKeys 509 localA0509
theorem boundA0509 : ∀ e ∈ keysA0509, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 509 (by decide) A0509 rfl localA0509 (by decide +kernel)

def localA0512 : List (ℕ × Pair) := [(41, (1167605270059662788750173, 1167605272191882332947602))]
def keysA0512 : List (ℕ × Pair) := prefixKeys 512 localA0512
theorem boundA0512 : ∀ e ∈ keysA0512, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 512 (by decide) A0512 rfl localA0512 (by decide +kernel)

def localA0520 : List (ℕ × Pair) := [(78, (1189580949907468958584845, 1189580952081030735136376))]
def keysA0520 : List (ℕ × Pair) := prefixKeys 520 localA0520
theorem boundA0520 : ∀ e ∈ keysA0520, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 520 (by decide) A0520 rfl localA0520 (by decide +kernel)

def localA0546 : List (ℕ × Pair) := [(8, (1257063414795575494455610, 1257063417097634030646531))]
def keysA0546 : List (ℕ × Pair) := prefixKeys 546 localA0546
theorem boundA0546 : ∀ e ∈ keysA0546, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 546 (by decide) A0546 rfl localA0546 (by decide +kernel)

def localA0552 : List (ℕ × Pair) := [(41, (1273654750664606893970187, 1273654752998612824041676))]
def keysA0552 : List (ℕ × Pair) := prefixKeys 552 localA0552
theorem boundA0552 : ∀ e ∈ keysA0552, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 552 (by decide) A0552 rfl localA0552 (by decide +kernel)

def localA0558 : List (ℕ × Pair) := [(51, (1289769777485110613372454, 1289769779850280242048760))]
def keysA0558 : List (ℕ × Pair) := prefixKeys 558 localA0558
theorem boundA0558 : ∀ e ∈ keysA0558, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 558 (by decide) A0558 rfl localA0558 (by decide +kernel)

def localA0564 : List (ℕ × Pair) := [(108, (1306858424108378583358934, 1306858426506738014398050))]
def keysA0564 : List (ℕ × Pair) := prefixKeys 564 localA0564
theorem boundA0564 : ∀ e ∈ keysA0564, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 564 (by decide) A0564 rfl localA0564 (by decide +kernel)

def localA0571 : List (ℕ × Pair) := [(71, (1324651415016449051019663, 1324651417449522562629931))]
def keysA0571 : List (ℕ × Pair) := prefixKeys 571 localA0571
theorem boundA0571 : ∀ e ∈ keysA0571, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 571 (by decide) A0571 rfl localA0571 (by decide +kernel)

def localA0600 : List (ℕ × Pair) := [(58, (1401271783713633210891911, 1401271786298002668067144)), (80, (1401727490110269578629079, 1401727492695547618498539))]
def keysA0600 : List (ℕ × Pair) := prefixKeys 600 localA0600
theorem boundA0600 : ∀ e ∈ keysA0600, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 600 (by decide) A0600 rfl localA0600 (by decide +kernel)

def localA0613 : List (ℕ × Pair) := [(79, (1436174815827747660361044, 1436174818482003384447086))]
def keysA0613 : List (ℕ × Pair) := prefixKeys 613 localA0613
theorem boundA0613 : ∀ e ∈ keysA0613, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 613 (by decide) A0613 rfl localA0613 (by decide +kernel)

def localA0883 : List (ℕ × Pair) := [(43, (2151310793956562870501699, 2151310798168490640723757))]
def keysA0883 : List (ℕ × Pair) := prefixKeys 883 localA0883
theorem boundA0883 : ∀ e ∈ keysA0883, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 883 (by decide) A0883 rfl localA0883 (by decide +kernel)

def localA0919 : List (ℕ × Pair) := [(96, (2247859673848334470120725, 2247859678287827531333696))]
def keysA0919 : List (ℕ × Pair) := prefixKeys 919 localA0919
theorem boundA0919 : ∀ e ∈ keysA0919, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 919 (by decide) A0919 rfl localA0919 (by decide +kernel)

def localA0937 : List (ℕ × Pair) := [(122, (2296123756843253791338948, 2296123761397948805477129))]
def keysA0937 : List (ℕ × Pair) := prefixKeys 937 localA0937
theorem boundA0937 : ∀ e ∈ keysA0937, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 937 (by decide) A0937 rfl localA0937 (by decide +kernel)

def localA0974 : List (ℕ × Pair) := [(47, (2392672637159990914389340, 2392672641947976720169204))]
def keysA0974 : List (ℕ × Pair) := prefixKeys 974 localA0974
theorem boundA0974 : ∀ e ∈ keysA0974, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 974 (by decide) A0974 rfl localA0974 (by decide +kernel)

def localA0978 : List (ℕ × Pair) := [(21, (2402739737752156557993087, 2402739742564682848538246))]
def keysA0978 : List (ℕ × Pair) := prefixKeys 978 localA0978
theorem boundA0978 : ∀ e ∈ keysA0978, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 978 (by decide) A0978 rfl localA0978 (by decide +kernel)

def localA1059 : List (ℕ × Pair) := [(78, (2618685259800459206238227, 2618685265148963476398933))]
def keysA1059 : List (ℕ × Pair) := prefixKeys 1059 localA1059
theorem boundA1059 : ∀ e ∈ keysA1059, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 1059 (by decide) A1059 rfl localA1059 (by decide +kernel)

def localA1072 : List (ℕ × Pair) := [(105, (2653712969905397473402485, 2653712975342532638760392))]
def keysA1072 : List (ℕ × Pair) := prefixKeys 1072 localA1072
theorem boundA1072 : ∀ e ∈ keysA1072, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 1072 (by decide) A1072 rfl localA1072 (by decide +kernel)

def localA1113 : List (ℕ × Pair) := [(81, (2761923944233877911301212, 2761923949947728769724112))]
def keysA1113 : List (ℕ × Pair) := prefixKeys 1113 localA1113
theorem boundA1113 : ∀ e ∈ keysA1113, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 1113 (by decide) A1113 rfl localA1113 (by decide +kernel)

def localA1142 : List (ℕ × Pair) := [(89, (2838980763624756678524217, 2838980769538294646272797))]
def keysA1142 : List (ℕ × Pair) := prefixKeys 1142 localA1142
theorem boundA1142 : ∀ e ∈ keysA1142, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 1142 (by decide) A1142 rfl localA1142 (by decide +kernel)

def localA1161 : List (ℕ × Pair) := [(81, (2889191981420722366647510, 2889191987465541103978026))]
def keysA1161 : List (ℕ × Pair) := prefixKeys 1161 localA1161
theorem boundA1161 : ∀ e ∈ keysA1161, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 1161 (by decide) A1161 rfl localA1161 (by decide +kernel)

def localA1279 : List (ℕ × Pair) := [(128, (3203032806829737077676944, 3203032813715287682814504))]
def keysA1279 : List (ℕ × Pair) := prefixKeys 1279 localA1279
theorem boundA1279 : ∀ e ∈ keysA1279, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_bound canonicalA joinBound 1279 (by decide) A1279 rfl localA1279 (by decide +kernel)

def keysAjoin01 : List (ℕ × Pair) := keysA0470 ++ keysA0502
theorem boundAjoin01 : ∀ e ∈ keysAjoin01, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0470 keysA0502 boundA0470 boundA0502

def keysAjoin02 : List (ℕ × Pair) := keysA0512 ++ keysA0520
theorem boundAjoin02 : ∀ e ∈ keysAjoin02, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0512 keysA0520 boundA0512 boundA0520

def keysAjoin03 : List (ℕ × Pair) := keysA0509 ++ keysAjoin02
theorem boundAjoin03 : ∀ e ∈ keysAjoin03, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0509 keysAjoin02 boundA0509 boundAjoin02

def keysAjoin04 : List (ℕ × Pair) := keysAjoin01 ++ keysAjoin03
theorem boundAjoin04 : ∀ e ∈ keysAjoin04, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin01 keysAjoin03 boundAjoin01 boundAjoin03

def keysAjoin05 : List (ℕ × Pair) := keysA0552 ++ keysA0558
theorem boundAjoin05 : ∀ e ∈ keysAjoin05, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0552 keysA0558 boundA0552 boundA0558

def keysAjoin06 : List (ℕ × Pair) := keysA0546 ++ keysAjoin05
theorem boundAjoin06 : ∀ e ∈ keysAjoin06, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0546 keysAjoin05 boundA0546 boundAjoin05

def keysAjoin07 : List (ℕ × Pair) := keysA0571 ++ keysA0600
theorem boundAjoin07 : ∀ e ∈ keysAjoin07, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0571 keysA0600 boundA0571 boundA0600

def keysAjoin08 : List (ℕ × Pair) := keysA0564 ++ keysAjoin07
theorem boundAjoin08 : ∀ e ∈ keysAjoin08, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0564 keysAjoin07 boundA0564 boundAjoin07

def keysAjoin09 : List (ℕ × Pair) := keysAjoin06 ++ keysAjoin08
theorem boundAjoin09 : ∀ e ∈ keysAjoin09, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin06 keysAjoin08 boundAjoin06 boundAjoin08

def keysAjoin10 : List (ℕ × Pair) := keysAjoin04 ++ keysAjoin09
theorem boundAjoin10 : ∀ e ∈ keysAjoin10, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin04 keysAjoin09 boundAjoin04 boundAjoin09

def keysAjoin11 : List (ℕ × Pair) := keysA0883 ++ keysA0919
theorem boundAjoin11 : ∀ e ∈ keysAjoin11, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0883 keysA0919 boundA0883 boundA0919

def keysAjoin12 : List (ℕ × Pair) := keysA0613 ++ keysAjoin11
theorem boundAjoin12 : ∀ e ∈ keysAjoin12, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0613 keysAjoin11 boundA0613 boundAjoin11

def keysAjoin13 : List (ℕ × Pair) := keysA0974 ++ keysA0978
theorem boundAjoin13 : ∀ e ∈ keysAjoin13, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0974 keysA0978 boundA0974 boundA0978

def keysAjoin14 : List (ℕ × Pair) := keysA0937 ++ keysAjoin13
theorem boundAjoin14 : ∀ e ∈ keysAjoin14, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0937 keysAjoin13 boundA0937 boundAjoin13

def keysAjoin15 : List (ℕ × Pair) := keysAjoin12 ++ keysAjoin14
theorem boundAjoin15 : ∀ e ∈ keysAjoin15, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin12 keysAjoin14 boundAjoin12 boundAjoin14

def keysAjoin16 : List (ℕ × Pair) := keysA1072 ++ keysA1113
theorem boundAjoin16 : ∀ e ∈ keysAjoin16, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1072 keysA1113 boundA1072 boundA1113

def keysAjoin17 : List (ℕ × Pair) := keysA1059 ++ keysAjoin16
theorem boundAjoin17 : ∀ e ∈ keysAjoin17, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1059 keysAjoin16 boundA1059 boundAjoin16

def keysAjoin18 : List (ℕ × Pair) := keysA1161 ++ keysA1279
theorem boundAjoin18 : ∀ e ∈ keysAjoin18, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1161 keysA1279 boundA1161 boundA1279

def keysAjoin19 : List (ℕ × Pair) := keysA1142 ++ keysAjoin18
theorem boundAjoin19 : ∀ e ∈ keysAjoin19, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA1142 keysAjoin18 boundA1142 boundAjoin18

def keysAjoin20 : List (ℕ × Pair) := keysAjoin17 ++ keysAjoin19
theorem boundAjoin20 : ∀ e ∈ keysAjoin20, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin17 keysAjoin19 boundAjoin17 boundAjoin19

def keysAjoin21 : List (ℕ × Pair) := keysAjoin15 ++ keysAjoin20
theorem boundAjoin21 : ∀ e ∈ keysAjoin21, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin15 keysAjoin20 boundAjoin15 boundAjoin20

def keysAjoin22 : List (ℕ × Pair) := keysAjoin10 ++ keysAjoin21
theorem boundAjoin22 : ∀ e ∈ keysAjoin22, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin10 keysAjoin21 boundAjoin10 boundAjoin21

theorem ACatalogIdentity : keysAjoin22 = F031V31DFS260.prefixValues := by rfl
theorem ABound : ∀ e ∈ F031V31DFS260.prefixValues, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e := by
  rw [← ACatalogIdentity]
  exact boundAjoin22

theorem actualGroup :
    GroupFacts F031V31DFS260.rows ((rows_443.take 1).map toRect)
      (919131887298703802 : ℤ) :=
  F031V31DFS260.group_of_actual_readers (tileReader canonicalT)
    (prefixReader canonicalA) canonicalReaders.1 canonicalReaders.2 TBound ABound

end F031V31DFS260Batched
#print axioms F031V31DFS260Batched.TBound
#print axioms F031V31DFS260Batched.ABound
#print axioms F031V31DFS260Batched.actualGroup
