import RootAssembly
import SourceBinding
import ImbalancedChen.P4AOriginalCompactConcretePartition

/-! Design type-validation of the exact original 61-leaf / 60-join source tree.
No production V31RowChunk imports. The leaf inputs represent the original
proof obligations; this module proves only their typed composition. -/
open ImbalancedChen
open scoped BigOperators
open P2FirstIntegralSeriesSourceOnly P2OriginalCompactPrimitive2DSoundness
open OriginalThirdFiniteReserveSourceOnly
open P2OriginalCompactPrimitive2DCap P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition
open P4AOriginalCompactCertificateConsumer P4AOriginalCertificateBaseCost P4AOriginalCertificateFiniteEndpoint
open F031V31
namespace F031V31FullTreeProbe

structure LeafInputs where
  xs229 : List Row
  facts229 : GroupFacts xs229 ((rows_229.drop 18).map toRect) (539647902880603429883 : ℤ)
  xs257 : List Row
  facts257 : GroupFacts xs257 (rows_257.map toRect) (13546119142478945691 : ℤ)
  xs443 : List Row
  facts443 : GroupFacts xs443 (rows_443.map toRect) (633014006619969263394 : ℤ)
  xs540 : List Row
  facts540 : GroupFacts xs540 (rows_540.map toRect) (403191973618129673239 : ℤ)
  xs698 : List Row
  facts698 : GroupFacts xs698 (rows_698.map toRect) (920656072198114018442 : ℤ)
  xs942 : List Row
  facts942 : GroupFacts xs942 (rows_942.map toRect) (1656426550375494023880 : ℤ)
  xs1197 : List Row
  facts1197 : GroupFacts xs1197 (rows_1197.map toRect) (1940510682403052785793 : ℤ)
  xs1269 : List Row
  facts1269 : GroupFacts xs1269 (rows_1269.map toRect) (180792287389065170593 : ℤ)
  xs1437 : List Row
  facts1437 : GroupFacts xs1437 (rows_1437.map toRect) (871526910480963930528 : ℤ)
  xs1530 : List Row
  facts1530 : GroupFacts xs1530 (rows_1530.map toRect) (449709983647074722138 : ℤ)
  xs1787 : List Row
  facts1787 : GroupFacts xs1787 (rows_1787.map toRect) (2601860919364277690855 : ℤ)
  xs1914 : List Row
  facts1914 : GroupFacts xs1914 (rows_1914.map toRect) (1417947907316753401739 : ℤ)
  xs2046 : List Row
  facts2046 : GroupFacts xs2046 (rows_2046.map toRect) (1651470204342525358865 : ℤ)
  xs2245 : List Row
  facts2245 : GroupFacts xs2245 (rows_2245.map toRect) (1422446746657932684852 : ℤ)
  xs2480 : List Row
  facts2480 : GroupFacts xs2480 (rows_2480.map toRect) (2391808294326365424592 : ℤ)
  xs2613 : List Row
  facts2613 : GroupFacts xs2613 (rows_2613.map toRect) (1281432489274166071782 : ℤ)
  xs2721 : List Row
  facts2721 : GroupFacts xs2721 (rows_2721.map toRect) (1012377545736073332012 : ℤ)
  xs2928 : List Row
  facts2928 : GroupFacts xs2928 (rows_2928.map toRect) (2935689044074631886848 : ℤ)
  xs3184 : List Row
  facts3184 : GroupFacts xs3184 (rows_3184.map toRect) (4560861166879692807014 : ℤ)
  xs3298 : List Row
  facts3298 : GroupFacts xs3298 (rows_3298.map toRect) (1186836175508326149410 : ℤ)
  xs3511 : List Row
  facts3511 : GroupFacts xs3511 (rows_3511.map toRect) (2899025901823466485963 : ℤ)
  xs3631 : List Row
  facts3631 : GroupFacts xs3631 (rows_3631.map toRect) (1374751465720856459121 : ℤ)
  xs3816 : List Row
  facts3816 : GroupFacts xs3816 (rows_3816.map toRect) (2665053305291059270303 : ℤ)
  xs4073 : List Row
  facts4073 : GroupFacts xs4073 (rows_4073.map toRect) (3892888680705783647214 : ℤ)
  xs4328 : List Row
  facts4328 : GroupFacts xs4328 (rows_4328.map toRect) (4356554496055462375141 : ℤ)
  xs4580 : List Row
  facts4580 : GroupFacts xs4580 (rows_4580.map toRect) (3177298533580927214858 : ℤ)
  xs4835 : List Row
  facts4835 : GroupFacts xs4835 (rows_4835.map toRect) (3522013959174347901202 : ℤ)
  xs5093 : List Row
  facts5093 : GroupFacts xs5093 (rows_5093.map toRect) (4645625713666133459637 : ℤ)
  xs5348 : List Row
  facts5348 : GroupFacts xs5348 (rows_5348.map toRect) (3833587123220493136306 : ℤ)
  xs5603 : List Row
  facts5603 : GroupFacts xs5603 (rows_5603.map toRect) (4103618652555805554664 : ℤ)
  xs5859 : List Row
  facts5859 : GroupFacts xs5859 (rows_5859.map toRect) (4181112872453775159608 : ℤ)
  xs6117 : List Row
  facts6117 : GroupFacts xs6117 (rows_6117.map toRect) (3715996779824125514319 : ℤ)
  xs6372 : List Row
  facts6372 : GroupFacts xs6372 (rows_6372.map toRect) (3151488726339689251307 : ℤ)
  xs6504 : List Row
  facts6504 : GroupFacts xs6504 (rows_6504.map toRect) (2499144012346510910880 : ℤ)
  xs6657 : List Row
  facts6657 : GroupFacts xs6657 (rows_6657.map toRect) (2745234842482351366241 : ℤ)
  xs6913 : List Row
  facts6913 : GroupFacts xs6913 (rows_6913.map toRect) (3863677620605495326138 : ℤ)
  xs7125 : List Row
  facts7125 : GroupFacts xs7125 (rows_7125.map toRect) (2315107457240091516397 : ℤ)
  xs7236 : List Row
  facts7236 : GroupFacts xs7236 (rows_7236.map toRect) (1019931307911274043394 : ℤ)
  xs7460 : List Row
  facts7460 : GroupFacts xs7460 (rows_7460.map toRect) (2523390882845660267238 : ℤ)
  xs7570 : List Row
  facts7570 : GroupFacts xs7570 (rows_7570.map toRect) (1033521090912722906054 : ℤ)
  xs7744 : List Row
  facts7744 : GroupFacts xs7744 (rows_7744.map toRect) (2974269208097030446432 : ℤ)
  xs7925 : List Row
  facts7925 : GroupFacts xs7925 (rows_7925.map toRect) (3177631347763718201591 : ℤ)
  xs8181 : List Row
  facts8181 : GroupFacts xs8181 (rows_8181.map toRect) (4435824254319645675188 : ℤ)
  xs8365 : List Row
  facts8365 : GroupFacts xs8365 (rows_8365.map toRect) (3344997787286273149197 : ℤ)
  xs8548 : List Row
  facts8548 : GroupFacts xs8548 (rows_8548.map toRect) (3469968824712147418424 : ℤ)
  xs8804 : List Row
  facts8804 : GroupFacts xs8804 (rows_8804.map toRect) (4888044684701393592369 : ℤ)
  xs9043 : List Row
  facts9043 : GroupFacts xs9043 (rows_9043.map toRect) (2762797646561802892220 : ℤ)
  xs9146 : List Row
  facts9146 : GroupFacts xs9146 (rows_9146.map toRect) (1065057446877831917661 : ℤ)
  xs9390 : List Row
  facts9390 : GroupFacts xs9390 (rows_9390.map toRect) (2994284959622429294633 : ℤ)
  xs9493 : List Row
  facts9493 : GroupFacts xs9493 (rows_9493.map toRect) (1108499891287332968854 : ℤ)
  xs9649 : List Row
  facts9649 : GroupFacts xs9649 (rows_9649.map toRect) (3391015077795258135996 : ℤ)
  xs9904 : List Row
  facts9904 : GroupFacts xs9904 (rows_9904.map toRect) (5120758013699250590956 : ℤ)
  xs10039 : List Row
  facts10039 : GroupFacts xs10039 (rows_10039.map toRect) (2438828091039162643835 : ℤ)
  xs10296 : List Row
  facts10296 : GroupFacts xs10296 (rows_10296.map toRect) (3122365429090783607515 : ℤ)
  xs10399 : List Row
  facts10399 : GroupFacts xs10399 (rows_10399.map toRect) (1142886720186644954367 : ℤ)
  xs10655 : List Row
  facts10655 : GroupFacts xs10655 (rows_10655.map toRect) (3196138609687893442886 : ℤ)
  xs10758 : List Row
  facts10758 : GroupFacts xs10758 (rows_10758.map toRect) (1171473905365116244222 : ℤ)
  xs10895 : List Row
  facts10895 : GroupFacts xs10895 (rows_10895.map toRect) (1462046968226132589755 : ℤ)
  xs11042 : List Row
  facts11042 : GroupFacts xs11042 (rows_11042.map toRect) (1657585243005409414475 : ℤ)
  xs11302 : List Row
  facts11302 : GroupFacts xs11302 (rows_11302.map toRect) (1878104841846162737137 : ℤ)
  xs11304 : List Row
  facts11304 : GroupFacts xs11304 (rows_11304.map toRect) (35214074180532879513 : ℤ)

def xs699 (h : LeafInputs) : List Row := h.xs540 ++ h.xs698
theorem sourceJoin699 : rows_540.map toRect ++ rows_698.map toRect = rows_699.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts699 (h : LeafInputs) : GroupFacts (xs699 h) (rows_699.map toRect) (1323848045816243691681 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs540 h.xs698 _ _ (403191973618129673239 : ℤ) (920656072198114018442 : ℤ) h.facts540 h.facts698)
    sourceJoin699 (by decide +kernel)

def xs1198 (h : LeafInputs) : List Row := h.xs942 ++ h.xs1197
theorem sourceJoin1198 : rows_942.map toRect ++ rows_1197.map toRect = rows_1198.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts1198 (h : LeafInputs) : GroupFacts (xs1198 h) (rows_1198.map toRect) (3596937232778546809673 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs942 h.xs1197 _ _ (1656426550375494023880 : ℤ) (1940510682403052785793 : ℤ) h.facts942 h.facts1197)
    sourceJoin1198 (by decide +kernel)

def xs1199 (h : LeafInputs) : List Row := (xs699 h) ++ (xs1198 h)
theorem sourceJoin1199 : rows_699.map toRect ++ rows_1198.map toRect = rows_1199.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts1199 (h : LeafInputs) : GroupFacts (xs1199 h) (rows_1199.map toRect) (4920785278594790501354 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs699 h) (xs1198 h) _ _ (1323848045816243691681 : ℤ) (3596937232778546809673 : ℤ) (facts699 h) (facts1198 h))
    sourceJoin1199 (by decide +kernel)

def xs1200 (h : LeafInputs) : List Row := h.xs443 ++ (xs1199 h)
theorem sourceJoin1200 : rows_443.map toRect ++ rows_1199.map toRect = rows_1200.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts1200 (h : LeafInputs) : GroupFacts (xs1200 h) (rows_1200.map toRect) (5553799285214759764748 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs443 (xs1199 h) _ _ (633014006619969263394 : ℤ) (4920785278594790501354 : ℤ) h.facts443 (facts1199 h))
    sourceJoin1200 (by decide +kernel)

def xs1531 (h : LeafInputs) : List Row := h.xs1437 ++ h.xs1530
theorem sourceJoin1531 : rows_1437.map toRect ++ rows_1530.map toRect = rows_1531.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts1531 (h : LeafInputs) : GroupFacts (xs1531 h) (rows_1531.map toRect) (1321236894128038652666 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs1437 h.xs1530 _ _ (871526910480963930528 : ℤ) (449709983647074722138 : ℤ) h.facts1437 h.facts1530)
    sourceJoin1531 (by decide +kernel)

def xs1532 (h : LeafInputs) : List Row := h.xs1269 ++ (xs1531 h)
theorem sourceJoin1532 : rows_1269.map toRect ++ rows_1531.map toRect = rows_1532.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts1532 (h : LeafInputs) : GroupFacts (xs1532 h) (rows_1532.map toRect) (1502029181517103823259 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs1269 (xs1531 h) _ _ (180792287389065170593 : ℤ) (1321236894128038652666 : ℤ) h.facts1269 (facts1531 h))
    sourceJoin1532 (by decide +kernel)

def xs2047 (h : LeafInputs) : List Row := h.xs1914 ++ h.xs2046
theorem sourceJoin2047 : rows_1914.map toRect ++ rows_2046.map toRect = rows_2047.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2047 (h : LeafInputs) : GroupFacts (xs2047 h) (rows_2047.map toRect) (3069418111659278760604 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs1914 h.xs2046 _ _ (1417947907316753401739 : ℤ) (1651470204342525358865 : ℤ) h.facts1914 h.facts2046)
    sourceJoin2047 (by decide +kernel)

def xs2048 (h : LeafInputs) : List Row := h.xs1787 ++ (xs2047 h)
theorem sourceJoin2048 : rows_1787.map toRect ++ rows_2047.map toRect = rows_2048.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2048 (h : LeafInputs) : GroupFacts (xs2048 h) (rows_2048.map toRect) (5671279031023556451459 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs1787 (xs2047 h) _ _ (2601860919364277690855 : ℤ) (3069418111659278760604 : ℤ) h.facts1787 (facts2047 h))
    sourceJoin2048 (by decide +kernel)

def xs2481 (h : LeafInputs) : List Row := h.xs2245 ++ h.xs2480
theorem sourceJoin2481 : rows_2245.map toRect ++ rows_2480.map toRect = rows_2481.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2481 (h : LeafInputs) : GroupFacts (xs2481 h) (rows_2481.map toRect) (3814255040984298109444 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs2245 h.xs2480 _ _ (1422446746657932684852 : ℤ) (2391808294326365424592 : ℤ) h.facts2245 h.facts2480)
    sourceJoin2481 (by decide +kernel)

def xs2482 (h : LeafInputs) : List Row := (xs2048 h) ++ (xs2481 h)
theorem sourceJoin2482 : rows_2048.map toRect ++ rows_2481.map toRect = rows_2482.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2482 (h : LeafInputs) : GroupFacts (xs2482 h) (rows_2482.map toRect) (9485534072007854560903 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs2048 h) (xs2481 h) _ _ (5671279031023556451459 : ℤ) (3814255040984298109444 : ℤ) (facts2048 h) (facts2481 h))
    sourceJoin2482 (by decide +kernel)

def xs2483 (h : LeafInputs) : List Row := (xs1532 h) ++ (xs2482 h)
theorem sourceJoin2483 : rows_1532.map toRect ++ rows_2482.map toRect = rows_2483.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2483 (h : LeafInputs) : GroupFacts (xs2483 h) (rows_2483.map toRect) (10987563253524958384162 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs1532 h) (xs2482 h) _ _ (1502029181517103823259 : ℤ) (9485534072007854560903 : ℤ) (facts1532 h) (facts2482 h))
    sourceJoin2483 (by decide +kernel)

def xs2484 (h : LeafInputs) : List Row := (xs1200 h) ++ (xs2483 h)
theorem sourceJoin2484 : rows_1200.map toRect ++ rows_2483.map toRect = rows_2484.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2484 (h : LeafInputs) : GroupFacts (xs2484 h) (rows_2484.map toRect) (16541362538739718148910 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs1200 h) (xs2483 h) _ _ (5553799285214759764748 : ℤ) (10987563253524958384162 : ℤ) (facts1200 h) (facts2483 h))
    sourceJoin2484 (by decide +kernel)

def xs2485 (h : LeafInputs) : List Row := h.xs257 ++ (xs2484 h)
theorem sourceJoin2485 : rows_257.map toRect ++ rows_2484.map toRect = rows_2485.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2485 (h : LeafInputs) : GroupFacts (xs2485 h) (rows_2485.map toRect) (16554908657882197094601 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs257 (xs2484 h) _ _ (13546119142478945691 : ℤ) (16541362538739718148910 : ℤ) h.facts257 (facts2484 h))
    sourceJoin2485 (by decide +kernel)

def xs2929 (h : LeafInputs) : List Row := h.xs2721 ++ h.xs2928
theorem sourceJoin2929 : rows_2721.map toRect ++ rows_2928.map toRect = rows_2929.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts2929 (h : LeafInputs) : GroupFacts (xs2929 h) (rows_2929.map toRect) (3948066589810705218860 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs2721 h.xs2928 _ _ (1012377545736073332012 : ℤ) (2935689044074631886848 : ℤ) h.facts2721 h.facts2928)
    sourceJoin2929 (by decide +kernel)

def xs3185 (h : LeafInputs) : List Row := (xs2929 h) ++ h.xs3184
theorem sourceJoin3185 : rows_2929.map toRect ++ rows_3184.map toRect = rows_3185.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts3185 (h : LeafInputs) : GroupFacts (xs3185 h) (rows_3185.map toRect) (8508927756690398025874 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs2929 h) h.xs3184 _ _ (3948066589810705218860 : ℤ) (4560861166879692807014 : ℤ) (facts2929 h) h.facts3184)
    sourceJoin3185 (by decide +kernel)

def xs3186 (h : LeafInputs) : List Row := h.xs2613 ++ (xs3185 h)
theorem sourceJoin3186 : rows_2613.map toRect ++ rows_3185.map toRect = rows_3186.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts3186 (h : LeafInputs) : GroupFacts (xs3186 h) (rows_3186.map toRect) (9790360245964564097656 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs2613 (xs3185 h) _ _ (1281432489274166071782 : ℤ) (8508927756690398025874 : ℤ) h.facts2613 (facts3185 h))
    sourceJoin3186 (by decide +kernel)

def xs3512 (h : LeafInputs) : List Row := h.xs3298 ++ h.xs3511
theorem sourceJoin3512 : rows_3298.map toRect ++ rows_3511.map toRect = rows_3512.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts3512 (h : LeafInputs) : GroupFacts (xs3512 h) (rows_3512.map toRect) (4085862077331792635373 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs3298 h.xs3511 _ _ (1186836175508326149410 : ℤ) (2899025901823466485963 : ℤ) h.facts3298 h.facts3511)
    sourceJoin3512 (by decide +kernel)

def xs3817 (h : LeafInputs) : List Row := h.xs3631 ++ h.xs3816
theorem sourceJoin3817 : rows_3631.map toRect ++ rows_3816.map toRect = rows_3817.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts3817 (h : LeafInputs) : GroupFacts (xs3817 h) (rows_3817.map toRect) (4039804771011915729424 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs3631 h.xs3816 _ _ (1374751465720856459121 : ℤ) (2665053305291059270303 : ℤ) h.facts3631 h.facts3816)
    sourceJoin3817 (by decide +kernel)

def xs3818 (h : LeafInputs) : List Row := (xs3512 h) ++ (xs3817 h)
theorem sourceJoin3818 : rows_3512.map toRect ++ rows_3817.map toRect = rows_3818.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts3818 (h : LeafInputs) : GroupFacts (xs3818 h) (rows_3818.map toRect) (8125666848343708364797 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs3512 h) (xs3817 h) _ _ (4085862077331792635373 : ℤ) (4039804771011915729424 : ℤ) (facts3512 h) (facts3817 h))
    sourceJoin3818 (by decide +kernel)

def xs4329 (h : LeafInputs) : List Row := h.xs4073 ++ h.xs4328
theorem sourceJoin4329 : rows_4073.map toRect ++ rows_4328.map toRect = rows_4329.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts4329 (h : LeafInputs) : GroupFacts (xs4329 h) (rows_4329.map toRect) (8249443176761246022355 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs4073 h.xs4328 _ _ (3892888680705783647214 : ℤ) (4356554496055462375141 : ℤ) h.facts4073 h.facts4328)
    sourceJoin4329 (by decide +kernel)

def xs4836 (h : LeafInputs) : List Row := h.xs4580 ++ h.xs4835
theorem sourceJoin4836 : rows_4580.map toRect ++ rows_4835.map toRect = rows_4836.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts4836 (h : LeafInputs) : GroupFacts (xs4836 h) (rows_4836.map toRect) (6699312492755275116060 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs4580 h.xs4835 _ _ (3177298533580927214858 : ℤ) (3522013959174347901202 : ℤ) h.facts4580 h.facts4835)
    sourceJoin4836 (by decide +kernel)

def xs4837 (h : LeafInputs) : List Row := (xs4329 h) ++ (xs4836 h)
theorem sourceJoin4837 : rows_4329.map toRect ++ rows_4836.map toRect = rows_4837.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts4837 (h : LeafInputs) : GroupFacts (xs4837 h) (rows_4837.map toRect) (14948755669516521138415 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs4329 h) (xs4836 h) _ _ (8249443176761246022355 : ℤ) (6699312492755275116060 : ℤ) (facts4329 h) (facts4836 h))
    sourceJoin4837 (by decide +kernel)

def xs4838 (h : LeafInputs) : List Row := (xs3818 h) ++ (xs4837 h)
theorem sourceJoin4838 : rows_3818.map toRect ++ rows_4837.map toRect = rows_4838.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts4838 (h : LeafInputs) : GroupFacts (xs4838 h) (rows_4838.map toRect) (23074422517860229503212 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs3818 h) (xs4837 h) _ _ (8125666848343708364797 : ℤ) (14948755669516521138415 : ℤ) (facts3818 h) (facts4837 h))
    sourceJoin4838 (by decide +kernel)

def xs5604 (h : LeafInputs) : List Row := h.xs5348 ++ h.xs5603
theorem sourceJoin5604 : rows_5348.map toRect ++ rows_5603.map toRect = rows_5604.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts5604 (h : LeafInputs) : GroupFacts (xs5604 h) (rows_5604.map toRect) (7937205775776298690970 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs5348 h.xs5603 _ _ (3833587123220493136306 : ℤ) (4103618652555805554664 : ℤ) h.facts5348 h.facts5603)
    sourceJoin5604 (by decide +kernel)

def xs5860 (h : LeafInputs) : List Row := (xs5604 h) ++ h.xs5859
theorem sourceJoin5860 : rows_5604.map toRect ++ rows_5859.map toRect = rows_5860.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts5860 (h : LeafInputs) : GroupFacts (xs5860 h) (rows_5860.map toRect) (12118318648230073850578 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs5604 h) h.xs5859 _ _ (7937205775776298690970 : ℤ) (4181112872453775159608 : ℤ) (facts5604 h) h.facts5859)
    sourceJoin5860 (by decide +kernel)

def xs5861 (h : LeafInputs) : List Row := h.xs5093 ++ (xs5860 h)
theorem sourceJoin5861 : rows_5093.map toRect ++ rows_5860.map toRect = rows_5861.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts5861 (h : LeafInputs) : GroupFacts (xs5861 h) (rows_5861.map toRect) (16763944361896207310215 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs5093 (xs5860 h) _ _ (4645625713666133459637 : ℤ) (12118318648230073850578 : ℤ) h.facts5093 (facts5860 h))
    sourceJoin5861 (by decide +kernel)

def xs5862 (h : LeafInputs) : List Row := (xs4838 h) ++ (xs5861 h)
theorem sourceJoin5862 : rows_4838.map toRect ++ rows_5861.map toRect = rows_5862.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts5862 (h : LeafInputs) : GroupFacts (xs5862 h) (rows_5862.map toRect) (39838366879756436813427 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs4838 h) (xs5861 h) _ _ (23074422517860229503212 : ℤ) (16763944361896207310215 : ℤ) (facts4838 h) (facts5861 h))
    sourceJoin5862 (by decide +kernel)

def xs5863 (h : LeafInputs) : List Row := (xs3186 h) ++ (xs5862 h)
theorem sourceJoin5863 : rows_3186.map toRect ++ rows_5862.map toRect = rows_5863.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts5863 (h : LeafInputs) : GroupFacts (xs5863 h) (rows_5863.map toRect) (49628727125721000911083 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs3186 h) (xs5862 h) _ _ (9790360245964564097656 : ℤ) (39838366879756436813427 : ℤ) (facts3186 h) (facts5862 h))
    sourceJoin5863 (by decide +kernel)

def xs6373 (h : LeafInputs) : List Row := h.xs6117 ++ h.xs6372
theorem sourceJoin6373 : rows_6117.map toRect ++ rows_6372.map toRect = rows_6373.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts6373 (h : LeafInputs) : GroupFacts (xs6373 h) (rows_6373.map toRect) (6867485506163814765626 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs6117 h.xs6372 _ _ (3715996779824125514319 : ℤ) (3151488726339689251307 : ℤ) h.facts6117 h.facts6372)
    sourceJoin6373 (by decide +kernel)

def xs6658 (h : LeafInputs) : List Row := h.xs6504 ++ h.xs6657
theorem sourceJoin6658 : rows_6504.map toRect ++ rows_6657.map toRect = rows_6658.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts6658 (h : LeafInputs) : GroupFacts (xs6658 h) (rows_6658.map toRect) (5244378854828862277121 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs6504 h.xs6657 _ _ (2499144012346510910880 : ℤ) (2745234842482351366241 : ℤ) h.facts6504 h.facts6657)
    sourceJoin6658 (by decide +kernel)

def xs6914 (h : LeafInputs) : List Row := (xs6658 h) ++ h.xs6913
theorem sourceJoin6914 : rows_6658.map toRect ++ rows_6913.map toRect = rows_6914.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts6914 (h : LeafInputs) : GroupFacts (xs6914 h) (rows_6914.map toRect) (9108056475434357603259 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs6658 h) h.xs6913 _ _ (5244378854828862277121 : ℤ) (3863677620605495326138 : ℤ) (facts6658 h) h.facts6913)
    sourceJoin6914 (by decide +kernel)

def xs6915 (h : LeafInputs) : List Row := (xs6373 h) ++ (xs6914 h)
theorem sourceJoin6915 : rows_6373.map toRect ++ rows_6914.map toRect = rows_6915.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts6915 (h : LeafInputs) : GroupFacts (xs6915 h) (rows_6915.map toRect) (15975541981598172368885 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs6373 h) (xs6914 h) _ _ (6867485506163814765626 : ℤ) (9108056475434357603259 : ℤ) (facts6373 h) (facts6914 h))
    sourceJoin6915 (by decide +kernel)

def xs7237 (h : LeafInputs) : List Row := h.xs7125 ++ h.xs7236
theorem sourceJoin7237 : rows_7125.map toRect ++ rows_7236.map toRect = rows_7237.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts7237 (h : LeafInputs) : GroupFacts (xs7237 h) (rows_7237.map toRect) (3335038765151365559791 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs7125 h.xs7236 _ _ (2315107457240091516397 : ℤ) (1019931307911274043394 : ℤ) h.facts7125 h.facts7236)
    sourceJoin7237 (by decide +kernel)

def xs7571 (h : LeafInputs) : List Row := h.xs7460 ++ h.xs7570
theorem sourceJoin7571 : rows_7460.map toRect ++ rows_7570.map toRect = rows_7571.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts7571 (h : LeafInputs) : GroupFacts (xs7571 h) (rows_7571.map toRect) (3556911973758383173292 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs7460 h.xs7570 _ _ (2523390882845660267238 : ℤ) (1033521090912722906054 : ℤ) h.facts7460 h.facts7570)
    sourceJoin7571 (by decide +kernel)

def xs7572 (h : LeafInputs) : List Row := (xs7237 h) ++ (xs7571 h)
theorem sourceJoin7572 : rows_7237.map toRect ++ rows_7571.map toRect = rows_7572.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts7572 (h : LeafInputs) : GroupFacts (xs7572 h) (rows_7572.map toRect) (6891950738909748733083 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs7237 h) (xs7571 h) _ _ (3335038765151365559791 : ℤ) (3556911973758383173292 : ℤ) (facts7237 h) (facts7571 h))
    sourceJoin7572 (by decide +kernel)

def xs7573 (h : LeafInputs) : List Row := (xs6915 h) ++ (xs7572 h)
theorem sourceJoin7573 : rows_6915.map toRect ++ rows_7572.map toRect = rows_7573.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts7573 (h : LeafInputs) : GroupFacts (xs7573 h) (rows_7573.map toRect) (22867492720507921101968 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs6915 h) (xs7572 h) _ _ (15975541981598172368885 : ℤ) (6891950738909748733083 : ℤ) (facts6915 h) (facts7572 h))
    sourceJoin7573 (by decide +kernel)

def xs7926 (h : LeafInputs) : List Row := h.xs7744 ++ h.xs7925
theorem sourceJoin7926 : rows_7744.map toRect ++ rows_7925.map toRect = rows_7926.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts7926 (h : LeafInputs) : GroupFacts (xs7926 h) (rows_7926.map toRect) (6151900555860748648023 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs7744 h.xs7925 _ _ (2974269208097030446432 : ℤ) (3177631347763718201591 : ℤ) h.facts7744 h.facts7925)
    sourceJoin7926 (by decide +kernel)

def xs8182 (h : LeafInputs) : List Row := (xs7926 h) ++ h.xs8181
theorem sourceJoin8182 : rows_7926.map toRect ++ rows_8181.map toRect = rows_8182.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts8182 (h : LeafInputs) : GroupFacts (xs8182 h) (rows_8182.map toRect) (10587724810180394323211 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs7926 h) h.xs8181 _ _ (6151900555860748648023 : ℤ) (4435824254319645675188 : ℤ) (facts7926 h) h.facts8181)
    sourceJoin8182 (by decide +kernel)

def xs8549 (h : LeafInputs) : List Row := h.xs8365 ++ h.xs8548
theorem sourceJoin8549 : rows_8365.map toRect ++ rows_8548.map toRect = rows_8549.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts8549 (h : LeafInputs) : GroupFacts (xs8549 h) (rows_8549.map toRect) (6814966611998420567621 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs8365 h.xs8548 _ _ (3344997787286273149197 : ℤ) (3469968824712147418424 : ℤ) h.facts8365 h.facts8548)
    sourceJoin8549 (by decide +kernel)

def xs8805 (h : LeafInputs) : List Row := (xs8549 h) ++ h.xs8804
theorem sourceJoin8805 : rows_8549.map toRect ++ rows_8804.map toRect = rows_8805.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts8805 (h : LeafInputs) : GroupFacts (xs8805 h) (rows_8805.map toRect) (11703011296699814159990 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs8549 h) h.xs8804 _ _ (6814966611998420567621 : ℤ) (4888044684701393592369 : ℤ) (facts8549 h) h.facts8804)
    sourceJoin8805 (by decide +kernel)

def xs8806 (h : LeafInputs) : List Row := (xs8182 h) ++ (xs8805 h)
theorem sourceJoin8806 : rows_8182.map toRect ++ rows_8805.map toRect = rows_8806.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts8806 (h : LeafInputs) : GroupFacts (xs8806 h) (rows_8806.map toRect) (22290736106880208483201 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs8182 h) (xs8805 h) _ _ (10587724810180394323211 : ℤ) (11703011296699814159990 : ℤ) (facts8182 h) (facts8805 h))
    sourceJoin8806 (by decide +kernel)

def xs9147 (h : LeafInputs) : List Row := h.xs9043 ++ h.xs9146
theorem sourceJoin9147 : rows_9043.map toRect ++ rows_9146.map toRect = rows_9147.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts9147 (h : LeafInputs) : GroupFacts (xs9147 h) (rows_9147.map toRect) (3827855093439634809881 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs9043 h.xs9146 _ _ (2762797646561802892220 : ℤ) (1065057446877831917661 : ℤ) h.facts9043 h.facts9146)
    sourceJoin9147 (by decide +kernel)

def xs9494 (h : LeafInputs) : List Row := h.xs9390 ++ h.xs9493
theorem sourceJoin9494 : rows_9390.map toRect ++ rows_9493.map toRect = rows_9494.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts9494 (h : LeafInputs) : GroupFacts (xs9494 h) (rows_9494.map toRect) (4102784850909762263487 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs9390 h.xs9493 _ _ (2994284959622429294633 : ℤ) (1108499891287332968854 : ℤ) h.facts9390 h.facts9493)
    sourceJoin9494 (by decide +kernel)

def xs9495 (h : LeafInputs) : List Row := (xs9147 h) ++ (xs9494 h)
theorem sourceJoin9495 : rows_9147.map toRect ++ rows_9494.map toRect = rows_9495.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts9495 (h : LeafInputs) : GroupFacts (xs9495 h) (rows_9495.map toRect) (7930639944349397073368 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs9147 h) (xs9494 h) _ _ (3827855093439634809881 : ℤ) (4102784850909762263487 : ℤ) (facts9147 h) (facts9494 h))
    sourceJoin9495 (by decide +kernel)

def xs9496 (h : LeafInputs) : List Row := (xs8806 h) ++ (xs9495 h)
theorem sourceJoin9496 : rows_8806.map toRect ++ rows_9495.map toRect = rows_9496.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts9496 (h : LeafInputs) : GroupFacts (xs9496 h) (rows_9496.map toRect) (30221376051229605556569 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs8806 h) (xs9495 h) _ _ (22290736106880208483201 : ℤ) (7930639944349397073368 : ℤ) (facts8806 h) (facts9495 h))
    sourceJoin9496 (by decide +kernel)

def xs9497 (h : LeafInputs) : List Row := (xs7573 h) ++ (xs9496 h)
theorem sourceJoin9497 : rows_7573.map toRect ++ rows_9496.map toRect = rows_9497.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts9497 (h : LeafInputs) : GroupFacts (xs9497 h) (rows_9497.map toRect) (53088868771737526658537 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs7573 h) (xs9496 h) _ _ (22867492720507921101968 : ℤ) (30221376051229605556569 : ℤ) (facts7573 h) (facts9496 h))
    sourceJoin9497 (by decide +kernel)

def xs10040 (h : LeafInputs) : List Row := h.xs9904 ++ h.xs10039
theorem sourceJoin10040 : rows_9904.map toRect ++ rows_10039.map toRect = rows_10040.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts10040 (h : LeafInputs) : GroupFacts (xs10040 h) (rows_10040.map toRect) (7559586104738413234791 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs9904 h.xs10039 _ _ (5120758013699250590956 : ℤ) (2438828091039162643835 : ℤ) h.facts9904 h.facts10039)
    sourceJoin10040 (by decide +kernel)

def xs10041 (h : LeafInputs) : List Row := h.xs9649 ++ (xs10040 h)
theorem sourceJoin10041 : rows_9649.map toRect ++ rows_10040.map toRect = rows_10041.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts10041 (h : LeafInputs) : GroupFacts (xs10041 h) (rows_10041.map toRect) (10950601182533671370787 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs9649 (xs10040 h) _ _ (3391015077795258135996 : ℤ) (7559586104738413234791 : ℤ) h.facts9649 (facts10040 h))
    sourceJoin10041 (by decide +kernel)

def xs10400 (h : LeafInputs) : List Row := h.xs10296 ++ h.xs10399
theorem sourceJoin10400 : rows_10296.map toRect ++ rows_10399.map toRect = rows_10400.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts10400 (h : LeafInputs) : GroupFacts (xs10400 h) (rows_10400.map toRect) (4265252149277428561882 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs10296 h.xs10399 _ _ (3122365429090783607515 : ℤ) (1142886720186644954367 : ℤ) h.facts10296 h.facts10399)
    sourceJoin10400 (by decide +kernel)

def xs10759 (h : LeafInputs) : List Row := h.xs10655 ++ h.xs10758
theorem sourceJoin10759 : rows_10655.map toRect ++ rows_10758.map toRect = rows_10759.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts10759 (h : LeafInputs) : GroupFacts (xs10759 h) (rows_10759.map toRect) (4367612515053009687108 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs10655 h.xs10758 _ _ (3196138609687893442886 : ℤ) (1171473905365116244222 : ℤ) h.facts10655 h.facts10758)
    sourceJoin10759 (by decide +kernel)

def xs10760 (h : LeafInputs) : List Row := (xs10400 h) ++ (xs10759 h)
theorem sourceJoin10760 : rows_10400.map toRect ++ rows_10759.map toRect = rows_10760.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts10760 (h : LeafInputs) : GroupFacts (xs10760 h) (rows_10760.map toRect) (8632864664330438248990 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs10400 h) (xs10759 h) _ _ (4265252149277428561882 : ℤ) (4367612515053009687108 : ℤ) (facts10400 h) (facts10759 h))
    sourceJoin10760 (by decide +kernel)

def xs11043 (h : LeafInputs) : List Row := h.xs10895 ++ h.xs11042
theorem sourceJoin11043 : rows_10895.map toRect ++ rows_11042.map toRect = rows_11043.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts11043 (h : LeafInputs) : GroupFacts (xs11043 h) (rows_11043.map toRect) (3119632211231542004230 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs10895 h.xs11042 _ _ (1462046968226132589755 : ℤ) (1657585243005409414475 : ℤ) h.facts10895 h.facts11042)
    sourceJoin11043 (by decide +kernel)

def xs11044 (h : LeafInputs) : List Row := (xs10760 h) ++ (xs11043 h)
theorem sourceJoin11044 : rows_10760.map toRect ++ rows_11043.map toRect = rows_11044.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts11044 (h : LeafInputs) : GroupFacts (xs11044 h) (rows_11044.map toRect) (11752496875561980253220 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs10760 h) (xs11043 h) _ _ (8632864664330438248990 : ℤ) (3119632211231542004230 : ℤ) (facts10760 h) (facts11043 h))
    sourceJoin11044 (by decide +kernel)

def xs11045 (h : LeafInputs) : List Row := (xs10041 h) ++ (xs11044 h)
theorem sourceJoin11045 : rows_10041.map toRect ++ rows_11044.map toRect = rows_11045.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts11045 (h : LeafInputs) : GroupFacts (xs11045 h) (rows_11045.map toRect) (22703098058095651624007 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs10041 h) (xs11044 h) _ _ (10950601182533671370787 : ℤ) (11752496875561980253220 : ℤ) (facts10041 h) (facts11044 h))
    sourceJoin11045 (by decide +kernel)

def xs11046 (h : LeafInputs) : List Row := (xs9497 h) ++ (xs11045 h)
theorem sourceJoin11046 : rows_9497.map toRect ++ rows_11045.map toRect = rows_11046.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts11046 (h : LeafInputs) : GroupFacts (xs11046 h) (rows_11046.map toRect) (75791966829833178282544 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs9497 h) (xs11045 h) _ _ (53088868771737526658537 : ℤ) (22703098058095651624007 : ℤ) (facts9497 h) (facts11045 h))
    sourceJoin11046 (by decide +kernel)

def xs11047 (h : LeafInputs) : List Row := (xs5863 h) ++ (xs11046 h)
theorem sourceJoin11047 : rows_5863.map toRect ++ rows_11046.map toRect = rows_11047.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts11047 (h : LeafInputs) : GroupFacts (xs11047 h) (rows_11047.map toRect) (125420693955554179193627 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs5863 h) (xs11046 h) _ _ (49628727125721000911083 : ℤ) (75791966829833178282544 : ℤ) (facts5863 h) (facts11046 h))
    sourceJoin11047 (by decide +kernel)

def xs11048 (h : LeafInputs) : List Row := (xs2485 h) ++ (xs11047 h)
theorem sourceJoin11048 : rows_2485.map toRect ++ rows_11047.map toRect = rows_11048.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts11048 (h : LeafInputs) : GroupFacts (xs11048 h) (rows_11048.map toRect) (141975602613436376288228 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs2485 h) (xs11047 h) _ _ (16554908657882197094601 : ℤ) (125420693955554179193627 : ℤ) (facts2485 h) (facts11047 h))
    sourceJoin11048 (by decide +kernel)

def xs11049 (h : LeafInputs) : List Row := h.xs229 ++ (xs11048 h)
theorem sourceJoin11049 : (rows_229.drop 18).map toRect ++ rows_11048.map toRect = (rows_11049.drop 18).map toRect := by
  rw [← List.map_append]
  exact congrArg (List.map toRect) (source_drop_left (rows_229.drop 18) rows_11048 rows_229 rows_11048 18 rfl rfl (by rw [length_229]; decide))
theorem facts11049 (h : LeafInputs) : GroupFacts (xs11049 h) ((rows_11049.drop 18).map toRect) (142515250516316979718111 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs229 (xs11048 h) _ _ (539647902880603429883 : ℤ) (141975602613436376288228 : ℤ) h.facts229 (facts11048 h))
    sourceJoin11049 (by decide +kernel)

def xs11305 (h : LeafInputs) : List Row := h.xs11302 ++ h.xs11304
theorem sourceJoin11305 : rows_11302.map toRect ++ rows_11304.map toRect = rows_11305.map toRect := by
  rw [← List.map_append]
  rfl
theorem facts11305 (h : LeafInputs) : GroupFacts (xs11305 h) (rows_11305.map toRect) (1913318916026695616650 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend h.xs11302 h.xs11304 _ _ (1878104841846162737137 : ℤ) (35214074180532879513 : ℤ) h.facts11302 h.facts11304)
    sourceJoin11305 (by decide +kernel)

def xs11306 (h : LeafInputs) : List Row := (xs11049 h) ++ (xs11305 h)
theorem sourceJoin11306 : (rows_11049.drop 18).map toRect ++ rows_11305.map toRect = (rows_11306.drop 18).map toRect := by
  rw [← List.map_append]
  exact congrArg (List.map toRect) (source_drop_left (rows_11049.drop 18) rows_11305 rows_11049 rows_11305 18 rfl rfl (by rw [length_11049]; decide))
theorem facts11306 (h : LeafInputs) : GroupFacts (xs11306 h) ((rows_11306.drop 18).map toRect) (144428569432343675334761 : ℤ) :=
  groupTransport _ _ _ _ _
    (groupAppend (xs11049 h) (xs11305 h) _ _ (142515250516316979718111 : ℤ) (1913318916026695616650 : ℤ) (facts11049 h) (facts11305 h))
    sourceJoin11306 (by decide +kernel)

theorem originalRemainder_identity : (144428569432343675334761 : ℤ) = originalRemainderUpper := by
  decide +kernel
theorem fullGroup (h : LeafInputs) : GroupFacts (xs11306 h) ((fixedRows.drop 18).map toRect) originalRemainderUpper :=
  groupTransport _ _ _ _ _ (facts11306 h) rfl originalRemainder_identity

theorem finalCompact (h : LeafInputs) : originalCompactThirdCorrection ≤ (11960259849166 : ℝ) / 100000000000000 :=
  compactOfGroup (xs11306 h) (fullGroup h)

theorem finalExact (h : LeafInputs) :
    4 / thirdPrefixTheta + originalFirstIntegral + actualExtendedThirdIdealFunctional ≤
      ((∑ i, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ) :=
  exactOfGroup (xs11306 h) (fullGroup h)

theorem finalReadable (h : LeafInputs) :
    4 / thirdPrefixTheta + originalFirstIntegral + actualExtendedThirdIdealFunctional <
      (680932614173843 : ℝ) / 10^14 :=
  readableOfGroup (xs11306 h) (fullGroup h)

theorem finalFinite (h : LeafInputs) :
    ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 / 384 ∧ ∃ m0 : ℕ,
      ∀ (e : ℝ), 0 ≤ e → e ≤ e0 → ∀ (m : ℕ), m0 ≤ m →
        (actualExtendedThirdFiniteFunctional e m ≤ originalCompactThirdCorrection +
          (319683857488126290909150567 / 2^111 : ℝ) + originalDensityReserve / 4) ∧
        (P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdFiniteFunctional e m ≤
          (∑ i, currentUpperEighteenPositive i) + originalDensityReserve / 4) :=
  finiteOfGroup (xs11306 h) (fullGroup h)
end F031V31FullTreeProbe
#print axioms F031V31FullTreeProbe.fullGroup
#print axioms F031V31FullTreeProbe.finalCompact
#print axioms F031V31FullTreeProbe.finalExact
#print axioms F031V31FullTreeProbe.finalReadable
#print axioms F031V31FullTreeProbe.finalFinite
