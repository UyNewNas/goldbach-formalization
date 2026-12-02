import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum
import ImbalancedChen.P2OriginalCompactQ80FinalLeaf1932451

/-!
Exact source log32 certificate for immutable F031 width IDs 1568 through 1695.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1568To1695

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1568_exact : logarithmicWidth 118200729600 126017863680 =
    ⟨77418877602778274059504,77418877602778274059571⟩ := by
  change logI (126017863680 / 118200729600 : ℚ) = _
  have hp := rationalPoint 8012 7515 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126017863680 / 118200729600 : ℚ) = 8012/7515 by norm_num,
    logI, hp]
  rfl

theorem w1569_exact : logarithmicWidth 118291660800 118473031680 =
    ⟨1852167908573528963678,1852167908573528963745⟩ := by
  change logI (118473031680 / 118291660800 : ℚ) = _
  have hp := rationalPoint 241034 240665 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118473031680 / 118291660800 : ℚ) = 241034/240665 by norm_num,
    logI, hp]
  rfl

theorem w1570_exact : logarithmicWidth 118445015040 118689300480 =
    ⟨2490766294976419730566,2490766294976419730631⟩ := by
  change logI (118689300480 / 118445015040 : ℚ) = _
  have hp := rationalPoint 241474 240977 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118689300480 / 118445015040 : ℚ) = 241474/240977 by norm_num,
    logI, hp]
  rfl

theorem w1571_exact : logarithmicWidth 118473031680 118654402560 =
    ⟨1849334584325915086800,1849334584325915086865⟩ := by
  change logI (118654402560 / 118473031680 : ℚ) = _
  have hp := rationalPoint 241403 241034 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118654402560 / 118473031680 : ℚ) = 241403/241034 by norm_num,
    logI, hp]
  rfl

theorem w1572_exact : logarithmicWidth 118473031680 118835773440 =
    ⟨3695844499630650397792,3695844499630650397857⟩ := by
  change logI (118835773440 / 118473031680 : ℚ) = _
  have hp := rationalPoint 120886 120517 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118835773440 / 118473031680 : ℚ) = 120886/120517 by norm_num,
    logI, hp]
  rfl

theorem w1573_exact : logarithmicWidth 118567157760 118689300480 =
    ⟨1244741677645908186254,1244741677645908186319⟩ := by
  change logI (118689300480 / 118567157760 : ℚ) = _
  have hp := rationalPoint 482948 482451 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118689300480 / 118567157760 : ℚ) = 482948/482451 by norm_num,
    logI, hp]
  rfl

theorem w1574_exact : logarithmicWidth 118654402560 118835773440 =
    ⟨1846509915304735310986,1846509915304735311053⟩ := by
  change logI (118835773440 / 118654402560 : ℚ) = _
  have hp := rationalPoint 241772 241403 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118835773440 / 118654402560 : ℚ) = 241772/241403 by norm_num,
    logI, hp]
  rfl

theorem w1575_exact : logarithmicWidth 118682419200 119785390080 =
    ⟨11183224165485971544144,11183224165485971544211⟩ := by
  change logI (119785390080 / 118682419200 : ℚ) = _
  have hp := rationalPoint 60926 60365 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119785390080 / 118682419200 : ℚ) = 60926/60365 by norm_num,
    logI, hp]
  rfl

theorem w1576_exact : logarithmicWidth 118689300480 118811443200 =
    ⟨1243461377140984583702,1243461377140984583767⟩ := by
  change logI (118811443200 / 118689300480 : ℚ) = _
  have hp := rationalPoint 483445 482948 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118811443200 / 118689300480 : ℚ) = 483445/482948 by norm_num,
    logI, hp]
  rfl

theorem w1577_exact : logarithmicWidth 118689300480 118933585920 =
    ⟨2485645084821370411760,2485645084821370411827⟩ := by
  change logI (118933585920 / 118689300480 : ℚ) = _
  have hp := rationalPoint 241971 241474 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118933585920 / 118689300480 : ℚ) = 241971/241474 by norm_num,
    logI, hp]
  rfl

theorem w1578_exact : logarithmicWidth 118689300480 119177871360 =
    ⟨4966189975501113393506,4966189975501113393573⟩ := by
  change logI (119177871360 / 118689300480 : ℚ) = _
  have hp := rationalPoint 121234 120737 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119177871360 / 118689300480 : ℚ) = 121234/120737 by norm_num,
    logI, hp]
  rfl

theorem w1579_exact : logarithmicWidth 118835773440 119017144320 =
    ⟨1843693861910544662464,1843693861910544662529⟩ := by
  change logI (119017144320 / 118835773440 : ℚ) = _
  have hp := rationalPoint 242141 241772 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119017144320 / 118835773440 : ℚ) = 242141/241772 by norm_num,
    logI, hp]
  rfl

theorem w1580_exact : logarithmicWidth 118835773440 119198515200 =
    ⟨3684580246695642527958,3684580246695642528025⟩ := by
  change logI (119198515200 / 118835773440 : ℚ) = _
  have hp := rationalPoint 121255 120886 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119198515200 / 118835773440 : ℚ) = 121255/120886 by norm_num,
    logI, hp]
  rfl

theorem w1581_exact : logarithmicWidth 118835773440 119561256960 =
    ⟨7357964694607626316842,7357964694607626316907⟩ := by
  change logI (119561256960 / 118835773440 : ℚ) = _
  have hp := rationalPoint 60812 60443 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119561256960 / 118835773440 : ℚ) = 60812/60443 by norm_num,
    logI, hp]
  rfl

theorem w1582_exact : logarithmicWidth 118933585920 119177871360 =
    ⟨2480544890679742981742,2480544890679742981809⟩ := by
  change logI (119177871360 / 118933585920 : ℚ) = _
  have hp := rationalPoint 242468 241971 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119177871360 / 118933585920 : ℚ) = 242468/241971 by norm_num,
    logI, hp]
  rfl

theorem w1583_exact : logarithmicWidth 119017144320 119198515200 =
    ⟨1840886384785097865488,1840886384785097865555⟩ := by
  change logI (119198515200 / 119017144320 : ℚ) = _
  have hp := rationalPoint 242510 242141 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119198515200 / 119017144320 : ℚ) = 242510/242141 by norm_num,
    logI, hp]
  rfl

theorem w1584_exact : logarithmicWidth 119055728640 119177871360 =
    ⟨1239636229517583637318,1239636229517583637383⟩ := by
  change logI (119177871360 / 119055728640 : ℚ) = _
  have hp := rationalPoint 484936 484439 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119177871360 / 119055728640 : ℚ) = 484936/484439 by norm_num,
    logI, hp]
  rfl

theorem w1585_exact : logarithmicWidth 119177871360 119300014080 =
    ⟨1238366404710998088840,1238366404710998088907⟩ := by
  change logI (119300014080 / 119177871360 : ℚ) = _
  have hp := rationalPoint 485433 484936 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119300014080 / 119177871360 : ℚ) = 485433/484936 by norm_num,
    logI, hp]
  rfl

theorem w1586_exact : logarithmicWidth 119177871360 119422156800 =
    ⟨2475465583450631890718,2475465583450631890783⟩ := by
  change logI (119422156800 / 119177871360 : ℚ) = _
  have hp := rationalPoint 242965 242468 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119422156800 / 119177871360 : ℚ) = 242965/242468 by norm_num,
    logI, hp]
  rfl

theorem w1587_exact : logarithmicWidth 119177871360 119666442240 =
    ⟨4945872618539021714138,4945872618539021714205⟩ := by
  change logI (119666442240 / 119177871360 : ℚ) = _
  have hp := rationalPoint 121731 121234 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119666442240 / 119177871360 : ℚ) = 121731/121234 by norm_num,
    logI, hp]
  rfl

theorem w1588_exact : logarithmicWidth 119177871360 120155013120 =
    ⟨9871593445124675554470,9871593445124675554537⟩ := by
  change logI (120155013120 / 119177871360 : ℚ) = _
  have hp := rationalPoint 61114 60617 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120155013120 / 119177871360 : ℚ) = 61114/60617 by norm_num,
    logI, hp]
  rfl

theorem w1589_exact : logarithmicWidth 119198515200 119379886080 =
    ⟨1838087444809515703920,1838087444809515703985⟩ := by
  change logI (119379886080 / 119198515200 : ℚ) = _
  have hp := rationalPoint 242879 242510 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119379886080 / 119198515200 : ℚ) = 242879/242510 by norm_num,
    logI, hp]
  rfl

theorem w1590_exact : logarithmicWidth 119198515200 119561256960 =
    ⟨3673384447911983788878,3673384447911983788945⟩ := by
  change logI (119561256960 / 119198515200 : ℚ) = _
  have hp := rationalPoint 121624 121255 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119561256960 / 119198515200 : ℚ) = 121624/121255 by norm_num,
    logI, hp]
  rfl

theorem w1591_exact : logarithmicWidth 119379886080 119561256960 =
    ⟨1835297003102468084954,1835297003102468085021⟩ := by
  change logI (119561256960 / 119379886080 : ℚ) = _
  have hp := rationalPoint 243248 242879 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119561256960 / 119379886080 : ℚ) = 243248/242879 by norm_num,
    logI, hp]
  rfl

theorem w1592_exact : logarithmicWidth 119422156800 119666442240 =
    ⟨2470407035088389823414,2470407035088389823481⟩ := by
  change logI (119666442240 / 119422156800 : ℚ) = _
  have hp := rationalPoint 243462 242965 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119666442240 / 119422156800 : ℚ) = 243462/242965 by norm_num,
    logI, hp]
  rfl

theorem w1593_exact : logarithmicWidth 119544299520 119666442240 =
    ⟨1234572491454944342564,1234572491454944342631⟩ := by
  change logI (119666442240 / 119544299520 : ℚ) = _
  have hp := rationalPoint 486924 486427 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119666442240 / 119544299520 : ℚ) = 486924/486427 by norm_num,
    logI, hp]
  rfl

theorem w1594_exact : logarithmicWidth 119561256960 119742627840 =
    ⟨1832515021018373627754,1832515021018373627819⟩ := by
  change logI (119742627840 / 119561256960 : ℚ) = _
  have hp := rationalPoint 243617 243248 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119742627840 / 119561256960 : ℚ) = 243617/243248 by norm_num,
    logI, hp]
  rfl

theorem w1595_exact : logarithmicWidth 119561256960 119923998720 =
    ⟨3662256481163989229704,3662256481163989229771⟩ := by
  change logI (119923998720 / 119561256960 : ℚ) = _
  have hp := rationalPoint 121993 121624 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119923998720 / 119561256960 : ℚ) = 121993/121624 by norm_num,
    logI, hp]
  rfl

theorem w1596_exact : logarithmicWidth 119561256960 120286740480 =
    ⟨7313452213015637146166,7313452213015637146231⟩ := by
  change logI (120286740480 / 119561256960 : ℚ) = _
  have hp := rationalPoint 61181 60812 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120286740480 / 119561256960 : ℚ) = 61181/60812 by norm_num,
    logI, hp]
  rfl

theorem w1597_exact : logarithmicWidth 119561256960 121012224000 =
    ⟨14582927269828479884954,14582927269828479885019⟩ := by
  change logI (121012224000 / 119561256960 : ℚ) = _
  have hp := rationalPoint 30775 30406 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121012224000 / 119561256960 : ℚ) = 30775/30406 by norm_num,
    logI, hp]
  rfl

theorem w1598_exact : logarithmicWidth 119666442240 119788584960 =
    ⟨1233313014299032049860,1233313014299032049927⟩ := by
  change logI (119788584960 / 119666442240 : ℚ) = _
  have hp := rationalPoint 487421 486924 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119788584960 / 119666442240 : ℚ) = 487421/486924 by norm_num,
    logI, hp]
  rfl

theorem w1599_exact : logarithmicWidth 119666442240 119910727680 =
    ⟨2465369118591867710504,2465369118591867710571⟩ := by
  change logI (119910727680 / 119666442240 : ℚ) = _
  have hp := rationalPoint 243959 243462 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119910727680 / 119666442240 : ℚ) = 243959/243462 by norm_num,
    logI, hp]
  rfl

theorem w1600_exact : logarithmicWidth 119666442240 120155013120 =
    ⟨4925720826585653840326,4925720826585653840391⟩ := by
  change logI (120155013120 / 119666442240 : ℚ) = _
  have hp := rationalPoint 122228 121731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120155013120 / 119666442240 : ℚ) = 122228/121731 by norm_num,
    logI, hp]
  rfl

theorem w1601_exact : logarithmicWidth 119742627840 119923998720 =
    ⟨1829741460145615601948,1829741460145615602013⟩ := by
  change logI (119923998720 / 119742627840 : ℚ) = _
  have hp := rationalPoint 243986 243617 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119923998720 / 119742627840 : ℚ) = 243986/243617 by norm_num,
    logI, hp]
  rfl

theorem w1602_exact : logarithmicWidth 119785390080 120888360960 =
    ⟨11080720722090621386958,11080720722090621387025⟩ := by
  change logI (120888360960 / 119785390080 : ℚ) = _
  have hp := rationalPoint 61487 60926 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120888360960 / 119785390080 : ℚ) = 61487/60926 by norm_num,
    logI, hp]
  rfl

theorem w1603_exact : logarithmicWidth 119785390080 121991331840 =
    ⟨22060800003573876059988,22060800003573876060053⟩ := by
  change logI (121991331840 / 119785390080 : ℚ) = _
  have hp := rationalPoint 31024 30463 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121991331840 / 119785390080 : ℚ) = 31024/30463 by norm_num,
    logI, hp]
  rfl

theorem w1604_exact : logarithmicWidth 119910727680 120155013120 =
    ⟨2460351707993786129818,2460351707993786129883⟩ := by
  change logI (120155013120 / 119910727680 : ℚ) = _
  have hp := rationalPoint 244456 243959 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120155013120 / 119910727680 : ℚ) = 244456/243959 by norm_num,
    logI, hp]
  rfl

theorem w1605_exact : logarithmicWidth 119923998720 120105369600 =
    ⟨1826976282304774042974,1826976282304774043039⟩ := by
  change logI (120105369600 / 119923998720 : ℚ) = _
  have hp := rationalPoint 244355 243986 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120105369600 / 119923998720 : ℚ) = 244355/243986 by norm_num,
    logI, hp]
  rfl

theorem w1606_exact : logarithmicWidth 119923998720 120286740480 =
    ⟨3651195731851647916456,3651195731851647916523⟩ := by
  change logI (120286740480 / 119923998720 : ℚ) = _
  have hp := rationalPoint 122362 121993 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120286740480 / 119923998720 : ℚ) = 122362/121993 by norm_num,
    logI, hp]
  rfl

theorem w1607_exact : logarithmicWidth 119978065920 157286400000 =
    ⟨327328035917325862550272,327328035917325862550337⟩ := by
  change logI (157286400000 / 119978065920 : ℚ) = _
  have hp := rationalPoint 2500 1907 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 119978065920 : ℚ) = 2500/1907 by norm_num,
    logI, hp]
  rfl

theorem w1608_exact : logarithmicWidth 120032870400 120155013120 =
    ⟨1229549954398242544604,1229549954398242544669⟩ := by
  change logI (120155013120 / 120032870400 : ℚ) = _
  have hp := rationalPoint 488912 488415 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120155013120 / 120032870400 : ℚ) = 488912/488415 by norm_num,
    logI, hp]
  rfl

theorem w1609_exact : logarithmicWidth 120105369600 120286740480 =
    ⟨1824219449546873873480,1824219449546873873547⟩ := by
  change logI (120286740480 / 120105369600 : ℚ) = _
  have hp := rationalPoint 244724 244355 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120286740480 / 120105369600 : ℚ) = 244724/244355 by norm_num,
    logI, hp]
  rfl

theorem w1610_exact : logarithmicWidth 120155013120 120277155840 =
    ⟨1228300698923755522906,1228300698923755522971⟩ := by
  change logI (120277155840 / 120155013120 : ℚ) = _
  have hp := rationalPoint 489409 488912 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120277155840 / 120155013120 : ℚ) = 489409/488912 by norm_num,
    logI, hp]
  rfl

theorem w1611_exact : logarithmicWidth 120155013120 120399298560 =
    ⟨2455354678350236229264,2455354678350236229329⟩ := by
  change logI (120399298560 / 120155013120 : ℚ) = _
  have hp := rationalPoint 244953 244456 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120399298560 / 120155013120 : ℚ) = 244953/244456 by norm_num,
    logI, hp]
  rfl

theorem w1612_exact : logarithmicWidth 120155013120 120643584000 =
    ⟨4905732584080544563136,4905732584080544563203⟩ := by
  change logI (120643584000 / 120155013120 : ℚ) = _
  have hp := rationalPoint 122725 122228 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120643584000 / 120155013120 : ℚ) = 122725/122228 by norm_num,
    logI, hp]
  rfl

theorem w1613_exact : logarithmicWidth 120155013120 121132154880 =
    ⟨9791638492127717732266,9791638492127717732333⟩ := by
  change logI (121132154880 / 120155013120 : ℚ) = _
  have hp := rationalPoint 61611 61114 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121132154880 / 120155013120 : ℚ) = 61611/61114 by norm_num,
    logI, hp]
  rfl

theorem w1614_exact : logarithmicWidth 120155013120 122109296640 =
    ⟨19504606822055150730504,19504606822055150730571⟩ := by
  change logI (122109296640 / 120155013120 : ℚ) = _
  have hp := rationalPoint 31054 30557 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122109296640 / 120155013120 : ℚ) = 31054/30557 by norm_num,
    logI, hp]
  rfl

theorem w1615_exact : logarithmicWidth 120286740480 120468111360 =
    ⟨1821470924151648861888,1821470924151648861955⟩ := by
  change logI (120468111360 / 120286740480 : ℚ) = _
  have hp := rationalPoint 245093 244724 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120468111360 / 120286740480 : ℚ) = 245093/244724 by norm_num,
    logI, hp]
  rfl

theorem w1616_exact : logarithmicWidth 120286740480 120649482240 =
    ⟨3640201592777470113288,3640201592777470113353⟩ := by
  change logI (120649482240 / 120286740480 : ℚ) = _
  have hp := rationalPoint 122731 122362 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120649482240 / 120286740480 : ℚ) = 122731/122362 by norm_num,
    logI, hp]
  rfl

theorem w1617_exact : logarithmicWidth 120286740480 121012224000 =
    ⟨7269475056812842738784,7269475056812842738849⟩ := by
  change logI (121012224000 / 120286740480 : ℚ) = _
  have hp := rationalPoint 61550 61181 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121012224000 / 120286740480 : ℚ) = 61550/61181 by norm_num,
    logI, hp]
  rfl

theorem w1618_exact : logarithmicWidth 120399298560 120643584000 =
    ⟨2450377905730308333870,2450377905730308333935⟩ := by
  change logI (120643584000 / 120399298560 : ℚ) = _
  have hp := rationalPoint 245450 244953 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120643584000 / 120399298560 : ℚ) = 245450/244953 by norm_num,
    logI, hp]
  rfl

theorem w1619_exact : logarithmicWidth 120468111360 120649482240 =
    ⟨1818730668625821251392,1818730668625821251457⟩ := by
  change logI (120649482240 / 120468111360 : ℚ) = _
  have hp := rationalPoint 245462 245093 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120649482240 / 120468111360 : ℚ) = 245462/245093 by norm_num,
    logI, hp]
  rfl

theorem w1620_exact : logarithmicWidth 120521441280 120643584000 =
    ⟨1224568117538076931494,1224568117538076931561⟩ := by
  change logI (120643584000 / 120521441280 : ℚ) = _
  have hp := rationalPoint 490900 490403 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120643584000 / 120521441280 : ℚ) = 490900/490403 by norm_num,
    logI, hp]
  rfl

theorem w1621_exact : logarithmicWidth 120643584000 120765726720 =
    ⟨1223328959812184485306,1223328959812184485373⟩ := by
  change logI (120765726720 / 120643584000 : ℚ) = _
  have hp := rationalPoint 491397 490900 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120765726720 / 120643584000 : ℚ) = 491397/490900 by norm_num,
    logI, hp]
  rfl

theorem w1622_exact : logarithmicWidth 120643584000 120887869440 =
    ⟨2445421267205846428890,2445421267205846428955⟩ := by
  change logI (120887869440 / 120643584000 : ℚ) = _
  have hp := rationalPoint 245947 245450 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120887869440 / 120643584000 : ℚ) = 245947/245450 by norm_num,
    logI, hp]
  rfl

theorem w1623_exact : logarithmicWidth 120643584000 121132154880 =
    ⟨4885905908047173169124,4885905908047173169191⟩ := by
  change logI (121132154880 / 120643584000 : ℚ) = _
  have hp := rationalPoint 123222 122725 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121132154880 / 120643584000 : ℚ) = 123222/122725 by norm_num,
    logI, hp]
  rfl

theorem w1624_exact : logarithmicWidth 120649482240 120830853120 =
    ⟨1815998645701396894578,1815998645701396894643⟩ := by
  change logI (120830853120 / 120649482240 : ℚ) = _
  have hp := rationalPoint 245831 245462 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120830853120 / 120649482240 : ℚ) = 245831/245462 by norm_num,
    logI, hp]
  rfl

theorem w1625_exact : logarithmicWidth 120649482240 121012224000 =
    ⟨3629273464035372625494,3629273464035372625561⟩ := by
  change logI (121012224000 / 120649482240 : ℚ) = _
  have hp := rationalPoint 123100 122731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121012224000 / 120649482240 : ℚ) = 123100/122731 by norm_num,
    logI, hp]
  rfl

theorem w1626_exact : logarithmicWidth 120830853120 121012224000 =
    ⟨1813274818333975730916,1813274818333975730981⟩ := by
  change logI (121012224000 / 120830853120 : ℚ) = _
  have hp := rationalPoint 246200 245831 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121012224000 / 120830853120 : ℚ) = 246200/245831 by norm_num,
    logI, hp]
  rfl

theorem w1627_exact : logarithmicWidth 120887869440 121132154880 =
    ⟨2440484640841326740230,2440484640841326740295⟩ := by
  change logI (121132154880 / 120887869440 : ℚ) = _
  have hp := rationalPoint 246444 245947 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121132154880 / 120887869440 : ℚ) = 246444/245947 by norm_num,
    logI, hp]
  rfl

theorem w1628_exact : logarithmicWidth 120888360960 121991331840 =
    ⟨10980079281483254673020,10980079281483254673087⟩ := by
  change logI (121991331840 / 120888360960 : ℚ) = _
  have hp := rationalPoint 62048 61487 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121991331840 / 120888360960 : ℚ) = 62048/61487 by norm_num,
    logI, hp]
  rfl

theorem w1629_exact : logarithmicWidth 121010012160 121132154880 =
    ⟨1219626488148925096424,1219626488148925096489⟩ := by
  change logI (121132154880 / 121010012160 : ℚ) = _
  have hp := rationalPoint 492888 492391 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121132154880 / 121010012160 : ℚ) = 492888/492391 by norm_num,
    logI, hp]
  rfl

theorem w1630_exact : logarithmicWidth 121012224000 121193594880 =
    ⟨1810559149701077446210,1810559149701077446277⟩ := by
  change logI (121193594880 / 121012224000 : ℚ) = _
  have hp := rationalPoint 246569 246200 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121193594880 / 121012224000 : ℚ) = 246569/246200 by norm_num,
    logI, hp]
  rfl

theorem w1631_exact : logarithmicWidth 121012224000 121374965760 =
    ⟨3618410752901559601386,3618410752901559601451⟩ := by
  change logI (121374965760 / 121012224000 : ℚ) = _
  have hp := rationalPoint 123469 123100 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121374965760 / 121012224000 : ℚ) = 123469/123100 by norm_num,
    logI, hp]
  rfl

theorem w1632_exact : logarithmicWidth 121012224000 121737707520 =
    ⟨7226023626628916710974,7226023626628916711041⟩ := by
  change logI (121737707520 / 121012224000 : ℚ) = _
  have hp := rationalPoint 61919 61550 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121737707520 / 121012224000 : ℚ) = 61919/61550 by norm_num,
    logI, hp]
  rfl

theorem w1633_exact : logarithmicWidth 121012224000 122463191040 =
    ⟨14409112177871934437912,14409112177871934437979⟩ := by
  change logI (122463191040 / 121012224000 : ℚ) = _
  have hp := rationalPoint 31144 30775 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122463191040 / 121012224000 : ℚ) = 31144/30775 by norm_num,
    logI, hp]
  rfl

theorem w1634_exact : logarithmicWidth 121132154880 121254297600 =
    ⟨1218397306234228639050,1218397306234228639117⟩ := by
  change logI (121254297600 / 121132154880 : ℚ) = _
  have hp := rationalPoint 493385 492888 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121254297600 / 121132154880 : ℚ) = 493385/492888 by norm_num,
    logI, hp]
  rfl

theorem w1635_exact : logarithmicWidth 121132154880 121376440320 =
    ⟨2435567905683858662142,2435567905683858662207⟩ := by
  change logI (121376440320 / 121132154880 : ℚ) = _
  have hp := rationalPoint 246941 246444 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121376440320 / 121132154880 : ℚ) = 246941/246444 by norm_num,
    logI, hp]
  rfl

theorem w1636_exact : logarithmicWidth 121132154880 121620725760 =
    ⟨4866238847437164972320,4866238847437164972387⟩ := by
  change logI (121620725760 / 121132154880 : ℚ) = _
  have hp := rationalPoint 123719 123222 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121620725760 / 121132154880 : ℚ) = 123719/123222 by norm_num,
    logI, hp]
  rfl

theorem w1637_exact : logarithmicWidth 121132154880 122109296640 =
    ⟨9712968329927432998234,9712968329927432998299⟩ := by
  change logI (122109296640 / 121132154880 : ℚ) = _
  have hp := rationalPoint 62108 61611 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122109296640 / 121132154880 : ℚ) = 62108/61611 by norm_num,
    logI, hp]
  rfl

theorem w1638_exact : logarithmicWidth 121193594880 121374965760 =
    ⟨1807851603200482155170,1807851603200482155235⟩ := by
  change logI (121374965760 / 121193594880 : ℚ) = _
  have hp := rationalPoint 246938 246569 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121374965760 / 121193594880 : ℚ) = 246938/246569 by norm_num,
    logI, hp]
  rfl

theorem w1639_exact : logarithmicWidth 121374965760 121556336640 =
    ⟨1805152142448585949948,1805152142448585950013⟩ := by
  change logI (121556336640 / 121374965760 : ℚ) = _
  have hp := rationalPoint 247307 246938 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121556336640 / 121374965760 : ℚ) = 247307/246938 by norm_num,
    logI, hp]
  rfl

theorem w1640_exact : logarithmicWidth 121374965760 121737707520 =
    ⟨3607612873727357109586,3607612873727357109651⟩ := by
  change logI (121737707520 / 121374965760 : ℚ) = _
  have hp := rationalPoint 123838 123469 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121737707520 / 121374965760 : ℚ) = 123838/123469 by norm_num,
    logI, hp]
  rfl

theorem w1641_exact : logarithmicWidth 121376440320 121620725760 =
    ⟨2430670941753306310174,2430670941753306310241⟩ := by
  change logI (121620725760 / 121376440320 : ℚ) = _
  have hp := rationalPoint 247438 246941 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121620725760 / 121376440320 : ℚ) = 247438/246941 by norm_num,
    logI, hp]
  rfl

theorem w1642_exact : logarithmicWidth 121498583040 121620725760 =
    ⟨1214724581426690383986,1214724581426690384051⟩ := by
  change logI (121620725760 / 121498583040 : ℚ) = _
  have hp := rationalPoint 494876 494379 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121620725760 / 121498583040 : ℚ) = 494876/494379 by norm_num,
    logI, hp]
  rfl

theorem w1643_exact : logarithmicWidth 121556336640 121737707520 =
    ⟨1802460731278771159634,1802460731278771159701⟩ := by
  change logI (121737707520 / 121556336640 : ℚ) = _
  have hp := rationalPoint 247676 247307 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121737707520 / 121556336640 : ℚ) = 247676/247307 by norm_num,
    logI, hp]
  rfl

theorem w1644_exact : logarithmicWidth 121620725760 121742868480 =
    ⟨1213505255341224134736,1213505255341224134803⟩ := by
  change logI (121742868480 / 121620725760 : ℚ) = _
  have hp := rationalPoint 495373 494876 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121742868480 / 121620725760 : ℚ) = 495373/494876 by norm_num,
    logI, hp]
  rfl

theorem w1645_exact : logarithmicWidth 121620725760 121865011200 =
    ⟨2425793630032529005120,2425793630032529005187⟩ := by
  change logI (121865011200 / 121620725760 : ℚ) = _
  have hp := rationalPoint 247935 247438 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121865011200 / 121620725760 : ℚ) = 247935/247438 by norm_num,
    logI, hp]
  rfl

theorem w1646_exact : logarithmicWidth 121620725760 122109296640 =
    ⟨4846729482490268025910,4846729482490268025977⟩ := by
  change logI (122109296640 / 121620725760 : ℚ) = _
  have hp := rationalPoint 124216 123719 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122109296640 / 121620725760 : ℚ) = 124216/123719 by norm_num,
    logI, hp]
  rfl

theorem w1647_exact : logarithmicWidth 121737707520 121919078400 =
    ⟨1799777333739791167308,1799777333739791167373⟩ := by
  change logI (121919078400 / 121737707520 : ℚ) = _
  have hp := rationalPoint 248045 247676 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121919078400 / 121737707520 : ℚ) = 248045/247676 by norm_num,
    logI, hp]
  rfl

theorem w1648_exact : logarithmicWidth 121737707520 122100449280 =
    ⟨3596879247833960800506,3596879247833960800573⟩ := by
  change logI (122100449280 / 121737707520 : ℚ) = _
  have hp := rationalPoint 124207 123838 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122100449280 / 121737707520 : ℚ) = 124207/123838 by norm_num,
    logI, hp]
  rfl

theorem w1649_exact : logarithmicWidth 121737707520 122463191040 =
    ⟨7183088551243017726932,7183088551243017726997⟩ := by
  change logI (122463191040 / 121737707520 : ℚ) = _
  have hp := rationalPoint 62288 61919 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122463191040 / 121737707520 : ℚ) = 62288/61919 by norm_num,
    logI, hp]
  rfl

theorem w1650_exact : logarithmicWidth 121865011200 122109296640 =
    ⟨2420935852457739020788,2420935852457739020853⟩ := by
  change logI (122109296640 / 121865011200 : ℚ) = _
  have hp := rationalPoint 248432 247935 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122109296640 / 121865011200 : ℚ) = 248432/247935 by norm_num,
    logI, hp]
  rfl

theorem w1651_exact : logarithmicWidth 121919078400 122100449280 =
    ⟨1797101914094169633192,1797101914094169633259⟩ := by
  change logI (122100449280 / 121919078400 : ℚ) = _
  have hp := rationalPoint 248414 248045 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122100449280 / 121919078400 : ℚ) = 248414/248045 by norm_num,
    logI, hp]
  rfl

theorem w1652_exact : logarithmicWidth 121987153920 122109296640 =
    ⟨1209861920330150633116,1209861920330150633183⟩ := by
  change logI (122109296640 / 121987153920 : ℚ) = _
  have hp := rationalPoint 496864 496367 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122109296640 / 121987153920 : ℚ) = 496864/496367 by norm_num,
    logI, hp]
  rfl

theorem w1653_exact : logarithmicWidth 121991331840 123094302720 =
    ⟨10881249564313567713502,10881249564313567713569⟩ := by
  change logI (123094302720 / 121991331840 : ℚ) = _
  have hp := rationalPoint 62609 62048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123094302720 / 121991331840 : ℚ) = 62609/62048 by norm_num,
    logI, hp]
  rfl

theorem w1654_exact : logarithmicWidth 121991331840 124197273600 =
    ⟨21665432649654677236028,21665432649654677236093⟩ := by
  change logI (124197273600 / 121991331840 : ℚ) = _
  have hp := rationalPoint 31585 31024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124197273600 / 121991331840 : ℚ) = 31585/31024 by norm_num,
    logI, hp]
  rfl

theorem w1655_exact : logarithmicWidth 121991331840 126403215360 =
    ⟨42949420123619944053710,42949420123619944053775⟩ := by
  change logI (126403215360 / 121991331840 : ℚ) = _
  have hp := rationalPoint 16073 15512 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126403215360 / 121991331840 : ℚ) = 16073/15512 by norm_num,
    logI, hp]
  rfl

theorem w1656_exact : logarithmicWidth 121991331840 130815098880 =
    ⟨84425184108952038942786,84425184108952038942851⟩ := by
  change logI (130815098880 / 121991331840 : ℚ) = _
  have hp := rationalPoint 8317 7756 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130815098880 / 121991331840 : ℚ) = 8317/7756 by norm_num,
    logI, hp]
  rfl

theorem w1657_exact : logarithmicWidth 121991331840 139638865920 =
    ⟨163337446479110658874968,163337446479110658875033⟩ := by
  change logI (139638865920 / 121991331840 : ℚ) = _
  have hp := rationalPoint 4439 3878 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139638865920 / 121991331840 : ℚ) = 4439/3878 by norm_num,
    logI, hp]
  rfl

theorem w1658_exact : logarithmicWidth 121991331840 157286400000 =
    ⟨307210241339341917262150,307210241339341917262215⟩ := by
  change logI (157286400000 / 121991331840 : ℚ) = _
  have hp := rationalPoint 2500 1939 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 121991331840 : ℚ) = 2500/1939 by norm_num,
    logI, hp]
  rfl

theorem w1659_exact : logarithmicWidth 122100449280 122281820160 =
    ⟨1794434436816613974234,1794434436816613974301⟩ := by
  change logI (122281820160 / 122100449280 : ℚ) = _
  have hp := rationalPoint 248783 248414 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122281820160 / 122100449280 : ℚ) = 248783/248414 by norm_num,
    logI, hp]
  rfl

theorem w1660_exact : logarithmicWidth 122100449280 122463191040 =
    ⟨3586209303409056926420,3586209303409056926485⟩ := by
  change logI (122463191040 / 122100449280 : ℚ) = _
  have hp := rationalPoint 124576 124207 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122463191040 / 122100449280 : ℚ) = 124576/124207 by norm_num,
    logI, hp]
  rfl

theorem w1661_exact : logarithmicWidth 122109296640 122231439360 =
    ⟨1208652332008340635494,1208652332008340635559⟩ := by
  change logI (122231439360 / 122109296640 : ℚ) = _
  have hp := rationalPoint 497361 496864 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122231439360 / 122109296640 : ℚ) = 497361/496864 by norm_num,
    logI, hp]
  rfl

theorem w1662_exact : logarithmicWidth 122109296640 122353582080 =
    ⟨2416097491908974955066,2416097491908974955133⟩ := by
  change logI (122353582080 / 122109296640 : ℚ) = _
  have hp := rationalPoint 248929 248432 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122353582080 / 122109296640 : ℚ) = 248929/248432 by norm_num,
    logI, hp]
  rfl

theorem w1663_exact : logarithmicWidth 122109296640 122597867520 =
    ⟨4827375924109664065082,4827375924109664065149⟩ := by
  change logI (122597867520 / 122109296640 : ℚ) = _
  have hp := rationalPoint 124713 124216 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122597867520 / 122109296640 : ℚ) = 124713/124216 by norm_num,
    logI, hp]
  rfl

theorem w1664_exact : logarithmicWidth 122109296640 123086438400 =
    ⟨9635552237361850827742,9635552237361850827809⟩ := by
  change logI (123086438400 / 122109296640 : ℚ) = _
  have hp := rationalPoint 62605 62108 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123086438400 / 122109296640 : ℚ) = 62605/62108 by norm_num,
    logI, hp]
  rfl

theorem w1665_exact : logarithmicWidth 122109296640 124063580160 =
    ⟨19194912702339457914538,19194912702339457914603⟩ := by
  change logI (124063580160 / 122109296640 : ℚ) = _
  have hp := rationalPoint 31551 31054 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124063580160 / 122109296640 : ℚ) = 31551/31054 by norm_num,
    logI, hp]
  rfl

theorem w1666_exact : logarithmicWidth 122109296640 126017863680 =
    ⟨38089812413808966650784,38089812413808966650849⟩ := by
  change logI (126017863680 / 122109296640 : ℚ) = _
  have hp := rationalPoint 16024 15527 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126017863680 / 122109296640 : ℚ) = 16024/15527 by norm_num,
    logI, hp]
  rfl

theorem w1667_exact : logarithmicWidth 122281820160 122463191040 =
    ⟨1791774866592442952184,1791774866592442952249⟩ := by
  change logI (122463191040 / 122281820160 : ℚ) = _
  have hp := rationalPoint 249152 248783 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122463191040 / 122281820160 : ℚ) = 249152/248783 by norm_num,
    logI, hp]
  rfl

theorem w1668_exact : logarithmicWidth 122353582080 122597867520 =
    ⟨2411278432200689110010,2411278432200689110077⟩ := by
  change logI (122597867520 / 122353582080 : ℚ) = _
  have hp := rationalPoint 249426 248929 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122597867520 / 122353582080 : ℚ) = 249426/248929 by norm_num,
    logI, hp]
  rfl

theorem w1669_exact : logarithmicWidth 122463191040 122644561920 =
    ⟨1789123168316028224044,1789123168316028224109⟩ := by
  change logI (122644561920 / 122463191040 : ℚ) = _
  have hp := rationalPoint 249521 249152 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122644561920 / 122463191040 : ℚ) = 249521/249152 by norm_num,
    logI, hp]
  rfl

theorem w1670_exact : logarithmicWidth 122463191040 122825932800 =
    ⟨3575602475405277934486,3575602475405277934551⟩ := by
  change logI (122825932800 / 122463191040 : ℚ) = _
  have hp := rationalPoint 124945 124576 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122825932800 / 122463191040 : ℚ) = 124945/124576 by norm_num,
    logI, hp]
  rfl

theorem w1671_exact : logarithmicWidth 122463191040 123188674560 =
    ⟨7140660680845732696622,7140660680845732696687⟩ := by
  change logI (123188674560 / 122463191040 : ℚ) = _
  have hp := rationalPoint 62657 62288 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123188674560 / 122463191040 : ℚ) = 62657/62288 by norm_num,
    logI, hp]
  rfl

theorem w1672_exact : logarithmicWidth 122463191040 123914158080 =
    ⟨14239391761384149346566,14239391761384149346633⟩ := by
  change logI (123914158080 / 122463191040 : ℚ) = _
  have hp := rationalPoint 31513 31144 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123914158080 / 122463191040 : ℚ) = 31513/31144 by norm_num,
    logI, hp]
  rfl

theorem w1673_exact : logarithmicWidth 122475724800 122597867520 =
    ⟨1205038035426199914894,1205038035426199914961⟩ := by
  change logI (122597867520 / 122475724800 : ℚ) = _
  have hp := rationalPoint 498852 498355 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122597867520 / 122475724800 : ℚ) = 498852/498355 by norm_num,
    logI, hp]
  rfl

theorem w1674_exact : logarithmicWidth 122597867520 122720010240 =
    ⟨1203838068680754695734,1203838068680754695801⟩ := by
  change logI (122720010240 / 122597867520 : ℚ) = _
  have hp := rationalPoint 499349 498852 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122720010240 / 122597867520 : ℚ) = 499349/498852 by norm_num,
    logI, hp]
  rfl

theorem w1675_exact : logarithmicWidth 122597867520 122842152960 =
    ⟨2406478558072447292248,2406478558072447292315⟩ := by
  change logI (122842152960 / 122597867520 : ℚ) = _
  have hp := rationalPoint 249923 249426 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122842152960 / 122597867520 : ℚ) = 249923/249426 by norm_num,
    logI, hp]
  rfl

theorem w1676_exact : logarithmicWidth 122597867520 123086438400 =
    ⟨4808176313252186762654,4808176313252186762721⟩ := by
  change logI (123086438400 / 122597867520 : ℚ) = _
  have hp := rationalPoint 125210 124713 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123086438400 / 122597867520 : ℚ) = 125210/124713 by norm_num,
    logI, hp]
  rfl

theorem w1677_exact : logarithmicWidth 122644561920 122825932800 =
    ⟨1786479307089249710436,1786479307089249710501⟩ := by
  change logI (122825932800 / 122644561920 : ℚ) = _
  have hp := rationalPoint 249890 249521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122825932800 / 122644561920 : ℚ) = 249890/249521 by norm_num,
    logI, hp]
  rfl

theorem w1678_exact : logarithmicWidth 122825932800 123007303680 =
    ⟨1783843248219964639170,1783843248219964639237⟩ := by
  change logI (123007303680 / 122825932800 : ℚ) = _
  have hp := rationalPoint 250259 249890 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123007303680 / 122825932800 : ℚ) = 250259/249890 by norm_num,
    logI, hp]
  rfl

theorem w1679_exact : logarithmicWidth 122825932800 123188674560 =
    ⟨3565058205440454762132,3565058205440454762197⟩ := by
  exact P2OriginalCompactQ80FinalLeaf1932451.logY_exact

theorem w1680_exact : logarithmicWidth 122842152960 123086438400 =
    ⟨2401697755179739470402,2401697755179739470469⟩ := by
  change logI (123086438400 / 122842152960 : ℚ) = _
  have hp := rationalPoint 250420 249923 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123086438400 / 122842152960 : ℚ) = 250420/249923 by norm_num,
    logI, hp]
  rfl

theorem w1681_exact : logarithmicWidth 122964295680 123086438400 =
    ⟨1200252464738777823178,1200252464738777823243⟩ := by
  change logI (123086438400 / 122964295680 : ℚ) = _
  have hp := rationalPoint 500840 500343 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123086438400 / 122964295680 : ℚ) = 500840/500343 by norm_num,
    logI, hp]
  rfl

theorem w1682_exact : logarithmicWidth 123007303680 123188674560 =
    ⟨1781214957220490122956,1781214957220490123021⟩ := by
  change logI (123188674560 / 123007303680 : ℚ) = _
  have hp := rationalPoint 250628 250259 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123188674560 / 123007303680 : ℚ) = 250628/250259 by norm_num,
    logI, hp]
  rfl

theorem w1683_exact : logarithmicWidth 123086438400 123208581120 =
    ⟨1199062005223484858404,1199062005223484858469⟩ := by
  change logI (123208581120 / 123086438400 : ℚ) = _
  have hp := rationalPoint 501337 500840 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123208581120 / 123086438400 : ℚ) = 501337/500840 by norm_num,
    logI, hp]
  rfl

theorem w1684_exact : logarithmicWidth 123086438400 123330723840 =
    ⟨2396935910084899750930,2396935910084899750995⟩ := by
  change logI (123330723840 / 123086438400 : ℚ) = _
  have hp := rationalPoint 250917 250420 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123330723840 / 123086438400 : ℚ) = 250917/250420 by norm_num,
    logI, hp]
  rfl

theorem w1685_exact : logarithmicWidth 123086438400 123575009280 =
    ⟨4789128820333033909058,4789128820333033909123⟩ := by
  change logI (123575009280 / 123086438400 : ℚ) = _
  have hp := rationalPoint 125707 125210 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123575009280 / 123086438400 : ℚ) = 125707/125210 by norm_num,
    logI, hp]
  rfl

theorem w1686_exact : logarithmicWidth 123086438400 124063580160 =
    ⟨9559360464977607086790,9559360464977607086855⟩ := by
  change logI (124063580160 / 123086438400 : ℚ) = _
  have hp := rationalPoint 63102 62605 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124063580160 / 123086438400 : ℚ) = 63102/62605 by norm_num,
    logI, hp]
  rfl

theorem w1687_exact : logarithmicWidth 123094302720 124197273600 =
    ⟨10784183085341109522520,10784183085341109522585⟩ := by
  change logI (124197273600 / 123094302720 : ℚ) = _
  have hp := rationalPoint 63170 62609 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124197273600 / 123094302720 : ℚ) = 63170/62609 by norm_num,
    logI, hp]
  rfl

theorem w1688_exact : logarithmicWidth 123188674560 123370045440 =
    ⟨1778594399806099131908,1778594399806099131975⟩ := by
  change logI (123370045440 / 123188674560 : ℚ) = _
  have hp := rationalPoint 250997 250628 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123370045440 / 123188674560 : ℚ) = 250997/250628 by norm_num,
    logI, hp]
  rfl

theorem w1689_exact : logarithmicWidth 123188674560 123551416320 =
    ⟨3554575941699628854996,3554575941699628855061⟩ := by
  change logI (123551416320 / 123188674560 : ℚ) = _
  have hp := rationalPoint 125683 125314 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123551416320 / 123188674560 : ℚ) = 125683/125314 by norm_num,
    logI, hp]
  rfl

theorem w1690_exact : logarithmicWidth 123188674560 123914158080 =
    ⟨7098731080538416649940,7098731080538416650007⟩ := by
  change logI (123914158080 / 123188674560 : ℚ) = _
  have hp := rationalPoint 63026 62657 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123914158080 / 123188674560 : ℚ) = 63026/62657 by norm_num,
    logI, hp]
  rfl

theorem w1691_exact : logarithmicWidth 123330723840 123575009280 =
    ⟨2392192910248134158128,2392192910248134158193⟩ := by
  change logI (123575009280 / 123330723840 : ℚ) = _
  have hp := rationalPoint 251414 250917 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123575009280 / 123330723840 : ℚ) = 251414/250917 by norm_num,
    logI, hp]
  rfl

theorem w1692_exact : logarithmicWidth 123370045440 123551416320 =
    ⟨1775981541893529723082,1775981541893529723149⟩ := by
  change logI (123551416320 / 123370045440 : ℚ) = _
  have hp := rationalPoint 251366 250997 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123551416320 / 123370045440 : ℚ) = 251366/250997 by norm_num,
    logI, hp]
  rfl

theorem w1693_exact : logarithmicWidth 123452866560 123575009280 =
    ⟨1195504753601384212868,1195504753601384212935⟩ := by
  change logI (123575009280 / 123452866560 : ℚ) = _
  have hp := rationalPoint 502828 502331 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123575009280 / 123452866560 : ℚ) = 502828/502331 by norm_num,
    logI, hp]
  rfl

theorem w1694_exact : logarithmicWidth 123551416320 123732787200 =
    ⟨1773376349599507390916,1773376349599507390983⟩ := by
  change logI (123732787200 / 123551416320 : ℚ) = _
  have hp := rationalPoint 251735 251366 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123732787200 / 123551416320 : ℚ) = 251735/251366 by norm_num,
    logI, hp]
  rfl

theorem w1695_exact : logarithmicWidth 123551416320 123914158080 =
    ⟨3544155138838787794942,3544155138838787795007⟩ := by
  change logI (123914158080 / 123551416320 : ℚ) = _
  have hp := rationalPoint 126052 125683 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123914158080 / 123551416320 : ℚ) = 126052/125683 by norm_num,
    logI, hp]
  rfl

#print axioms w1568_exact
#print axioms w1569_exact
#print axioms w1570_exact
#print axioms w1571_exact
#print axioms w1572_exact
#print axioms w1573_exact
#print axioms w1574_exact
#print axioms w1575_exact
#print axioms w1576_exact
#print axioms w1577_exact
#print axioms w1578_exact
#print axioms w1579_exact
#print axioms w1580_exact
#print axioms w1581_exact
#print axioms w1582_exact
#print axioms w1583_exact
#print axioms w1584_exact
#print axioms w1585_exact
#print axioms w1586_exact
#print axioms w1587_exact
#print axioms w1588_exact
#print axioms w1589_exact
#print axioms w1590_exact
#print axioms w1591_exact
#print axioms w1592_exact
#print axioms w1593_exact
#print axioms w1594_exact
#print axioms w1595_exact
#print axioms w1596_exact
#print axioms w1597_exact
#print axioms w1598_exact
#print axioms w1599_exact
#print axioms w1600_exact
#print axioms w1601_exact
#print axioms w1602_exact
#print axioms w1603_exact
#print axioms w1604_exact
#print axioms w1605_exact
#print axioms w1606_exact
#print axioms w1607_exact
#print axioms w1608_exact
#print axioms w1609_exact
#print axioms w1610_exact
#print axioms w1611_exact
#print axioms w1612_exact
#print axioms w1613_exact
#print axioms w1614_exact
#print axioms w1615_exact
#print axioms w1616_exact
#print axioms w1617_exact
#print axioms w1618_exact
#print axioms w1619_exact
#print axioms w1620_exact
#print axioms w1621_exact
#print axioms w1622_exact
#print axioms w1623_exact
#print axioms w1624_exact
#print axioms w1625_exact
#print axioms w1626_exact
#print axioms w1627_exact
#print axioms w1628_exact
#print axioms w1629_exact
#print axioms w1630_exact
#print axioms w1631_exact
#print axioms w1632_exact
#print axioms w1633_exact
#print axioms w1634_exact
#print axioms w1635_exact
#print axioms w1636_exact
#print axioms w1637_exact
#print axioms w1638_exact
#print axioms w1639_exact
#print axioms w1640_exact
#print axioms w1641_exact
#print axioms w1642_exact
#print axioms w1643_exact
#print axioms w1644_exact
#print axioms w1645_exact
#print axioms w1646_exact
#print axioms w1647_exact
#print axioms w1648_exact
#print axioms w1649_exact
#print axioms w1650_exact
#print axioms w1651_exact
#print axioms w1652_exact
#print axioms w1653_exact
#print axioms w1654_exact
#print axioms w1655_exact
#print axioms w1656_exact
#print axioms w1657_exact
#print axioms w1658_exact
#print axioms w1659_exact
#print axioms w1660_exact
#print axioms w1661_exact
#print axioms w1662_exact
#print axioms w1663_exact
#print axioms w1664_exact
#print axioms w1665_exact
#print axioms w1666_exact
#print axioms w1667_exact
#print axioms w1668_exact
#print axioms w1669_exact
#print axioms w1670_exact
#print axioms w1671_exact
#print axioms w1672_exact
#print axioms w1673_exact
#print axioms w1674_exact
#print axioms w1675_exact
#print axioms w1676_exact
#print axioms w1677_exact
#print axioms w1678_exact
#print axioms w1679_exact
#print axioms w1680_exact
#print axioms w1681_exact
#print axioms w1682_exact
#print axioms w1683_exact
#print axioms w1684_exact
#print axioms w1685_exact
#print axioms w1686_exact
#print axioms w1687_exact
#print axioms w1688_exact
#print axioms w1689_exact
#print axioms w1690_exact
#print axioms w1691_exact
#print axioms w1692_exact
#print axioms w1693_exact
#print axioms w1694_exact
#print axioms w1695_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1568To1695
