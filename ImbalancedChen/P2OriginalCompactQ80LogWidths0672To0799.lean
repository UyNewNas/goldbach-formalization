import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 672 through 799.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0672To0799

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0672_exact : logarithmicWidth 86914498560 87095869440 =
    ⟨2520125917556430946268,2520125917556430946333⟩ := by
  change logI (87095869440 / 86914498560 : ℚ) = _
  have hp := rationalPoint 177197 176828 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87095869440 / 86914498560 : ℚ) = 177197/176828 by norm_num,
    logI, hp]
  rfl

theorem w0673_exact : logarithmicWidth 86914498560 87277240320 =
    ⟨5035009309060336888830,5035009309060336888895⟩ := by
  change logI (87277240320 / 86914498560 : ℚ) = _
  have hp := rationalPoint 88783 88414 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87277240320 / 86914498560 : ℚ) = 88783/88414 by norm_num,
    logI, hp]
  rfl

theorem w0674_exact : logarithmicWidth 86914498560 87639982080 =
    ⟨10049135444231971538280,10049135444231971538345⟩ := by
  change logI (87639982080 / 86914498560 : ℚ) = _
  have hp := rationalPoint 44576 44207 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87639982080 / 86914498560 : ℚ) = 44576/44207 by norm_num,
    logI, hp]
  rfl

theorem w0675_exact : logarithmicWidth 86932193280 87420764160 =
    ⟨6775308044080534233404,6775308044080534233471⟩ := by
  change logI (87420764160 / 86932193280 : ℚ) = _
  have hp := rationalPoint 88929 88432 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87420764160 / 86932193280 : ℚ) = 88929/88432 by norm_num,
    logI, hp]
  rfl

theorem w0676_exact : logarithmicWidth 86932193280 87909335040 =
    ⟨13512856052519370569020,13512856052519370569087⟩ := by
  change logI (87909335040 / 86932193280 : ℚ) = _
  have hp := rationalPoint 44713 44216 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87909335040 / 86932193280 : ℚ) = 44713/44216 by norm_num,
    logI, hp]
  rfl

theorem w0677_exact : logarithmicWidth 86932193280 88886476800 =
    ⟨26876339263967897267832,26876339263967897267899⟩ := by
  change logI (88886476800 / 86932193280 : ℚ) = _
  have hp := rationalPoint 22605 22108 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88886476800 / 86932193280 : ℚ) = 22605/22108 by norm_num,
    logI, hp]
  rfl

theorem w0678_exact : logarithmicWidth 86932193280 90840760320 =
    ⟨53168146385506186757388,53168146385506186757455⟩ := by
  change logI (90840760320 / 86932193280 : ℚ) = _
  have hp := rationalPoint 11551 11054 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90840760320 / 86932193280 : ℚ) = 11551/11054 by norm_num,
    logI, hp]
  rfl

theorem w0679_exact : logarithmicWidth 86932193280 94749327360 =
    ⟨104096150634752185657874,104096150634752185657941⟩ := by
  change logI (94749327360 / 86932193280 : ℚ) = _
  have hp := rationalPoint 6024 5527 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94749327360 / 86932193280 : ℚ) = 6024/5527 by norm_num,
    logI, hp]
  rfl

theorem w0680_exact : logarithmicWidth 87005184000 87095869440 =
    ⟨1259406277306599627872,1259406277306599627939⟩ := by
  change logI (87095869440 / 87005184000 : ℚ) = _
  have hp := rationalPoint 354394 354025 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87095869440 / 87005184000 : ℚ) = 354394/354025 by norm_num,
    logI, hp]
  rfl

theorem w0681_exact : logarithmicWidth 87095869440 87186554880 =
    ⟨1258095647924807240540,1258095647924807240607⟩ := by
  change logI (87186554880 / 87095869440 : ℚ) = _
  have hp := rationalPoint 354763 354394 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87186554880 / 87095869440 : ℚ) = 354763/354394 by norm_num,
    logI, hp]
  rfl

theorem w0682_exact : logarithmicWidth 87095869440 87277240320 =
    ⟨2514883391503905942556,2514883391503905942623⟩ := by
  change logI (87277240320 / 87095869440 : ℚ) = _
  have hp := rationalPoint 177566 177197 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87277240320 / 87095869440 : ℚ) = 177566/177197 by norm_num,
    logI, hp]
  rfl

theorem w0683_exact : logarithmicWidth 87186554880 87277240320 =
    ⟨1256787743579098702012,1256787743579098702077⟩ := by
  change logI (87277240320 / 87186554880 : ℚ) = _
  have hp := rationalPoint 355132 354763 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87277240320 / 87186554880 : ℚ) = 355132/354763 by norm_num,
    logI, hp]
  rfl

theorem w0684_exact : logarithmicWidth 87277240320 87367925760 =
    ⟨1255482555779533266520,1255482555779533266585⟩ := by
  change logI (87367925760 / 87277240320 : ℚ) = _
  have hp := rationalPoint 355501 355132 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87367925760 / 87277240320 : ℚ) = 355501/355132 by norm_num,
    logI, hp]
  rfl

theorem w0685_exact : logarithmicWidth 87277240320 87458611200 =
    ⟨2509662631850934461350,2509662631850934461415⟩ := by
  change logI (87458611200 / 87277240320 : ℚ) = _
  have hp := rationalPoint 177935 177566 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87458611200 / 87277240320 : ℚ) = 177935/177566 by norm_num,
    logI, hp]
  rfl

theorem w0686_exact : logarithmicWidth 87277240320 87639982080 =
    ⟨5014126135171634649446,5014126135171634649513⟩ := by
  change logI (87639982080 / 87277240320 : ℚ) = _
  have hp := rationalPoint 89152 88783 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87639982080 / 87277240320 : ℚ) = 89152/88783 by norm_num,
    logI, hp]
  rfl

theorem w0687_exact : logarithmicWidth 87367925760 87458611200 =
    ⟨1254180076071401194828,1254180076071401194893⟩ := by
  change logI (87458611200 / 87367925760 : ℚ) = _
  have hp := rationalPoint 355870 355501 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87458611200 / 87367925760 : ℚ) = 355870/355501 by norm_num,
    logI, hp]
  rfl

theorem w0688_exact : logarithmicWidth 87420764160 87909335040 =
    ⟨6737548008438836335610,6737548008438836335675⟩ := by
  change logI (87909335040 / 87420764160 : ℚ) = _
  have hp := rationalPoint 89426 88929 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87909335040 / 87420764160 : ℚ) = 89426/88929 by norm_num,
    logI, hp]
  rfl

theorem w0689_exact : logarithmicWidth 87458611200 87549296640 =
    ⟨1252880296035041194414,1252880296035041194479⟩ := by
  change logI (87549296640 / 87458611200 : ℚ) = _
  have hp := rationalPoint 356239 355870 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87549296640 / 87458611200 : ℚ) = 356239/355870 by norm_num,
    logI, hp]
  rfl

theorem w0690_exact : logarithmicWidth 87458611200 87639982080 =
    ⟨2504463503320700188094,2504463503320700188161⟩ := by
  change logI (87639982080 / 87458611200 : ℚ) = _
  have hp := rationalPoint 178304 177935 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87639982080 / 87458611200 : ℚ) = 178304/177935 by norm_num,
    logI, hp]
  rfl

theorem w0691_exact : logarithmicWidth 87549296640 87639982080 =
    ⟨1251583207285658993674,1251583207285658993739⟩ := by
  change logI (87639982080 / 87549296640 : ℚ) = _
  have hp := rationalPoint 356608 356239 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87639982080 / 87549296640 : ℚ) = 356608/356239 by norm_num,
    logI, hp]
  rfl

theorem w0692_exact : logarithmicWidth 87639982080 87730667520 =
    ⟨1250288801473147041924,1250288801473147041989⟩ := by
  change logI (87730667520 / 87639982080 : ℚ) = _
  have hp := rationalPoint 356977 356608 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87730667520 / 87639982080 : ℚ) = 356977/356608 by norm_num,
    logI, hp]
  rfl

theorem w0693_exact : logarithmicWidth 87639982080 87821352960 =
    ⟨2499285871755052368964,2499285871755052369031⟩ := by
  change logI (87821352960 / 87639982080 : ℚ) = _
  have hp := rationalPoint 178673 178304 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87821352960 / 87639982080 : ℚ) = 178673/178304 by norm_num,
    logI, hp]
  rfl

theorem w0694_exact : logarithmicWidth 87639982080 88002723840 =
    ⟨4993415475858018588954,4993415475858018589019⟩ := by
  change logI (88002723840 / 87639982080 : ℚ) = _
  have hp := rationalPoint 89521 89152 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88002723840 / 87639982080 : ℚ) = 89521/89152 by norm_num,
    logI, hp]
  rfl

theorem w0695_exact : logarithmicWidth 87639982080 88365465600 =
    ⟨9966290678069932374514,9966290678069932374581⟩ := by
  change logI (88365465600 / 87639982080 : ℚ) = _
  have hp := rationalPoint 44945 44576 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88365465600 / 87639982080 : ℚ) = 44945/44576 by norm_num,
    logI, hp]
  rfl

theorem w0696_exact : logarithmicWidth 87730667520 87821352960 =
    ⟨1248997070281905327038,1248997070281905327103⟩ := by
  change logI (87821352960 / 87730667520 : ℚ) = _
  have hp := rationalPoint 357346 356977 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87821352960 / 87730667520 : ℚ) = 357346/356977 by norm_num,
    logI, hp]
  rfl

theorem w0697_exact : logarithmicWidth 87821352960 87912038400 =
    ⟨1247708005430663302710,1247708005430663302777⟩ := by
  change logI (87912038400 / 87821352960 : ℚ) = _
  have hp := rationalPoint 357715 357346 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87912038400 / 87821352960 : ℚ) = 357715/357346 by norm_num,
    logI, hp]
  rfl

theorem w0698_exact : logarithmicWidth 87821352960 88002723840 =
    ⟨2494129604102966219984,2494129604102966220049⟩ := by
  change logI (88002723840 / 87821352960 : ℚ) = _
  have hp := rationalPoint 179042 178673 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88002723840 / 87821352960 : ℚ) = 179042/178673 by norm_num,
    logI, hp]
  rfl

theorem w0699_exact : logarithmicWidth 87909335040 88397905920 =
    ⟨6700206528409589452612,6700206528409589452679⟩ := by
  change logI (88397905920 / 87909335040 : ℚ) = _
  have hp := rationalPoint 89923 89426 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88397905920 / 87909335040 : ℚ) = 89923/89426 by norm_num,
    logI, hp]
  rfl

theorem w0700_exact : logarithmicWidth 87909335040 88886476800 =
    ⟨13363483211448526698808,13363483211448526698875⟩ := by
  change logI (88886476800 / 87909335040 : ℚ) = _
  have hp := rationalPoint 45210 44713 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88886476800 / 87909335040 : ℚ) = 45210/44713 by norm_num,
    logI, hp]
  rfl

theorem w0701_exact : logarithmicWidth 87912038400 88002723840 =
    ⟨1246421598672302917266,1246421598672302917333⟩ := by
  change logI (88002723840 / 87912038400 : ℚ) = _
  have hp := rationalPoint 358084 357715 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88002723840 / 87912038400 : ℚ) = 358084/357715 by norm_num,
    logI, hp]
  rfl

theorem w0702_exact : logarithmicWidth 88002723840 88093409280 =
    ⟨1245137841793682736104,1245137841793682736169⟩ := by
  change logI (88093409280 / 88002723840 : ℚ) = _
  have hp := rationalPoint 358453 358084 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88093409280 / 88002723840 : ℚ) = 358453/358084 by norm_num,
    logI, hp]
  rfl

theorem w0703_exact : logarithmicWidth 88002723840 88184094720 =
    ⟨2488994568409145886022,2488994568409145886089⟩ := by
  change logI (88184094720 / 88002723840 : ℚ) = _
  have hp := rationalPoint 179411 179042 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88184094720 / 88002723840 : ℚ) = 179411/179042 by norm_num,
    logI, hp]
  rfl

theorem w0704_exact : logarithmicWidth 88002723840 88365465600 =
    ⟨4972875202211913785556,4972875202211913785623⟩ := by
  change logI (88365465600 / 88002723840 : ℚ) = _
  have hp := rationalPoint 89890 89521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88365465600 / 88002723840 : ℚ) = 89890/89521 by norm_num,
    logI, hp]
  rfl

theorem w0705_exact : logarithmicWidth 88093409280 88184094720 =
    ⟨1243856726615463149914,1243856726615463149979⟩ := by
  change logI (88184094720 / 88093409280 : ℚ) = _
  have hp := rationalPoint 358822 358453 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88184094720 / 88093409280 : ℚ) = 358822/358453 by norm_num,
    logI, hp]
  rfl

theorem w0706_exact : logarithmicWidth 88184094720 88274780160 =
    ⟨1242578244991932660812,1242578244991932660877⟩ := by
  change logI (88274780160 / 88184094720 : ℚ) = _
  have hp := rationalPoint 359191 358822 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88274780160 / 88184094720 : ℚ) = 359191/358822 by norm_num,
    logI, hp]
  rfl

theorem w0707_exact : logarithmicWidth 88184094720 88365465600 =
    ⟨2483880633802767899530,2483880633802767899595⟩ := by
  change logI (88365465600 / 88184094720 : ℚ) = _
  have hp := rationalPoint 179780 179411 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88365465600 / 88184094720 : ℚ) = 179780/179411 by norm_num,
    logI, hp]
  rfl

theorem w0708_exact : logarithmicWidth 88274780160 88365465600 =
    ⟨1241302388810835238712,1241302388810835238779⟩ := by
  change logI (88365465600 / 88274780160 : ℚ) = _
  have hp := rationalPoint 359560 359191 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88365465600 / 88274780160 : ℚ) = 359560/359191 by norm_num,
    logI, hp]
  rfl

theorem w0709_exact : logarithmicWidth 88365465600 88456151040 =
    ⟨1240029149993198740168,1240029149993198740235⟩ := by
  change logI (88456151040 / 88365465600 : ℚ) = _
  have hp := rationalPoint 359929 359560 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88456151040 / 88365465600 : ℚ) = 359929/359560 by norm_num,
    logI, hp]
  rfl

theorem w0710_exact : logarithmicWidth 88365465600 88546836480 =
    ⟨2478787670486363122318,2478787670486363122383⟩ := by
  change logI (88546836480 / 88365465600 : ℚ) = _
  have hp := rationalPoint 180149 179780 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88546836480 / 88365465600 : ℚ) = 180149/179780 by norm_num,
    logI, hp]
  rfl

theorem w0711_exact : logarithmicWidth 88365465600 88728207360 =
    ⟨4952503220211198309258,4952503220211198309325⟩ := by
  change logI (88728207360 / 88365465600 : ℚ) = _
  have hp := rationalPoint 90259 89890 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88728207360 / 88365465600 : ℚ) = 90259/89890 by norm_num,
    logI, hp]
  rfl

theorem w0712_exact : logarithmicWidth 88365465600 89090949120 =
    ⟨9884800690218750588770,9884800690218750588835⟩ := by
  change logI (89090949120 / 88365465600 : ℚ) = _
  have hp := rationalPoint 45314 44945 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89090949120 / 88365465600 : ℚ) = 45314/44945 by norm_num,
    logI, hp]
  rfl

theorem w0713_exact : logarithmicWidth 88397905920 88886476800 =
    ⟨6663276683038937246188,6663276683038937246255⟩ := by
  change logI (88886476800 / 88397905920 : ℚ) = _
  have hp := rationalPoint 90420 89923 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88886476800 / 88397905920 : ℚ) = 90420/89923 by norm_num,
    logI, hp]
  rfl

theorem w0714_exact : logarithmicWidth 88456151040 88546836480 =
    ⟨1238758520493164382142,1238758520493164382209⟩ := by
  change logI (88546836480 / 88456151040 : ℚ) = _
  have hp := rationalPoint 360298 359929 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88546836480 / 88456151040 : ℚ) = 360298/359929 by norm_num,
    logI, hp]
  rfl

theorem w0715_exact : logarithmicWidth 88546836480 88637521920 =
    ⟨1237490492297817263082,1237490492297817263147⟩ := by
  change logI (88637521920 / 88546836480 : ℚ) = _
  have hp := rationalPoint 360667 360298 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88637521920 / 88546836480 : ℚ) = 360667/360298 by norm_num,
    logI, hp]
  rfl

theorem w0716_exact : logarithmicWidth 88546836480 88728207360 =
    ⟨2473715549724835186938,2473715549724835187003⟩ := by
  change logI (88728207360 / 88546836480 : ℚ) = _
  have hp := rationalPoint 180518 180149 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88728207360 / 88546836480 : ℚ) = 180518/180149 by norm_num,
    logI, hp]
  rfl

theorem w0717_exact : logarithmicWidth 88637521920 88728207360 =
    ⟨1236225057427017923850,1236225057427017923915⟩ := by
  change logI (88728207360 / 88637521920 : ℚ) = _
  have hp := rationalPoint 361036 360667 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88728207360 / 88637521920 : ℚ) = 361036/360667 by norm_num,
    logI, hp]
  rfl

theorem w0718_exact : logarithmicWidth 88728207360 88818892800 =
    ⟨1234962207933234941048,1234962207933234941115⟩ := by
  change logI (88818892800 / 88728207360 : ℚ) = _
  have hp := rationalPoint 361405 361036 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88818892800 / 88728207360 : ℚ) = 361405/361036 by norm_num,
    logI, hp]
  rfl

theorem w0719_exact : logarithmicWidth 88728207360 88909578240 =
    ⟨2468664143834613486420,2468664143834613486487⟩ := by
  change logI (88909578240 / 88728207360 : ℚ) = _
  have hp := rationalPoint 180887 180518 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88909578240 / 88728207360 : ℚ) = 180887/180518 by norm_num,
    logI, hp]
  rfl

theorem w0720_exact : logarithmicWidth 88728207360 89090949120 =
    ⟨4932297470007552279508,4932297470007552279575⟩ := by
  change logI (89090949120 / 88728207360 : ℚ) = _
  have hp := rationalPoint 90628 90259 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89090949120 / 88728207360 : ℚ) = 90628/90259 by norm_num,
    logI, hp]
  rfl

theorem w0721_exact : logarithmicWidth 88818892800 88909578240 =
    ⟨1233701935901378545368,1233701935901378545435⟩ := by
  change logI (88909578240 / 88818892800 : ℚ) = _
  have hp := rationalPoint 361774 361405 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88909578240 / 88818892800 : ℚ) = 361774/361405 by norm_num,
    logI, hp]
  rfl

theorem w0722_exact : logarithmicWidth 88886476800 89375047680 =
    ⟨6626751703123967115692,6626751703123967115759⟩ := by
  change logI (89375047680 / 88886476800 : ℚ) = _
  have hp := rationalPoint 90917 90420 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89375047680 / 88886476800 : ℚ) = 90917/90420 by norm_num,
    logI, hp]
  rfl

theorem w0723_exact : logarithmicWidth 88886476800 89863618560 =
    ⟨13217376670200169787220,13217376670200169787285⟩ := by
  change logI (89863618560 / 88886476800 : ℚ) = _
  have hp := rationalPoint 45707 45210 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89863618560 / 88886476800 : ℚ) = 45707/45210 by norm_num,
    logI, hp]
  rfl

theorem w0724_exact : logarithmicWidth 88886476800 90840760320 =
    ⟨26291807121538289489554,26291807121538289489619⟩ := by
  change logI (90840760320 / 88886476800 : ℚ) = _
  have hp := rationalPoint 23102 22605 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90840760320 / 88886476800 : ℚ) = 23102/22605 by norm_num,
    logI, hp]
  rfl

theorem w0725_exact : logarithmicWidth 88902205440 91108147200 =
    ⟨29631111970161629084644,29631111970161629084709⟩ := by
  change logI (91108147200 / 88902205440 : ℚ) = _
  have hp := rationalPoint 23170 22609 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91108147200 / 88902205440 : ℚ) = 23170/22609 by norm_num,
    logI, hp]
  rfl

theorem w0726_exact : logarithmicWidth 88909578240 89000263680 =
    ⟨1232444233448635257656,1232444233448635257723⟩ := by
  change logI (89000263680 / 88909578240 : ℚ) = _
  have hp := rationalPoint 362143 361774 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89000263680 / 88909578240 : ℚ) = 362143/361774 by norm_num,
    logI, hp]
  rfl

theorem w0727_exact : logarithmicWidth 88909578240 89090949120 =
    ⟨2463633326172938793080,2463633326172938793147⟩ := by
  change logI (89090949120 / 88909578240 : ℚ) = _
  have hp := rationalPoint 181256 180887 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89090949120 / 88909578240 : ℚ) = 181256/180887 by norm_num,
    logI, hp]
  rfl

theorem w0728_exact : logarithmicWidth 89000263680 89090949120 =
    ⟨1231189092724303535422,1231189092724303535489⟩ := by
  change logI (89090949120 / 89000263680 : ℚ) = _
  have hp := rationalPoint 362512 362143 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89090949120 / 89000263680 : ℚ) = 362512/362143 by norm_num,
    logI, hp]
  rfl

theorem w0729_exact : logarithmicWidth 89090949120 89181634560 =
    ⟨1229936505909630422628,1229936505909630422693⟩ := by
  change logI (89181634560 / 89090949120 : ℚ) = _
  have hp := rationalPoint 362881 362512 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89181634560 / 89090949120 : ℚ) = 362881/362512 by norm_num,
    logI, hp]
  rfl

theorem w0730_exact : logarithmicWidth 89090949120 89272320000 =
    ⟨2458622971127279618214,2458622971127279618279⟩ := by
  change logI (89272320000 / 89090949120 : ℚ) = _
  have hp := rationalPoint 181625 181256 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89272320000 / 89090949120 : ℚ) = 181625/181256 by norm_num,
    logI, hp]
  rfl

theorem w0731_exact : logarithmicWidth 89090949120 89453690880 =
    ⟨4912255925232157073468,4912255925232157073535⟩ := by
  change logI (89453690880 / 89090949120 : ℚ) = _
  have hp := rationalPoint 90997 90628 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89453690880 / 89090949120 : ℚ) = 90997/90628 by norm_num,
    logI, hp]
  rfl

theorem w0732_exact : logarithmicWidth 89090949120 89816432640 =
    ⟨9804632517550410255824,9804632517550410255889⟩ := by
  change logI (89816432640 / 89090949120 : ℚ) = _
  have hp := rationalPoint 45683 45314 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89816432640 / 89090949120 : ℚ) = 45683/45314 by norm_num,
    logI, hp]
  rfl

theorem w0733_exact : logarithmicWidth 89181634560 89272320000 =
    ⟨1228686465217649195582,1228686465217649195647⟩ := by
  change logI (89272320000 / 89181634560 : ℚ) = _
  have hp := rationalPoint 363250 362881 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89272320000 / 89181634560 : ℚ) = 363250/362881 by norm_num,
    logI, hp]
  rfl

theorem w0734_exact : logarithmicWidth 89272320000 89363005440 =
    ⟨1227438962893017997880,1227438962893017997945⟩ := by
  change logI (89363005440 / 89272320000 : ℚ) = _
  have hp := rationalPoint 363619 363250 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89363005440 / 89272320000 : ℚ) = 363619/363250 by norm_num,
    logI, hp]
  rfl

theorem w0735_exact : logarithmicWidth 89272320000 89453690880 =
    ⟨2453632954104877455254,2453632954104877455319⟩ := by
  change logI (89453690880 / 89272320000 : ℚ) = _
  have hp := rationalPoint 181994 181625 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89453690880 / 89272320000 : ℚ) = 181994/181625 by norm_num,
    logI, hp]
  rfl

theorem w0736_exact : logarithmicWidth 89363005440 89453690880 =
    ⟨1226193991211859457372,1226193991211859457437⟩ := by
  change logI (89453690880 / 89363005440 : ℚ) = _
  have hp := rationalPoint 363988 363619 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89453690880 / 89363005440 : ℚ) = 363988/363619 by norm_num,
    logI, hp]
  rfl

theorem w0737_exact : logarithmicWidth 89375047680 89863618560 =
    ⟨6590624967076202671522,6590624967076202671589⟩ := by
  change logI (89863618560 / 89375047680 : ℚ) = _
  have hp := rationalPoint 91414 90917 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89863618560 / 89375047680 : ℚ) = 91414/90917 by norm_num,
    logI, hp]
  rfl

theorem w0738_exact : logarithmicWidth 89453690880 89544376320 =
    ⟨1224951542481601278178,1224951542481601278243⟩ := by
  change logI (89544376320 / 89453690880 : ℚ) = _
  have hp := rationalPoint 364357 363988 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89544376320 / 89453690880 : ℚ) = 364357/363988 by norm_num,
    logI, hp]
  rfl

theorem w0739_exact : logarithmicWidth 89453690880 89635061760 =
    ⟨2448663151522419079034,2448663151522419079101⟩ := by
  change logI (89635061760 / 89453690880 : ℚ) = _
  have hp := rationalPoint 182363 181994 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89635061760 / 89453690880 : ℚ) = 182363/181994 by norm_num,
    logI, hp]
  rfl

theorem w0740_exact : logarithmicWidth 89453690880 89816432640 =
    ⟨4892376592318253182352,4892376592318253182419⟩ := by
  change logI (89816432640 / 89453690880 : ℚ) = _
  have hp := rationalPoint 91366 90997 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89816432640 / 89453690880 : ℚ) = 91366/90997 by norm_num,
    logI, hp]
  rfl

theorem w0741_exact : logarithmicWidth 89544376320 89635061760 =
    ⟨1223711609040817800856,1223711609040817800921⟩ := by
  change logI (89635061760 / 89544376320 : ℚ) = _
  have hp := rationalPoint 364726 364357 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89635061760 / 89544376320 : ℚ) = 364726/364357 by norm_num,
    logI, hp]
  rfl

theorem w0742_exact : logarithmicWidth 89635061760 89725747200 =
    ⟨1222474183259072523852,1222474183259072523917⟩ := by
  change logI (89725747200 / 89635061760 : ℚ) = _
  have hp := rationalPoint 365095 364726 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89725747200 / 89635061760 : ℚ) = 365095/364726 by norm_num,
    logI, hp]
  rfl

theorem w0743_exact : logarithmicWidth 89635061760 89816432640 =
    ⟨2443713440795834103312,2443713440795834103377⟩ := by
  change logI (89816432640 / 89635061760 : ℚ) = _
  have hp := rationalPoint 182732 182363 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89816432640 / 89635061760 : ℚ) = 182732/182363 by norm_num,
    logI, hp]
  rfl

theorem w0744_exact : logarithmicWidth 89725747200 89816432640 =
    ⟨1221239257536761579456,1221239257536761579521⟩ := by
  change logI (89816432640 / 89725747200 : ℚ) = _
  have hp := rationalPoint 365464 365095 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89816432640 / 89725747200 : ℚ) = 365464/365095 by norm_num,
    logI, hp]
  rfl

theorem w0745_exact : logarithmicWidth 89816432640 89907118080 =
    ⟨1220006824304958157520,1220006824304958157587⟩ := by
  change logI (89907118080 / 89816432640 : ℚ) = _
  have hp := rationalPoint 365833 365464 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89907118080 / 89816432640 : ℚ) = 365833/365464 by norm_num,
    logI, hp]
  rfl

theorem w0746_exact : logarithmicWidth 89816432640 89997803520 =
    ⟨2438783700330216027734,2438783700330216027801⟩ := by
  change logI (89997803520 / 89816432640 : ℚ) = _
  have hp := rationalPoint 183101 182732 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89997803520 / 89816432640 : ℚ) = 183101/182732 by norm_num,
    logI, hp]
  rfl

theorem w0747_exact : logarithmicWidth 89816432640 90179174400 =
    ⟨4872657509840081061748,4872657509840081061815⟩ := by
  change logI (90179174400 / 89816432640 : ℚ) = _
  have hp := rationalPoint 91735 91366 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90179174400 / 89816432640 : ℚ) = 91735/91366 by norm_num,
    logI, hp]
  rfl

theorem w0748_exact : logarithmicWidth 89816432640 90541916160 =
    ⟨9725754257707825659586,9725754257707825659653⟩ := by
  change logI (90541916160 / 89816432640 : ℚ) = _
  have hp := rationalPoint 46052 45683 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90541916160 / 89816432640 : ℚ) = 46052/45683 by norm_num,
    logI, hp]
  rfl

theorem w0749_exact : logarithmicWidth 89863618560 90352189440 =
    ⟨6554889996919669022000,6554889996919669022065⟩ := by
  change logI (90352189440 / 89863618560 : ℚ) = _
  have hp := rationalPoint 91911 91414 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90352189440 / 89863618560 : ℚ) = 91911/91414 by norm_num,
    logI, hp]
  rfl

theorem w0750_exact : logarithmicWidth 89863618560 90840760320 =
    ⟨13074430451338119702326,13074430451338119702393⟩ := by
  change logI (90840760320 / 89863618560 : ℚ) = _
  have hp := rationalPoint 46204 45707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90840760320 / 89863618560 : ℚ) = 46204/45707 by norm_num,
    logI, hp]
  rfl

theorem w0751_exact : logarithmicWidth 89907118080 89997803520 =
    ⟨1218776876025257870208,1218776876025257870275⟩ := by
  change logI (89997803520 / 89907118080 : ℚ) = _
  have hp := rationalPoint 366202 365833 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (89997803520 / 89907118080 : ℚ) = 366202/365833 by norm_num,
    logI, hp]
  rfl

theorem w0752_exact : logarithmicWidth 89997803520 90088488960 =
    ⟨1217549405189625051212,1217549405189625051279⟩ := by
  change logI (90088488960 / 89997803520 : ℚ) = _
  have hp := rationalPoint 366571 366202 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90088488960 / 89997803520 : ℚ) = 366571/366202 by norm_num,
    logI, hp]
  rfl

theorem w0753_exact : logarithmicWidth 89997803520 90179174400 =
    ⟨2433873809509865034012,2433873809509865034079⟩ := by
  change logI (90179174400 / 89997803520 : ℚ) = _
  have hp := rationalPoint 183470 183101 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90179174400 / 89997803520 : ℚ) = 183470/183101 by norm_num,
    logI, hp]
  rfl

theorem w0754_exact : logarithmicWidth 90088488960 90179174400 =
    ⟨1216324404320239982796,1216324404320239982863⟩ := by
  change logI (90179174400 / 90088488960 : ℚ) = _
  have hp := rationalPoint 366940 366571 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90179174400 / 90088488960 : ℚ) = 366940/366571 by norm_num,
    logI, hp]
  rfl

theorem w0755_exact : logarithmicWidth 90179174400 90269859840 =
    ⟨1215101865969347044168,1215101865969347044233⟩ := by
  change logI (90269859840 / 90179174400 : ℚ) = _
  have hp := rationalPoint 367309 366940 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90269859840 / 90179174400 : ℚ) = 367309/366940 by norm_num,
    logI, hp]
  rfl

theorem w0756_exact : logarithmicWidth 90179174400 90360545280 =
    ⟨2428983648688450818870,2428983648688450818935⟩ := by
  change logI (90360545280 / 90179174400 : ℚ) = _
  have hp := rationalPoint 183839 183470 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90360545280 / 90179174400 : ℚ) = 183839/183470 by norm_num,
    logI, hp]
  rfl

theorem w0757_exact : logarithmicWidth 90179174400 90541916160 =
    ⟨4853096747867744597832,4853096747867744597899⟩ := by
  change logI (90541916160 / 90179174400 : ℚ) = _
  have hp := rationalPoint 92104 91735 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90541916160 / 90179174400 : ℚ) = 92104/91735 by norm_num,
    logI, hp]
  rfl

theorem w0758_exact : logarithmicWidth 90269859840 90360545280 =
    ⟨1213881782719103774696,1213881782719103774763⟩ := by
  change logI (90360545280 / 90269859840 : ℚ) = _
  have hp := rationalPoint 367678 367309 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90360545280 / 90269859840 : ℚ) = 367678/367309 by norm_num,
    logI, hp]
  rfl

theorem w0759_exact : logarithmicWidth 90352189440 90840760320 =
    ⟨6519540454418450680324,6519540454418450680391⟩ := by
  change logI (90840760320 / 90352189440 : ℚ) = _
  have hp := rationalPoint 92408 91911 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90840760320 / 90352189440 : ℚ) = 92408/91911 by norm_num,
    logI, hp]
  rfl

theorem w0760_exact : logarithmicWidth 90360545280 90451230720 =
    ⟨1212664147181430845556,1212664147181430845623⟩ := by
  change logI (90451230720 / 90360545280 : ℚ) = _
  have hp := rationalPoint 368047 367678 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90451230720 / 90360545280 : ℚ) = 368047/367678 by norm_num,
    logI, hp]
  rfl

theorem w0761_exact : logarithmicWidth 90360545280 90541916160 =
    ⟨2424113099179293778956,2424113099179293779021⟩ := by
  change logI (90541916160 / 90360545280 : ℚ) = _
  have hp := rationalPoint 184208 183839 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90541916160 / 90360545280 : ℚ) = 184208/183839 by norm_num,
    logI, hp]
  rfl

theorem w0762_exact : logarithmicWidth 90451230720 90541916160 =
    ⟨1211448951997862933396,1211448951997862933463⟩ := by
  change logI (90541916160 / 90451230720 : ℚ) = _
  have hp := rationalPoint 368416 368047 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90541916160 / 90451230720 : ℚ) = 368416/368047 by norm_num,
    logI, hp]
  rfl

theorem w0763_exact : logarithmicWidth 90541916160 90632601600 =
    ⟨1210236189839400489778,1210236189839400489843⟩ := by
  change logI (90632601600 / 90541916160 : ℚ) = _
  have hp := rationalPoint 368785 368416 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90632601600 / 90541916160 : ℚ) = 368785/368416 by norm_num,
    logI, hp]
  rfl

theorem w0764_exact : logarithmicWidth 90541916160 90723287040 =
    ⟨2419262043245762889808,2419262043245762889875⟩ := by
  change logI (90723287040 / 90541916160 : ℚ) = _
  have hp := rationalPoint 184577 184208 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90723287040 / 90541916160 : ℚ) = 184577/184208 by norm_num,
    logI, hp]
  rfl

theorem w0765_exact : logarithmicWidth 90541916160 90904657920 =
    ⟨4833692407337551537244,4833692407337551537311⟩ := by
  change logI (90904657920 / 90541916160 : ℚ) = _
  have hp := rationalPoint 92473 92104 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90904657920 / 90541916160 : ℚ) = 92473/92104 by norm_num,
    logI, hp]
  rfl

theorem w0766_exact : logarithmicWidth 90541916160 91267399680 =
    ⟨9648135026774950964268,9648135026774950964333⟩ := by
  change logI (91267399680 / 90541916160 : ℚ) = _
  have hp := rationalPoint 46421 46052 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91267399680 / 90541916160 : ℚ) = 46421/46052 by norm_num,
    logI, hp]
  rfl

theorem w0767_exact : logarithmicWidth 90632601600 90723287040 =
    ⟨1209025853406362400028,1209025853406362400093⟩ := by
  change logI (90723287040 / 90632601600 : ℚ) = _
  have hp := rationalPoint 369154 368785 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90723287040 / 90632601600 : ℚ) = 369154/368785 by norm_num,
    logI, hp]
  rfl

theorem w0768_exact : logarithmicWidth 90723287040 90813972480 =
    ⟨1207817935428239525366,1207817935428239525431⟩ := by
  change logI (90813972480 / 90723287040 : ℚ) = _
  have hp := rationalPoint 369523 369154 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90813972480 / 90723287040 : ℚ) = 369523/369154 by norm_num,
    logI, hp]
  rfl

theorem w0769_exact : logarithmicWidth 90723287040 90904657920 =
    ⟨2414430364091788647430,2414430364091788647495⟩ := by
  change logI (90904657920 / 90723287040 : ℚ) = _
  have hp := rationalPoint 184946 184577 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90904657920 / 90723287040 : ℚ) = 184946/184577 by norm_num,
    logI, hp]
  rfl

theorem w0770_exact : logarithmicWidth 90813972480 90904657920 =
    ⟨1206612428663549122064,1206612428663549122129⟩ := by
  change logI (90904657920 / 90813972480 : ℚ) = _
  have hp := rationalPoint 369892 369523 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90904657920 / 90813972480 : ℚ) = 369892/369523 by norm_num,
    logI, hp]
  rfl

theorem w0771_exact : logarithmicWidth 90840760320 91329331200 =
    ⟨6484570137328879900312,6484570137328879900379⟩ := by
  change logI (91329331200 / 90840760320 : ℚ) = _
  have hp := rationalPoint 92905 92408 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91329331200 / 90840760320 : ℚ) = 92905/92408 by norm_num,
    logI, hp]
  rfl

theorem w0772_exact : logarithmicWidth 90840760320 91817902080 =
    ⟨12934543113100580683592,12934543113100580683659⟩ := by
  change logI (91817902080 / 90840760320 : ℚ) = _
  have hp := rationalPoint 46701 46204 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91817902080 / 90840760320 : ℚ) = 46701/46204 by norm_num,
    logI, hp]
  rfl

theorem w0773_exact : logarithmicWidth 90840760320 92795043840 =
    ⟨25732160622417232963310,25732160622417232963375⟩ := by
  change logI (92795043840 / 90840760320 : ℚ) = _
  have hp := rationalPoint 23599 23102 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92795043840 / 90840760320 : ℚ) = 23599/23102 by norm_num,
    logI, hp]
  rfl

theorem w0774_exact : logarithmicWidth 90840760320 94749327360 =
    ⟨50928004249245998900476,50928004249245998900541⟩ := by
  change logI (94749327360 / 90840760320 : ℚ) = _
  have hp := rationalPoint 12048 11551 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94749327360 / 90840760320 : ℚ) = 12048/11551 by norm_num,
    logI, hp]
  rfl

theorem w0775_exact : logarithmicWidth 90904657920 90995343360 =
    ⟨1205409325899690131586,1205409325899690131653⟩ := by
  change logI (90995343360 / 90904657920 : ℚ) = _
  have hp := rationalPoint 370261 369892 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (90995343360 / 90904657920 : ℚ) = 370261/369892 by norm_num,
    logI, hp]
  rfl

theorem w0776_exact : logarithmicWidth 90904657920 91086028800 =
    ⟨2409617945852489467154,2409617945852489467221⟩ := by
  change logI (91086028800 / 90904657920 : ℚ) = _
  have hp := rationalPoint 185315 184946 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91086028800 / 90904657920 : ℚ) = 185315/184946 by norm_num,
    logI, hp]
  rfl

theorem w0777_exact : logarithmicWidth 90904657920 91267399680 =
    ⟨4814442619437399427018,4814442619437399427085⟩ := by
  change logI (91267399680 / 90904657920 : ℚ) = _
  have hp := rationalPoint 92842 92473 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91267399680 / 90904657920 : ℚ) = 92842/92473 by norm_num,
    logI, hp]
  rfl

theorem w0778_exact : logarithmicWidth 90995343360 91086028800 =
    ⟨1204208619952799335564,1204208619952799335631⟩ := by
  change logI (91086028800 / 90995343360 : ℚ) = _
  have hp := rationalPoint 370630 370261 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91086028800 / 90995343360 : ℚ) = 370630/370261 by norm_num,
    logI, hp]
  rfl

theorem w0779_exact : logarithmicWidth 91086028800 91176714240 =
    ⟨1203010303667608369648,1203010303667608369713⟩ := by
  change logI (91176714240 / 91086028800 : ℚ) = _
  have hp := rationalPoint 370999 370630 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91176714240 / 91086028800 : ℚ) = 370999/370630 by norm_num,
    logI, hp]
  rfl

theorem w0780_exact : logarithmicWidth 91086028800 91267399680 =
    ⟨2404824673584909959860,2404824673584909959925⟩ := by
  change logI (91267399680 / 91086028800 : ℚ) = _
  have hp := rationalPoint 185684 185315 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91267399680 / 91086028800 : ℚ) = 185684/185315 by norm_num,
    logI, hp]
  rfl

theorem w0781_exact : logarithmicWidth 91108147200 93314088960 =
    ⟨28922186403471308846432,28922186403471308846499⟩ := by
  change logI (93314088960 / 91108147200 : ℚ) = _
  have hp := rationalPoint 23731 23170 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93314088960 / 91108147200 : ℚ) = 23731/23170 by norm_num,
    logI, hp]
  rfl

theorem w0782_exact : logarithmicWidth 91108147200 95520030720 =
    ⟨57168578268645719202160,57168578268645719202225⟩ := by
  change logI (95520030720 / 91108147200 : ℚ) = _
  have hp := rationalPoint 12146 11585 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95520030720 / 91108147200 : ℚ) = 12146/11585 by norm_num,
    logI, hp]
  rfl

theorem w0783_exact : logarithmicWidth 91176714240 91267399680 =
    ⟨1201814369917301590208,1201814369917301590273⟩ := by
  change logI (91267399680 / 91176714240 : ℚ) = _
  have hp := rationalPoint 371368 370999 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91267399680 / 91176714240 : ℚ) = 371368/370999 by norm_num,
    logI, hp]
  rfl

theorem w0784_exact : logarithmicWidth 91267399680 91358085120 =
    ⟨1200620811603374788000,1200620811603374788065⟩ := by
  change logI (91358085120 / 91267399680 : ℚ) = _
  have hp := rationalPoint 371737 371368 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91358085120 / 91267399680 : ℚ) = 371737/371368 by norm_num,
    logI, hp]
  rfl

theorem w0785_exact : logarithmicWidth 91267399680 91448770560 =
    ⟨2400050433258869530856,2400050433258869530923⟩ := by
  change logI (91448770560 / 91267399680 : ℚ) = _
  have hp := rationalPoint 186053 185684 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91448770560 / 91267399680 : ℚ) = 186053/185684 by norm_num,
    logI, hp]
  rfl

theorem w0786_exact : logarithmicWidth 91267399680 91630141440 =
    ⟨4795345545006789302162,4795345545006789302227⟩ := by
  change logI (91630141440 / 91267399680 : ℚ) = _
  have hp := rationalPoint 93211 92842 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91630141440 / 91267399680 : ℚ) = 93211/92842 by norm_num,
    logI, hp]
  rfl

theorem w0787_exact : logarithmicWidth 91267399680 91992883200 =
    ⟨9571744918957851865354,9571744918957851865419⟩ := by
  change logI (91992883200 / 91267399680 : ℚ) = _
  have hp := rationalPoint 46790 46421 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91992883200 / 91267399680 : ℚ) = 46790/46421 by norm_num,
    logI, hp]
  rfl

theorem w0788_exact : logarithmicWidth 91329331200 91817902080 =
    ⟨6449972975771700783276,6449972975771700783343⟩ := by
  change logI (91817902080 / 91329331200 : ℚ) = _
  have hp := rationalPoint 93402 92905 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91817902080 / 91329331200 : ℚ) = 93402/92905 by norm_num,
    logI, hp]
  rfl

theorem w0789_exact : logarithmicWidth 91358085120 91448770560 =
    ⟨1199429621655494742856,1199429621655494742923⟩ := by
  change logI (91448770560 / 91358085120 : ℚ) = _
  have hp := rationalPoint 372106 371737 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91448770560 / 91358085120 : ℚ) = 372106/371737 by norm_num,
    logI, hp]
  rfl

theorem w0790_exact : logarithmicWidth 91448770560 91539456000 =
    ⟨1198240793031359613650,1198240793031359613717⟩ := by
  change logI (91539456000 / 91448770560 : ℚ) = _
  have hp := rationalPoint 372475 372106 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91539456000 / 91448770560 : ℚ) = 372475/372106 by norm_num,
    logI, hp]
  rfl

theorem w0791_exact : logarithmicWidth 91448770560 91630141440 =
    ⟨2395295111747919771298,2395295111747919771365⟩ := by
  change logI (91630141440 / 91448770560 : ℚ) = _
  have hp := rationalPoint 186422 186053 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91630141440 / 91448770560 : ℚ) = 186422/186053 by norm_num,
    logI, hp]
  rfl

theorem w0792_exact : logarithmicWidth 91539456000 91630141440 =
    ⟨1197054318716560157644,1197054318716560157709⟩ := by
  change logI (91630141440 / 91539456000 : ℚ) = _
  have hp := rationalPoint 372844 372475 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91630141440 / 91539456000 : ℚ) = 372844/372475 by norm_num,
    logI, hp]
  rfl

theorem w0793_exact : logarithmicWidth 91630141440 91720826880 =
    ⟨1195870191724441773560,1195870191724441773627⟩ := by
  change logI (91720826880 / 91630141440 : ℚ) = _
  have hp := rationalPoint 373213 372844 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91720826880 / 91630141440 : ℚ) = 373213/372844 by norm_num,
    logI, hp]
  rfl

theorem w0794_exact : logarithmicWidth 91630141440 91811512320 =
    ⟨2390558596820409136202,2390558596820409136267⟩ := by
  change logI (91811512320 / 91630141440 : ℚ) = _
  have hp := rationalPoint 186791 186422 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91811512320 / 91630141440 : ℚ) = 186791/186422 by norm_num,
    logI, hp]
  rfl

theorem w0795_exact : logarithmicWidth 91630141440 91992883200 =
    ⟨4776399373951062563188,4776399373951062563255⟩ := by
  change logI (91992883200 / 91630141440 : ℚ) = _
  have hp := rationalPoint 93580 93211 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91992883200 / 91630141440 : ℚ) = 93580/93211 by norm_num,
    logI, hp]
  rfl

theorem w0796_exact : logarithmicWidth 91720826880 91811512320 =
    ⟨1194688405095967362638,1194688405095967362705⟩ := by
  change logI (91811512320 / 91720826880 : ℚ) = _
  have hp := rationalPoint 373582 373213 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91811512320 / 91720826880 : ℚ) = 373582/373213 by norm_num,
    logI, hp]
  rfl

theorem w0797_exact : logarithmicWidth 91811512320 91902197760 =
    ⟨1193508951899581002034,1193508951899581002101⟩ := by
  change logI (91902197760 / 91811512320 : ℚ) = _
  have hp := rationalPoint 373951 373582 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91902197760 / 91811512320 : ℚ) = 373951/373582 by norm_num,
    logI, hp]
  rfl

theorem w0798_exact : logarithmicWidth 91811512320 91992883200 =
    ⟨2385840777130653426982,2385840777130653427049⟩ := by
  change logI (91992883200 / 91811512320 : ℚ) = _
  have hp := rationalPoint 187160 186791 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91992883200 / 91811512320 : ℚ) = 187160/186791 by norm_num,
    logI, hp]
  rfl

theorem w0799_exact : logarithmicWidth 91817902080 92306472960 =
    ⟨6415743028719752119564,6415743028719752119631⟩ := by
  change logI (92306472960 / 91817902080 : ℚ) = _
  have hp := rationalPoint 93899 93402 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92306472960 / 91817902080 : ℚ) = 93899/93402 by norm_num,
    logI, hp]
  rfl

#print axioms w0672_exact
#print axioms w0673_exact
#print axioms w0674_exact
#print axioms w0675_exact
#print axioms w0676_exact
#print axioms w0677_exact
#print axioms w0678_exact
#print axioms w0679_exact
#print axioms w0680_exact
#print axioms w0681_exact
#print axioms w0682_exact
#print axioms w0683_exact
#print axioms w0684_exact
#print axioms w0685_exact
#print axioms w0686_exact
#print axioms w0687_exact
#print axioms w0688_exact
#print axioms w0689_exact
#print axioms w0690_exact
#print axioms w0691_exact
#print axioms w0692_exact
#print axioms w0693_exact
#print axioms w0694_exact
#print axioms w0695_exact
#print axioms w0696_exact
#print axioms w0697_exact
#print axioms w0698_exact
#print axioms w0699_exact
#print axioms w0700_exact
#print axioms w0701_exact
#print axioms w0702_exact
#print axioms w0703_exact
#print axioms w0704_exact
#print axioms w0705_exact
#print axioms w0706_exact
#print axioms w0707_exact
#print axioms w0708_exact
#print axioms w0709_exact
#print axioms w0710_exact
#print axioms w0711_exact
#print axioms w0712_exact
#print axioms w0713_exact
#print axioms w0714_exact
#print axioms w0715_exact
#print axioms w0716_exact
#print axioms w0717_exact
#print axioms w0718_exact
#print axioms w0719_exact
#print axioms w0720_exact
#print axioms w0721_exact
#print axioms w0722_exact
#print axioms w0723_exact
#print axioms w0724_exact
#print axioms w0725_exact
#print axioms w0726_exact
#print axioms w0727_exact
#print axioms w0728_exact
#print axioms w0729_exact
#print axioms w0730_exact
#print axioms w0731_exact
#print axioms w0732_exact
#print axioms w0733_exact
#print axioms w0734_exact
#print axioms w0735_exact
#print axioms w0736_exact
#print axioms w0737_exact
#print axioms w0738_exact
#print axioms w0739_exact
#print axioms w0740_exact
#print axioms w0741_exact
#print axioms w0742_exact
#print axioms w0743_exact
#print axioms w0744_exact
#print axioms w0745_exact
#print axioms w0746_exact
#print axioms w0747_exact
#print axioms w0748_exact
#print axioms w0749_exact
#print axioms w0750_exact
#print axioms w0751_exact
#print axioms w0752_exact
#print axioms w0753_exact
#print axioms w0754_exact
#print axioms w0755_exact
#print axioms w0756_exact
#print axioms w0757_exact
#print axioms w0758_exact
#print axioms w0759_exact
#print axioms w0760_exact
#print axioms w0761_exact
#print axioms w0762_exact
#print axioms w0763_exact
#print axioms w0764_exact
#print axioms w0765_exact
#print axioms w0766_exact
#print axioms w0767_exact
#print axioms w0768_exact
#print axioms w0769_exact
#print axioms w0770_exact
#print axioms w0771_exact
#print axioms w0772_exact
#print axioms w0773_exact
#print axioms w0774_exact
#print axioms w0775_exact
#print axioms w0776_exact
#print axioms w0777_exact
#print axioms w0778_exact
#print axioms w0779_exact
#print axioms w0780_exact
#print axioms w0781_exact
#print axioms w0782_exact
#print axioms w0783_exact
#print axioms w0784_exact
#print axioms w0785_exact
#print axioms w0786_exact
#print axioms w0787_exact
#print axioms w0788_exact
#print axioms w0789_exact
#print axioms w0790_exact
#print axioms w0791_exact
#print axioms w0792_exact
#print axioms w0793_exact
#print axioms w0794_exact
#print axioms w0795_exact
#print axioms w0796_exact
#print axioms w0797_exact
#print axioms w0798_exact
#print axioms w0799_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0672To0799
