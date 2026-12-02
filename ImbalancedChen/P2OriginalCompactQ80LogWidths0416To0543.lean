import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 416 through 543.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0416To0543

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0416_exact : logarithmicWidth 73460613120 77872496640 =
    ⟨70508717399104586254188,70508717399104586254255⟩ := by
  change logI (77872496640 / 73460613120 : ℚ) = _
  have hp := rationalPoint 9902 9341 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77872496640 / 73460613120 : ℚ) = 9902/9341 by norm_num,
    logI, hp]
  rfl

theorem w0417_exact : logarithmicWidth 73493053440 73674424320 =
    ⟨2979789476649136937052,2979789476649136937119⟩ := by
  change logI (73674424320 / 73493053440 : ℚ) = _
  have hp := rationalPoint 149891 149522 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73674424320 / 73493053440 : ℚ) = 149891/149522 by norm_num,
    logI, hp]
  rfl

theorem w0418_exact : logarithmicWidth 73493053440 73855795200 =
    ⟨5952252351513617580666,5952252351513617580733⟩ := by
  change logI (73855795200 / 73493053440 : ℚ) = _
  have hp := rationalPoint 75130 74761 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73855795200 / 73493053440 : ℚ) = 75130/74761 by norm_num,
    logI, hp]
  rfl

theorem w0419_exact : logarithmicWidth 73496494080 73740779520 =
    ⟨4011528324731944231656,4011528324731944231723⟩ := by
  change logI (73740779520 / 73496494080 : ℚ) = _
  have hp := rationalPoint 150026 149529 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73740779520 / 73496494080 : ℚ) = 150026/149529 by norm_num,
    logI, hp]
  rfl

theorem w0420_exact : logarithmicWidth 73674424320 73855795200 =
    ⟨2972462874864480643610,2972462874864480643677⟩ := by
  change logI (73855795200 / 73674424320 : ℚ) = _
  have hp := rationalPoint 150260 149891 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73855795200 / 73674424320 : ℚ) = 150260/149891 by norm_num,
    logI, hp]
  rfl

theorem w0421_exact : logarithmicWidth 73740779520 73985064960 =
    ⟨3998261049059521474764,3998261049059521474829⟩ := by
  change logI (73985064960 / 73740779520 : ℚ) = _
  have hp := rationalPoint 150523 150026 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73985064960 / 73740779520 : ℚ) = 150523/150026 by norm_num,
    logI, hp]
  rfl

theorem w0422_exact : logarithmicWidth 73740779520 74229350400 =
    ⟨7983342290621719055812,7983342290621719055877⟩ := by
  change logI (74229350400 / 73740779520 : ℚ) = _
  have hp := rationalPoint 75510 75013 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74229350400 / 73740779520 : ℚ) = 75510/75013 by norm_num,
    logI, hp]
  rfl

theorem w0423_exact : logarithmicWidth 73855795200 74037166080 =
    ⟨2965172213511472884098,2965172213511472884165⟩ := by
  change logI (74037166080 / 73855795200 : ℚ) = _
  have hp := rationalPoint 150629 150260 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74037166080 / 73855795200 : ℚ) = 150629/150260 by norm_num,
    logI, hp]
  rfl

theorem w0424_exact : logarithmicWidth 73855795200 74218536960 =
    ⟨5923089442291400312268,5923089442291400312335⟩ := by
  change logI (74218536960 / 73855795200 : ℚ) = _
  have hp := rationalPoint 75499 75130 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74218536960 / 73855795200 : ℚ) = 75499/75130 by norm_num,
    logI, hp]
  rfl

theorem w0425_exact : logarithmicWidth 73855795200 74581278720 =
    ⟨11817300348513747908092,11817300348513747908157⟩ := by
  change logI (74581278720 / 73855795200 : ℚ) = _
  have hp := rationalPoint 37934 37565 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74581278720 / 73855795200 : ℚ) = 37934/37565 by norm_num,
    logI, hp]
  rfl

theorem w0426_exact : logarithmicWidth 73985064960 74229350400 =
    ⟨3985081241562197581044,3985081241562197581109⟩ := by
  change logI (74229350400 / 73985064960 : ℚ) = _
  have hp := rationalPoint 151020 150523 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74229350400 / 73985064960 : ℚ) = 151020/150523 by norm_num,
    logI, hp]
  rfl

theorem w0427_exact : logarithmicWidth 74037166080 74218536960 =
    ⟨2957917228779927428166,2957917228779927428233⟩ := by
  change logI (74218536960 / 74037166080 : ℚ) = _
  have hp := rationalPoint 150998 150629 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74218536960 / 74037166080 : ℚ) = 150998/150629 by norm_num,
    logI, hp]
  rfl

theorem w0428_exact : logarithmicWidth 74218536960 74399907840 =
    ⟨2950697659435252483716,2950697659435252483781⟩ := by
  change logI (74399907840 / 74218536960 : ℚ) = _
  have hp := rationalPoint 151367 150998 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74399907840 / 74218536960 : ℚ) = 151367/150998 by norm_num,
    logI, hp]
  rfl

theorem w0429_exact : logarithmicWidth 74218536960 74581278720 =
    ⟨5894210906222347595818,5894210906222347595885⟩ := by
  change logI (74581278720 / 74218536960 : ℚ) = _
  have hp := rationalPoint 75868 75499 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74581278720 / 74218536960 : ℚ) = 75868/75499 by norm_num,
    logI, hp]
  rfl

theorem w0430_exact : logarithmicWidth 74229350400 74717921280 =
    ⟨7930968633896634931764,7930968633896634931831⟩ := by
  change logI (74717921280 / 74229350400 : ℚ) = _
  have hp := rationalPoint 76007 75510 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74717921280 / 74229350400 : ℚ) = 76007/75510 by norm_num,
    logI, hp]
  rfl

theorem w0431_exact : logarithmicWidth 74229350400 75206492160 =
    ⟨15810246315545719922996,15810246315545719923061⟩ := by
  change logI (75206492160 / 74229350400 : ℚ) = _
  have hp := rationalPoint 38252 37755 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75206492160 / 74229350400 : ℚ) = 38252/37755 by norm_num,
    logI, hp]
  rfl

theorem w0432_exact : logarithmicWidth 74399907840 74581278720 =
    ⟨2943513246787095112100,2943513246787095112165⟩ := by
  change logI (74581278720 / 74399907840 : ℚ) = _
  have hp := rationalPoint 151736 151367 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74581278720 / 74399907840 : ℚ) = 151736/151367 by norm_num,
    logI, hp]
  rfl

theorem w0433_exact : logarithmicWidth 74581278720 74762649600 =
    ⟨2936363734658442602764,2936363734658442602831⟩ := by
  change logI (74762649600 / 74581278720 : ℚ) = _
  have hp := rationalPoint 152105 151736 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74762649600 / 74581278720 : ℚ) = 152105/151736 by norm_num,
    logI, hp]
  rfl

theorem w0434_exact : logarithmicWidth 74581278720 74944020480 =
    ⟨5865612604013615659484,5865612604013615659551⟩ := by
  change logI (74944020480 / 74581278720 : ℚ) = _
  have hp := rationalPoint 76237 75868 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74944020480 / 74581278720 : ℚ) = 76237/75868 by norm_num,
    logI, hp]
  rfl

theorem w0435_exact : logarithmicWidth 74581278720 75306762240 =
    ⟨11702903080332799857992,11702903080332799858057⟩ := by
  change logI (75306762240 / 74581278720 : ℚ) = _
  have hp := rationalPoint 38303 37934 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75306762240 / 74581278720 : ℚ) = 38303/37934 by norm_num,
    logI, hp]
  rfl

theorem w0436_exact : logarithmicWidth 74717921280 75206492160 =
    ⟨7879277681649084991224,7879277681649084991289⟩ := by
  change logI (75206492160 / 74717921280 : ℚ) = _
  have hp := rationalPoint 76504 76007 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75206492160 / 74717921280 : ℚ) = 76504/76007 by norm_num,
    logI, hp]
  rfl

theorem w0437_exact : logarithmicWidth 74762649600 74944020480 =
    ⟨2929248869355173056716,2929248869355173056783⟩ := by
  change logI (74944020480 / 74762649600 : ℚ) = _
  have hp := rationalPoint 152474 152105 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74944020480 / 74762649600 : ℚ) = 152474/152105 by norm_num,
    logI, hp]
  rfl

theorem w0438_exact : logarithmicWidth 74944020480 75125391360 =
    ⟨2922168399636047578176,2922168399636047578243⟩ := by
  change logI (75125391360 / 74944020480 : ℚ) = _
  have hp := rationalPoint 152843 152474 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75125391360 / 74944020480 : ℚ) = 152843/152474 by norm_num,
    logI, hp]
  rfl

theorem w0439_exact : logarithmicWidth 74944020480 75306762240 =
    ⟨5837290476319184198502,5837290476319184198567⟩ := by
  change logI (75306762240 / 74944020480 : ℚ) = _
  have hp := rationalPoint 76606 76237 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75306762240 / 74944020480 : ℚ) = 76606/76237 by norm_num,
    logI, hp]
  rfl

theorem w0440_exact : logarithmicWidth 75125391360 75306762240 =
    ⟨2915122076683136620322,2915122076683136620387⟩ := by
  change logI (75306762240 / 75125391360 : ℚ) = _
  have hp := rationalPoint 153212 152843 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75306762240 / 75125391360 : ℚ) = 153212/152843 by norm_num,
    logI, hp]
  rfl

theorem w0441_exact : logarithmicWidth 75206492160 75695063040 =
    ⟨7828256171421903899096,7828256171421903899161⟩ := by
  change logI (75695063040 / 75206492160 : ℚ) = _
  have hp := rationalPoint 77001 76504 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75695063040 / 75206492160 : ℚ) = 77001/76504 by norm_num,
    logI, hp]
  rfl

theorem w0442_exact : logarithmicWidth 75206492160 76183633920 =
    ⟨15606147353492402367934,15606147353492402367999⟩ := by
  change logI (76183633920 / 75206492160 : ℚ) = _
  have hp := rationalPoint 38749 38252 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76183633920 / 75206492160 : ℚ) = 38749/38252 by norm_num,
    logI, hp]
  rfl

theorem w0443_exact : logarithmicWidth 75206492160 77160775680 =
    ⟨31013398199283692727054,31013398199283692727119⟩ := by
  change logI (77160775680 / 75206492160 : ℚ) = _
  have hp := rationalPoint 19623 19126 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77160775680 / 75206492160 : ℚ) = 19623/19126 by norm_num,
    logI, hp]
  rfl

theorem w0444_exact : logarithmicWidth 75206492160 79115059200 =
    ⟨61251047879146860396196,61251047879146860396263⟩ := by
  change logI (79115059200 / 75206492160 : ℚ) = _
  have hp := rationalPoint 10060 9563 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79115059200 / 75206492160 : ℚ) = 10060/9563 by norm_num,
    logI, hp]
  rfl

theorem w0445_exact : logarithmicWidth 75306762240 75488133120 =
    ⟨2908109654072673174468,2908109654072673174535⟩ := by
  change logI (75488133120 / 75306762240 : ℚ) = _
  have hp := rationalPoint 153581 153212 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75488133120 / 75306762240 : ℚ) = 153581/153212 by norm_num,
    logI, hp]
  rfl

theorem w0446_exact : logarithmicWidth 75306762240 75669504000 =
    ⟨5809240541818998806950,5809240541818998807017⟩ := by
  change logI (75669504000 / 75306762240 : ℚ) = _
  have hp := rationalPoint 76975 76606 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75669504000 / 75306762240 : ℚ) = 76975/76606 by norm_num,
    logI, hp]
  rfl

theorem w0447_exact : logarithmicWidth 75306762240 76032245760 =
    ⟨11590699437172229683864,11590699437172229683929⟩ := by
  change logI (76032245760 / 75306762240 : ℚ) = _
  have hp := rationalPoint 38672 38303 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76032245760 / 75306762240 : ℚ) = 38672/38303 by norm_num,
    logI, hp]
  rfl

theorem w0448_exact : logarithmicWidth 75488133120 75669504000 =
    ⟨2901130887746325632476,2901130887746325632543⟩ := by
  change logI (75669504000 / 75488133120 : ℚ) = _
  have hp := rationalPoint 153950 153581 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75669504000 / 75488133120 : ℚ) = 153950/153581 by norm_num,
    logI, hp]
  rfl

theorem w0449_exact : logarithmicWidth 75666554880 77872496640 =
    ⟨34740392635728574416066,34740392635728574416131⟩ := by
  change logI (77872496640 / 75666554880 : ℚ) = _
  have hp := rationalPoint 19804 19243 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77872496640 / 75666554880 : ℚ) = 19804/19243 by norm_num,
    logI, hp]
  rfl

theorem w0450_exact : logarithmicWidth 75669504000 75850874880 =
    ⟨2894185535982883289354,2894185535982883289419⟩ := by
  change logI (75850874880 / 75669504000 : ℚ) = _
  have hp := rationalPoint 154319 153950 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75850874880 / 75669504000 : ℚ) = 154319/153950 by norm_num,
    logI, hp]
  rfl

theorem w0451_exact : logarithmicWidth 75669504000 76032245760 =
    ⟨5781458895353230876912,5781458895353230876977⟩ := by
  change logI (76032245760 / 75669504000 : ℚ) = _
  have hp := rationalPoint 77344 76975 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76032245760 / 75669504000 : ℚ) = 77344/76975 by norm_num,
    logI, hp]
  rfl

theorem w0452_exact : logarithmicWidth 75695063040 76183633920 =
    ⟨7777891182070498468832,7777891182070498468899⟩ := by
  change logI (76183633920 / 75695063040 : ℚ) = _
  have hp := rationalPoint 77498 77001 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76183633920 / 75695063040 : ℚ) = 77498/77001 by norm_num,
    logI, hp]
  rfl

theorem w0453_exact : logarithmicWidth 75850874880 76032245760 =
    ⟨2887273359370347587556,2887273359370347587621⟩ := by
  change logI (76032245760 / 75850874880 : ℚ) = _
  have hp := rationalPoint 154688 154319 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76032245760 / 75850874880 : ℚ) = 154688/154319 by norm_num,
    logI, hp]
  rfl

theorem w0454_exact : logarithmicWidth 76032245760 76213616640 =
    ⟨2880394120778422335858,2880394120778422335923⟩ := by
  change logI (76213616640 / 76032245760 : ℚ) = _
  have hp := rationalPoint 155057 154688 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76213616640 / 76032245760 : ℚ) = 155057/154688 by norm_num,
    logI, hp]
  rfl

theorem w0455_exact : logarithmicWidth 76032245760 76394987520 =
    ⟨5753941706109818600266,5753941706109818600333⟩ := by
  change logI (76394987520 / 76032245760 : ℚ) = _
  have hp := rationalPoint 77713 77344 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76394987520 / 76032245760 : ℚ) = 77713/77344 by norm_num,
    logI, hp]
  rfl

theorem w0456_exact : logarithmicWidth 76032245760 76757729280 =
    ⟨11480626921973340900596,11480626921973340900663⟩ := by
  change logI (76757729280 / 76032245760 : ℚ) = _
  have hp := rationalPoint 39041 38672 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76757729280 / 76032245760 : ℚ) = 39041/38672 by norm_num,
    logI, hp]
  rfl

theorem w0457_exact : logarithmicWidth 76183633920 76672204800 =
    ⟨7728170122853297321704,7728170122853297321769⟩ := by
  change logI (76672204800 / 76183633920 : ℚ) = _
  have hp := rationalPoint 77995 77498 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76672204800 / 76183633920 : ℚ) = 77995/77498 by norm_num,
    logI, hp]
  rfl

theorem w0458_exact : logarithmicWidth 76183633920 77160775680 =
    ⟨15407250845791290359114,15407250845791290359181⟩ := by
  change logI (77160775680 / 76183633920 : ℚ) = _
  have hp := rationalPoint 39246 38749 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77160775680 / 76183633920 : ℚ) = 39246/38749 by norm_num,
    logI, hp]
  rfl

theorem w0459_exact : logarithmicWidth 76213616640 76394987520 =
    ⟨2873547585331396264406,2873547585331396264473⟩ := by
  change logI (76394987520 / 76213616640 : ℚ) = _
  have hp := rationalPoint 155426 155057 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76394987520 / 76213616640 : ℚ) = 155426/155057 by norm_num,
    logI, hp]
  rfl

theorem w0460_exact : logarithmicWidth 76394987520 76576358400 =
    ⟨2866733520381411403492,2866733520381411403557⟩ := by
  change logI (76576358400 / 76394987520 : ℚ) = _
  have hp := rationalPoint 155795 155426 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76576358400 / 76394987520 : ℚ) = 155795/155426 by norm_num,
    logI, hp]
  rfl

theorem w0461_exact : logarithmicWidth 76394987520 76757729280 =
    ⟨5726685215863522300324,5726685215863522300389⟩ := by
  change logI (76757729280 / 76394987520 : ℚ) = _
  have hp := rationalPoint 78082 77713 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76757729280 / 76394987520 : ℚ) = 78082/77713 by norm_num,
    logI, hp]
  rfl

theorem w0462_exact : logarithmicWidth 76576358400 76757729280 =
    ⟨2859951695482110896828,2859951695482110896893⟩ := by
  change logI (76757729280 / 76576358400 : ℚ) = _
  have hp := rationalPoint 156164 155795 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76757729280 / 76576358400 : ℚ) = 156164/155795 by norm_num,
    logI, hp]
  rfl

theorem w0463_exact : logarithmicWidth 76672204800 77160775680 =
    ⟨7679080722937993037408,7679080722937993037475⟩ := by
  change logI (77160775680 / 76672204800 : ℚ) = _
  have hp := rationalPoint 78492 77995 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77160775680 / 76672204800 : ℚ) = 78492/77995 by norm_num,
    logI, hp]
  rfl

theorem w0464_exact : logarithmicWidth 76757729280 76939100160 =
    ⟨2853201882362659980736,2853201882362659980803⟩ := by
  change logI (76939100160 / 76757729280 : ℚ) = _
  have hp := rationalPoint 156533 156164 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (76939100160 / 76757729280 : ℚ) = 156533/156164 by norm_num,
    logI, hp]
  rfl

theorem w0465_exact : logarithmicWidth 76757729280 77120471040 =
    ⟨5699685737264793959528,5699685737264793959593⟩ := by
  change logI (77120471040 / 76757729280 : ℚ) = _
  have hp := rationalPoint 78451 78082 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77120471040 / 76757729280 : ℚ) = 78451/78082 by norm_num,
    logI, hp]
  rfl

theorem w0466_exact : logarithmicWidth 76757729280 77483212800 =
    ⟨11372625389441618593652,11372625389441618593719⟩ := by
  change logI (77483212800 / 76757729280 : ℚ) = _
  have hp := rationalPoint 39410 39041 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77483212800 / 76757729280 : ℚ) = 39410/39041 by norm_num,
    logI, hp]
  rfl

theorem w0467_exact : logarithmicWidth 76939100160 77120471040 =
    ⟨2846483854902133978786,2846483854902133978853⟩ := by
  change logI (77120471040 / 76939100160 : ℚ) = _
  have hp := rationalPoint 156902 156533 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77120471040 / 76939100160 : ℚ) = 156902/156533 by norm_num,
    logI, hp]
  rfl

theorem w0468_exact : logarithmicWidth 77120471040 77301841920 =
    ⟨2839797389104267276900,2839797389104267276967⟩ := by
  change logI (77301841920 / 77120471040 : ℚ) = _
  have hp := rationalPoint 157271 156902 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77301841920 / 77120471040 : ℚ) = 157271/156902 by norm_num,
    logI, hp]
  rfl

theorem w0469_exact : logarithmicWidth 77120471040 77483212800 =
    ⟨5672939652176824634120,5672939652176824634185⟩ := by
  change logI (77483212800 / 77120471040 : ℚ) = _
  have hp := rationalPoint 78820 78451 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77483212800 / 77120471040 : ℚ) = 78820/78451 by norm_num,
    logI, hp]
  rfl

theorem w0470_exact : logarithmicWidth 77160775680 77649346560 =
    ⟨7630611021305205292672,7630611021305205292737⟩ := by
  change logI (77649346560 / 77160775680 : ℚ) = _
  have hp := rationalPoint 78989 78492 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77649346560 / 77160775680 : ℚ) = 78989/78492 by norm_num,
    logI, hp]
  rfl

theorem w0471_exact : logarithmicWidth 77160775680 78137917440 =
    ⟨15213360378337320654846,15213360378337320654913⟩ := by
  change logI (78137917440 / 77160775680 : ℚ) = _
  have hp := rationalPoint 39743 39246 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78137917440 / 77160775680 : ℚ) = 39743/39246 by norm_num,
    logI, hp]
  rfl

theorem w0472_exact : logarithmicWidth 77160775680 79115059200 =
    ⟨30237649679863167669136,30237649679863167669201⟩ := by
  change logI (79115059200 / 77160775680 : ℚ) = _
  have hp := rationalPoint 20120 19623 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79115059200 / 77160775680 : ℚ) = 20120/19623 by norm_num,
    logI, hp]
  rfl

theorem w0473_exact : logarithmicWidth 77301841920 77483212800 =
    ⟨2833142263072557357214,2833142263072557357279⟩ := by
  change logI (77483212800 / 77301841920 : ℚ) = _
  have hp := rationalPoint 157640 157271 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77483212800 / 77301841920 : ℚ) = 157640/157271 by norm_num,
    logI, hp]
  rfl

theorem w0474_exact : logarithmicWidth 77483212800 77664583680 =
    ⟨2826518256985718079634,2826518256985718079701⟩ := by
  change logI (77664583680 / 77483212800 : ℚ) = _
  have hp := rationalPoint 158009 157640 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77664583680 / 77483212800 : ℚ) = 158009/157640 by norm_num,
    logI, hp]
  rfl

theorem w0475_exact : logarithmicWidth 77483212800 77845954560 =
    ⟨5646443410059194588190,5646443410059194588255⟩ := by
  change logI (77845954560 / 77483212800 : ℚ) = _
  have hp := rationalPoint 79189 78820 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77845954560 / 77483212800 : ℚ) = 79189/78820 by norm_num,
    logI, hp]
  rfl

theorem w0476_exact : logarithmicWidth 77483212800 78208696320 =
    ⟨11266636936455804151238,11266636936455804151303⟩ := by
  change logI (78208696320 / 77483212800 : ℚ) = _
  have hp := rationalPoint 39779 39410 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78208696320 / 77483212800 : ℚ) = 39779/39410 by norm_num,
    logI, hp]
  rfl

theorem w0477_exact : logarithmicWidth 77649346560 78137917440 =
    ⟨7582749357032115362166,7582749357032115362233⟩ := by
  change logI (78137917440 / 77649346560 : ℚ) = _
  have hp := rationalPoint 79486 78989 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78137917440 / 77649346560 : ℚ) = 79486/78989 by norm_num,
    logI, hp]
  rfl

theorem w0478_exact : logarithmicWidth 77664583680 77845954560 =
    ⟨2819925153073476508550,2819925153073476508617⟩ := by
  change logI (77845954560 / 77664583680 : ℚ) = _
  have hp := rationalPoint 158378 158009 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77845954560 / 77664583680 : ℚ) = 158378/158009 by norm_num,
    logI, hp]
  rfl

theorem w0479_exact : logarithmicWidth 77845954560 78027325440 =
    ⟨2813362735592707688276,2813362735592707688341⟩ := by
  change logI (78027325440 / 77845954560 : ℚ) = _
  have hp := rationalPoint 158747 158378 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78027325440 / 77845954560 : ℚ) = 158747/158378 by norm_num,
    logI, hp]
  rfl

theorem w0480_exact : logarithmicWidth 77845954560 78208696320 =
    ⟨5620193526396609563040,5620193526396609563107⟩ := by
  change logI (78208696320 / 77845954560 : ℚ) = _
  have hp := rationalPoint 79558 79189 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78208696320 / 77845954560 : ℚ) = 79558/79189 by norm_num,
    logI, hp]
  rfl

theorem w0481_exact : logarithmicWidth 77872496640 82284380160 =
    ⟨66622049191398484306850,66622049191398484306915⟩ := by
  change logI (82284380160 / 77872496640 : ℚ) = _
  have hp := rationalPoint 10463 9902 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82284380160 / 77872496640 : ℚ) = 10463/9902 by norm_num,
    logI, hp]
  rfl

theorem w0482_exact : logarithmicWidth 77872496640 86696263680 =
    ⟨129763628043434567591124,129763628043434567591189⟩ := by
  change logI (86696263680 / 77872496640 : ℚ) = _
  have hp := rationalPoint 5512 4951 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86696263680 / 77872496640 : ℚ) = 5512/4951 by norm_num,
    logI, hp]
  rfl

theorem w0483_exact : logarithmicWidth 78027325440 78208696320 =
    ⟨2806830790803901874764,2806830790803901874829⟩ := by
  change logI (78208696320 / 78027325440 : ℚ) = _
  have hp := rationalPoint 159116 158747 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78208696320 / 78027325440 : ℚ) = 159116/158747 by norm_num,
    logI, hp]
  rfl

theorem w0484_exact : logarithmicWidth 78137917440 78626488320 =
    ⟨7535484359939492516476,7535484359939492516543⟩ := by
  change logI (78626488320 / 78137917440 : ℚ) = _
  have hp := rationalPoint 79983 79486 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78626488320 / 78137917440 : ℚ) = 79983/79486 by norm_num,
    logI, hp]
  rfl

theorem w0485_exact : logarithmicWidth 78137917440 79115059200 =
    ⟨15024289301525847014286,15024289301525847014353⟩ := by
  change logI (79115059200 / 78137917440 : ℚ) = _
  have hp := rationalPoint 40240 39743 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79115059200 / 78137917440 : ℚ) = 40240/39743 by norm_num,
    logI, hp]
  rfl

theorem w0486_exact : logarithmicWidth 78208696320 78390067200 =
    ⟨2800329106947958832908,2800329106947958832973⟩ := by
  change logI (78390067200 / 78208696320 : ℚ) = _
  have hp := rationalPoint 159485 159116 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78390067200 / 78208696320 : ℚ) = 159485/159116 by norm_num,
    logI, hp]
  rfl

theorem w0487_exact : logarithmicWidth 78208696320 78571438080 =
    ⟨5594186581171262741376,5594186581171262741443⟩ := by
  change logI (78571438080 / 78208696320 : ℚ) = _
  have hp := rationalPoint 79927 79558 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78571438080 / 78208696320 : ℚ) = 79927/79558 by norm_num,
    logI, hp]
  rfl

theorem w0488_exact : logarithmicWidth 78208696320 78934179840 =
    ⟨11162605798548678523258,11162605798548678523323⟩ := by
  change logI (78934179840 / 78208696320 : ℚ) = _
  have hp := rationalPoint 40148 39779 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78934179840 / 78208696320 : ℚ) = 40148/39779 by norm_num,
    logI, hp]
  rfl

theorem w0489_exact : logarithmicWidth 78390067200 78571438080 =
    ⟨2793857474223303908468,2793857474223303908533⟩ := by
  change logI (78571438080 / 78390067200 : ℚ) = _
  have hp := rationalPoint 159854 159485 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78571438080 / 78390067200 : ℚ) = 159854/159485 by norm_num,
    logI, hp]
  rfl

theorem w0490_exact : logarithmicWidth 78571438080 78752808960 =
    ⟨2787415684763320681098,2787415684763320681163⟩ := by
  change logI (78752808960 / 78571438080 : ℚ) = _
  have hp := rationalPoint 160223 159854 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78752808960 / 78571438080 : ℚ) = 160223/159854 by norm_num,
    logI, hp]
  rfl

theorem w0491_exact : logarithmicWidth 78571438080 78934179840 =
    ⟨5568419217377415781876,5568419217377415781941⟩ := by
  change logI (78934179840 / 78571438080 : ℚ) = _
  have hp := rationalPoint 80296 79927 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78934179840 / 78571438080 : ℚ) = 80296/79927 by norm_num,
    logI, hp]
  rfl

theorem w0492_exact : logarithmicWidth 78626488320 79115059200 =
    ⟨7488804941586354497804,7488804941586354497871⟩ := by
  change logI (79115059200 / 78626488320 : ℚ) = _
  have hp := rationalPoint 80480 79983 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79115059200 / 78626488320 : ℚ) = 80480/79983 by norm_num,
    logI, hp]
  rfl

theorem w0493_exact : logarithmicWidth 78752808960 78934179840 =
    ⟨2781003532614095100772,2781003532614095100839⟩ := by
  change logI (78934179840 / 78752808960 : ℚ) = _
  have hp := rationalPoint 160592 160223 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (78934179840 / 78752808960 : ℚ) = 160592/160223 by norm_num,
    logI, hp]
  rfl

theorem w0494_exact : logarithmicWidth 78934179840 79115550720 =
    ⟨2774620813712466103228,2774620813712466103295⟩ := by
  change logI (79115550720 / 78934179840 : ℚ) = _
  have hp := rationalPoint 160961 160592 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79115550720 / 78934179840 : ℚ) = 160961/160592 by norm_num,
    logI, hp]
  rfl

theorem w0495_exact : logarithmicWidth 78934179840 79296921600 =
    ⟨5542888139576843895206,5542888139576843895273⟩ := by
  change logI (79296921600 / 78934179840 : ℚ) = _
  have hp := rationalPoint 80665 80296 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79296921600 / 78934179840 : ℚ) = 80665/80296 by norm_num,
    logI, hp]
  rfl

theorem w0496_exact : logarithmicWidth 78934179840 79659663360 =
    ⟨11060478252070683303582,11060478252070683303649⟩ := by
  change logI (79659663360 / 78934179840 : ℚ) = _
  have hp := rationalPoint 40517 40148 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79659663360 / 78934179840 : ℚ) = 40517/40148 by norm_num,
    logI, hp]
  rfl

theorem w0497_exact : logarithmicWidth 79115059200 79603630080 =
    ⟨7442700286597280373142,7442700286597280373207⟩ := by
  change logI (79603630080 / 79115059200 : ℚ) = _
  have hp := rationalPoint 80977 80480 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79603630080 / 79115059200 : ℚ) = 80977/80480 by norm_num,
    logI, hp]
  rfl

theorem w0498_exact : logarithmicWidth 79115059200 80092200960 =
    ⟨14839860130905407815226,14839860130905407815291⟩ := by
  change logI (80092200960 / 79115059200 : ℚ) = _
  have hp := rationalPoint 40737 40240 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80092200960 / 79115059200 : ℚ) = 40737/40240 by norm_num,
    logI, hp]
  rfl

theorem w0499_exact : logarithmicWidth 79115059200 81069342720 =
    ⟨29499764122346755100238,29499764122346755100305⟩ := by
  change logI (81069342720 / 79115059200 : ℚ) = _
  have hp := rationalPoint 20617 20120 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81069342720 / 79115059200 : ℚ) = 20617/20120 by norm_num,
    logI, hp]
  rfl

theorem w0500_exact : logarithmicWidth 79115059200 83023626240 =
    ⟨58296799518948229286622,58296799518948229286689⟩ := by
  change logI (83023626240 / 79115059200 : ℚ) = _
  have hp := rationalPoint 10557 10060 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83023626240 / 79115059200 : ℚ) = 10557/10060 by norm_num,
    logI, hp]
  rfl

theorem w0501_exact : logarithmicWidth 79115059200 86932193280 =
    ⟨113911263525216643581490,113911263525216643581557⟩ := by
  change logI (86932193280 / 79115059200 : ℚ) = _
  have hp := rationalPoint 5527 5030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86932193280 / 79115059200 : ℚ) = 5527/5030 by norm_num,
    logI, hp]
  rfl

theorem w0502_exact : logarithmicWidth 79115059200 94749327360 =
    ⟨218007414159968829239376,218007414159968829239441⟩ := by
  change logI (94749327360 / 79115059200 : ℚ) = _
  have hp := rationalPoint 3012 2515 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94749327360 / 79115059200 : ℚ) = 3012/2515 by norm_num,
    logI, hp]
  rfl

theorem w0503_exact : logarithmicWidth 79115550720 79296921600 =
    ⟨2768267325864377791970,2768267325864377792035⟩ := by
  change logI (79296921600 / 79115550720 : ℚ) = _
  have hp := rationalPoint 161330 160961 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79296921600 / 79115550720 : ℚ) = 161330/160961 by norm_num,
    logI, hp]
  rfl

theorem w0504_exact : logarithmicWidth 79296921600 79478292480 =
    ⟨2761942868723528363988,2761942868723528364055⟩ := by
  change logI (79478292480 / 79296921600 : ℚ) = _
  have hp := rationalPoint 161699 161330 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79478292480 / 79296921600 : ℚ) = 161699/161330 by norm_num,
    logI, hp]
  rfl

theorem w0505_exact : logarithmicWidth 79296921600 79659663360 =
    ⟨5517590112493839408376,5517590112493839408443⟩ := by
  change logI (79659663360 / 79296921600 : ℚ) = _
  have hp := rationalPoint 81034 80665 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79659663360 / 79296921600 : ℚ) = 81034/80665 by norm_num,
    logI, hp]
  rfl

theorem w0506_exact : logarithmicWidth 79478292480 79659663360 =
    ⟨2755647243770311044384,2755647243770311044449⟩ := by
  change logI (79659663360 / 79478292480 : ℚ) = _
  have hp := rationalPoint 162068 161699 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79659663360 / 79478292480 : ℚ) = 162068/161699 by norm_num,
    logI, hp]
  rfl

theorem w0507_exact : logarithmicWidth 79603630080 80092200960 =
    ⟨7397159844308127442076,7397159844308127442143⟩ := by
  change logI (80092200960 / 79603630080 : ℚ) = _
  have hp := rationalPoint 81474 80977 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80092200960 / 79603630080 : ℚ) = 81474/80977 by norm_num,
    logI, hp]
  rfl

theorem w0508_exact : logarithmicWidth 79659663360 79841034240 =
    ⟨2749380254291042381212,2749380254291042381277⟩ := by
  change logI (79841034240 / 79659663360 : ℚ) = _
  have hp := rationalPoint 162437 162068 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79841034240 / 79659663360 : ℚ) = 162437/162068 by norm_num,
    logI, hp]
  rfl

theorem w0509_exact : logarithmicWidth 79659663360 80022405120 =
    ⟨5492521959648515717416,5492521959648515717483⟩ := by
  change logI (80022405120 / 79659663360 : ℚ) = _
  have hp := rationalPoint 81403 81034 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80022405120 / 79659663360 : ℚ) = 81403/81034 by norm_num,
    logI, hp]
  rfl

theorem w0510_exact : logarithmicWidth 79659663360 80385146880 =
    ⟨10960202521675714766882,10960202521675714766947⟩ := by
  change logI (80385146880 / 79659663360 : ℚ) = _
  have hp := rationalPoint 40886 40517 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80385146880 / 79659663360 : ℚ) = 40886/40517 by norm_num,
    logI, hp]
  rfl

theorem w0511_exact : logarithmicWidth 79841034240 80022405120 =
    ⟨2743141705357473336202,2743141705357473336269⟩ := by
  change logI (80022405120 / 79841034240 : ℚ) = _
  have hp := rationalPoint 162806 162437 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80022405120 / 79841034240 : ℚ) = 162806/162437 by norm_num,
    logI, hp]
  rfl

theorem w0512_exact : logarithmicWidth 79847915520 80092200960 =
    ⟨3692922225098169168224,3692922225098169168291⟩ := by
  change logI (80092200960 / 79847915520 : ℚ) = _
  have hp := rationalPoint 162948 162451 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80092200960 / 79847915520 : ℚ) = 162948/162451 by norm_num,
    logI, hp]
  rfl

theorem w0513_exact : logarithmicWidth 80022405120 80203776000 =
    ⟨2736931403806578689778,2736931403806578689845⟩ := by
  change logI (80203776000 / 80022405120 : ℚ) = _
  have hp := rationalPoint 163175 162806 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80203776000 / 80022405120 : ℚ) = 163175/162806 by norm_num,
    logI, hp]
  rfl

theorem w0514_exact : logarithmicWidth 80022405120 80385146880 =
    ⟨5467680562027199049460,5467680562027199049527⟩ := by
  change logI (80385146880 / 80022405120 : ℚ) = _
  have hp := rationalPoint 81772 81403 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80385146880 / 80022405120 : ℚ) = 81772/81403 by norm_num,
    logI, hp]
  rfl

theorem w0515_exact : logarithmicWidth 80092200960 80580771840 =
    ⟨7352173320716597111908,7352173320716597111973⟩ := by
  change logI (80580771840 / 80092200960 : ℚ) = _
  have hp := rationalPoint 81971 81474 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80580771840 / 80092200960 : ℚ) = 81971/81474 by norm_num,
    logI, hp]
  rfl

theorem w0516_exact : logarithmicWidth 80092200960 81069342720 =
    ⟨14659903991441347285012,14659903991441347285077⟩ := by
  change logI (81069342720 / 80092200960 : ℚ) = _
  have hp := rationalPoint 41234 40737 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81069342720 / 80092200960 : ℚ) = 41234/40737 by norm_num,
    logI, hp]
  rfl

theorem w0517_exact : logarithmicWidth 80203776000 80385146880 =
    ⟨2730749158220620359678,2730749158220620359745⟩ := by
  change logI (80385146880 / 80203776000 : ℚ) = _
  have hp := rationalPoint 163544 163175 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80385146880 / 80203776000 : ℚ) = 163544/163175 by norm_num,
    logI, hp]
  rfl

theorem w0518_exact : logarithmicWidth 80336486400 80580771840 =
    ⟨3670497569576256766472,3670497569576256766537⟩ := by
  change logI (80580771840 / 80336486400 : ℚ) = _
  have hp := rationalPoint 163942 163445 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80580771840 / 80336486400 : ℚ) = 163942/163445 by norm_num,
    logI, hp]
  rfl

theorem w0519_exact : logarithmicWidth 80385146880 80566517760 =
    ⟨2724594778907480311884,2724594778907480311949⟩ := by
  change logI (80566517760 / 80385146880 : ℚ) = _
  have hp := rationalPoint 163913 163544 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80566517760 / 80385146880 : ℚ) = 163913/163544 by norm_num,
    logI, hp]
  rfl

theorem w0520_exact : logarithmicWidth 80385146880 80747888640 =
    ⟨5443062856788739132176,5443062856788739132243⟩ := by
  change logI (80747888640 / 80385146880 : ℚ) = _
  have hp := rationalPoint 82141 81772 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80747888640 / 80385146880 : ℚ) = 82141/81772 by norm_num,
    logI, hp]
  rfl

theorem w0521_exact : logarithmicWidth 80385146880 81110630400 =
    ⟨10861728692794350915326,10861728692794350915393⟩ := by
  change logI (81110630400 / 80385146880 : ℚ) = _
  have hp := rationalPoint 41255 40886 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81110630400 / 80385146880 : ℚ) = 41255/40886 by norm_num,
    logI, hp]
  rfl

theorem w0522_exact : logarithmicWidth 80566517760 80747888640 =
    ⟨2718468077881258820292,2718468077881258820357⟩ := by
  change logI (80747888640 / 80566517760 : ℚ) = _
  have hp := rationalPoint 164282 163913 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80747888640 / 80566517760 : ℚ) = 164282/163913 by norm_num,
    logI, hp]
  rfl

theorem w0523_exact : logarithmicWidth 80580771840 81069342720 =
    ⟨7307730670724750173094,7307730670724750173161⟩ := by
  change logI (81069342720 / 80580771840 : ℚ) = _
  have hp := rationalPoint 82468 81971 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81069342720 / 80580771840 : ℚ) = 82468/81971 by norm_num,
    logI, hp]
  rfl

theorem w0524_exact : logarithmicWidth 80747888640 80929259520 =
    ⟨2712368868843133907708,2712368868843133907773⟩ := by
  change logI (80929259520 / 80747888640 : ℚ) = _
  have hp := rationalPoint 164651 164282 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (80929259520 / 80747888640 : ℚ) = 164651/164282 by norm_num,
    logI, hp]
  rfl

theorem w0525_exact : logarithmicWidth 80747888640 81110630400 =
    ⟨5418665836005611783146,5418665836005611783211⟩ := by
  change logI (81110630400 / 80747888640 : ℚ) = _
  have hp := rationalPoint 82510 82141 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81110630400 / 80747888640 : ℚ) = 82510/82141 by norm_num,
    logI, hp]
  rfl

theorem w0526_exact : logarithmicWidth 80825057280 81069342720 =
    ⟨3648343610478167916892,3648343610478167916959⟩ := by
  change logI (81069342720 / 80825057280 : ℚ) = _
  have hp := rationalPoint 164936 164439 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81069342720 / 80825057280 : ℚ) = 164936/164439 by norm_num,
    logI, hp]
  rfl

theorem w0527_exact : logarithmicWidth 80929259520 81110630400 =
    ⟨2706296967162477875432,2706296967162477875499⟩ := by
  change logI (81110630400 / 80929259520 : ℚ) = _
  have hp := rationalPoint 165020 164651 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81110630400 / 80929259520 : ℚ) = 165020/164651 by norm_num,
    logI, hp]
  rfl

theorem w0528_exact : logarithmicWidth 81069342720 81557913600 =
    ⟨7263822090661191978852,7263822090661191978917⟩ := by
  change logI (81557913600 / 81069342720 : ℚ) = _
  have hp := rationalPoint 82965 82468 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81557913600 / 81069342720 : ℚ) = 82965/82468 by norm_num,
    logI, hp]
  rfl

theorem w0529_exact : logarithmicWidth 81069342720 82046484480 =
    ⟨14484260101732426750776,14484260101732426750841⟩ := by
  change logI (82046484480 / 81069342720 : ℚ) = _
  have hp := rationalPoint 41731 41234 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82046484480 / 81069342720 : ℚ) = 41731/41234 by norm_num,
    logI, hp]
  rfl

theorem w0530_exact : logarithmicWidth 81069342720 83023626240 =
    ⟨28797035396601474186376,28797035396601474186441⟩ := by
  change logI (83023626240 / 81069342720 : ℚ) = _
  have hp := rationalPoint 21114 20617 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83023626240 / 81069342720 : ℚ) = 21114/20617 by norm_num,
    logI, hp]
  rfl

theorem w0531_exact : logarithmicWidth 81110630400 81292001280 =
    ⟨2700252189858226901762,2700252189858226901827⟩ := by
  change logI (81292001280 / 81110630400 : ℚ) = _
  have hp := rationalPoint 165389 165020 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81292001280 / 81110630400 : ℚ) = 165389/165020 by norm_num,
    logI, hp]
  rfl

theorem w0532_exact : logarithmicWidth 81110630400 81473372160 =
    ⟨5394486545438726663182,5394486545438726663249⟩ := by
  change logI (81473372160 / 81110630400 : ℚ) = _
  have hp := rationalPoint 82879 82510 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81473372160 / 81110630400 : ℚ) = 82879/82510 by norm_num,
    logI, hp]
  rfl

theorem w0533_exact : logarithmicWidth 81110630400 81836113920 =
    ⟨10765008628783618723782,10765008628783618723849⟩ := by
  change logI (81836113920 / 81110630400 : ℚ) = _
  have hp := rationalPoint 41624 41255 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81836113920 / 81110630400 : ℚ) = 41624/41255 by norm_num,
    logI, hp]
  rfl

theorem w0534_exact : logarithmicWidth 81292001280 81473372160 =
    ⟨2694234355580499761420,2694234355580499761485⟩ := by
  change logI (81473372160 / 81292001280 : ℚ) = _
  have hp := rationalPoint 165758 165389 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81473372160 / 81292001280 : ℚ) = 165758/165389 by norm_num,
    logI, hp]
  rfl

theorem w0535_exact : logarithmicWidth 81473372160 81654743040 =
    ⟨2688243284592461788274,2688243284592461788339⟩ := by
  change logI (81654743040 / 81473372160 : ℚ) = _
  have hp := rationalPoint 166127 165758 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81654743040 / 81473372160 : ℚ) = 166127/165758 by norm_num,
    logI, hp]
  rfl

theorem w0536_exact : logarithmicWidth 81473372160 81836113920 =
    ⟨5370522083344892060600,5370522083344892060665⟩ := by
  change logI (81836113920 / 81473372160 : ℚ) = _
  have hp := rationalPoint 83248 82879 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81836113920 / 81473372160 : ℚ) = 83248/82879 by norm_num,
    logI, hp]
  rfl

theorem w0537_exact : logarithmicWidth 81557913600 82046484480 =
    ⟨7220438011071234771920,7220438011071234771987⟩ := by
  change logI (82046484480 / 81557913600 : ℚ) = _
  have hp := rationalPoint 83462 82965 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82046484480 / 81557913600 : ℚ) = 83462/82965 by norm_num,
    logI, hp]
  rfl

theorem w0538_exact : logarithmicWidth 81654743040 81836113920 =
    ⟨2682278798752430272320,2682278798752430272385⟩ := by
  change logI (81836113920 / 81654743040 : ℚ) = _
  have hp := rationalPoint 166496 166127 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (81836113920 / 81654743040 : ℚ) = 166496/166127 by norm_num,
    logI, hp]
  rfl

theorem w0539_exact : logarithmicWidth 81802199040 82046484480 =
    ⟨3604828409320325153440,3604828409320325153507⟩ := by
  change logI (82046484480 / 81802199040 : ℚ) = _
  have hp := rationalPoint 166924 166427 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82046484480 / 81802199040 : ℚ) = 166924/166427 by norm_num,
    logI, hp]
  rfl

theorem w0540_exact : logarithmicWidth 81836113920 82017484800 =
    ⟨2676340721496217549512,2676340721496217549579⟩ := by
  change logI (82017484800 / 81836113920 : ℚ) = _
  have hp := rationalPoint 166865 166496 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82017484800 / 81836113920 : ℚ) = 166865/166496 by norm_num,
    logI, hp]
  rfl

theorem w0541_exact : logarithmicWidth 81836113920 82198855680 =
    ⟨5346769599315925658714,5346769599315925658779⟩ := by
  change logI (82198855680 / 81836113920 : ℚ) = _
  have hp := rationalPoint 83617 83248 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82198855680 / 81836113920 : ℚ) = 83617/83248 by norm_num,
    logI, hp]
  rfl

theorem w0542_exact : logarithmicWidth 81836113920 82561597440 =
    ⟨10669995892464361513612,10669995892464361513679⟩ := by
  change logI (82561597440 / 81836113920 : ℚ) = _
  have hp := rationalPoint 41993 41624 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82561597440 / 81836113920 : ℚ) = 41993/41624 by norm_num,
    logI, hp]
  rfl

theorem w0543_exact : logarithmicWidth 82017484800 82198855680 =
    ⟨2670428877819708109196,2670428877819708109263⟩ := by
  change logI (82198855680 / 82017484800 : ℚ) = _
  have hp := rationalPoint 167234 166865 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82198855680 / 82017484800 : ℚ) = 167234/166865 by norm_num,
    logI, hp]
  rfl

#print axioms w0416_exact
#print axioms w0417_exact
#print axioms w0418_exact
#print axioms w0419_exact
#print axioms w0420_exact
#print axioms w0421_exact
#print axioms w0422_exact
#print axioms w0423_exact
#print axioms w0424_exact
#print axioms w0425_exact
#print axioms w0426_exact
#print axioms w0427_exact
#print axioms w0428_exact
#print axioms w0429_exact
#print axioms w0430_exact
#print axioms w0431_exact
#print axioms w0432_exact
#print axioms w0433_exact
#print axioms w0434_exact
#print axioms w0435_exact
#print axioms w0436_exact
#print axioms w0437_exact
#print axioms w0438_exact
#print axioms w0439_exact
#print axioms w0440_exact
#print axioms w0441_exact
#print axioms w0442_exact
#print axioms w0443_exact
#print axioms w0444_exact
#print axioms w0445_exact
#print axioms w0446_exact
#print axioms w0447_exact
#print axioms w0448_exact
#print axioms w0449_exact
#print axioms w0450_exact
#print axioms w0451_exact
#print axioms w0452_exact
#print axioms w0453_exact
#print axioms w0454_exact
#print axioms w0455_exact
#print axioms w0456_exact
#print axioms w0457_exact
#print axioms w0458_exact
#print axioms w0459_exact
#print axioms w0460_exact
#print axioms w0461_exact
#print axioms w0462_exact
#print axioms w0463_exact
#print axioms w0464_exact
#print axioms w0465_exact
#print axioms w0466_exact
#print axioms w0467_exact
#print axioms w0468_exact
#print axioms w0469_exact
#print axioms w0470_exact
#print axioms w0471_exact
#print axioms w0472_exact
#print axioms w0473_exact
#print axioms w0474_exact
#print axioms w0475_exact
#print axioms w0476_exact
#print axioms w0477_exact
#print axioms w0478_exact
#print axioms w0479_exact
#print axioms w0480_exact
#print axioms w0481_exact
#print axioms w0482_exact
#print axioms w0483_exact
#print axioms w0484_exact
#print axioms w0485_exact
#print axioms w0486_exact
#print axioms w0487_exact
#print axioms w0488_exact
#print axioms w0489_exact
#print axioms w0490_exact
#print axioms w0491_exact
#print axioms w0492_exact
#print axioms w0493_exact
#print axioms w0494_exact
#print axioms w0495_exact
#print axioms w0496_exact
#print axioms w0497_exact
#print axioms w0498_exact
#print axioms w0499_exact
#print axioms w0500_exact
#print axioms w0501_exact
#print axioms w0502_exact
#print axioms w0503_exact
#print axioms w0504_exact
#print axioms w0505_exact
#print axioms w0506_exact
#print axioms w0507_exact
#print axioms w0508_exact
#print axioms w0509_exact
#print axioms w0510_exact
#print axioms w0511_exact
#print axioms w0512_exact
#print axioms w0513_exact
#print axioms w0514_exact
#print axioms w0515_exact
#print axioms w0516_exact
#print axioms w0517_exact
#print axioms w0518_exact
#print axioms w0519_exact
#print axioms w0520_exact
#print axioms w0521_exact
#print axioms w0522_exact
#print axioms w0523_exact
#print axioms w0524_exact
#print axioms w0525_exact
#print axioms w0526_exact
#print axioms w0527_exact
#print axioms w0528_exact
#print axioms w0529_exact
#print axioms w0530_exact
#print axioms w0531_exact
#print axioms w0532_exact
#print axioms w0533_exact
#print axioms w0534_exact
#print axioms w0535_exact
#print axioms w0536_exact
#print axioms w0537_exact
#print axioms w0538_exact
#print axioms w0539_exact
#print axioms w0540_exact
#print axioms w0541_exact
#print axioms w0542_exact
#print axioms w0543_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0416To0543
