import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 800 through 927.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0800To0927

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0800_exact : logarithmicWidth 91817902080 92795043840 =
    ⟨12797617509316652279710,12797617509316652279775⟩ := by
  change logI (92795043840 / 91817902080 : ℚ) = _
  have hp := rationalPoint 47198 46701 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92795043840 / 91817902080 : ℚ) = 47198/46701 by norm_num,
    logI, hp]
  rfl

theorem w0801_exact : logarithmicWidth 91902197760 91992883200 =
    ⟨1192331825231072424944,1192331825231072425011⟩ := by
  change logI (91992883200 / 91902197760 : ℚ) = _
  have hp := rationalPoint 374320 373951 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91992883200 / 91902197760 : ℚ) = 374320/373951 by norm_num,
    logI, hp]
  rfl

theorem w0802_exact : logarithmicWidth 91992883200 92083568640 =
    ⟨1191157018213442301912,1191157018213442301977⟩ := by
  change logI (92083568640 / 91992883200 : ℚ) = _
  have hp := rationalPoint 374689 374320 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92083568640 / 91992883200 : ℚ) = 374689/374320 by norm_num,
    logI, hp]
  rfl

theorem w0803_exact : logarithmicWidth 91992883200 92174254080 =
    ⟨2381141542210210619686,2381141542210210619751⟩ := by
  change logI (92174254080 / 91992883200 : ℚ) = _
  have hp := rationalPoint 187529 187160 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92174254080 / 91992883200 : ℚ) = 187529/187160 by norm_num,
    logI, hp]
  rfl

theorem w0804_exact : logarithmicWidth 91992883200 92355624960 =
    ⟨4757602324669469222800,4757602324669469222865⟩ := by
  change logI (92355624960 / 91992883200 : ℚ) = _
  have hp := rationalPoint 93949 93580 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92355624960 / 91992883200 : ℚ) = 93949/93580 by norm_num,
    logI, hp]
  rfl

theorem w0805_exact : logarithmicWidth 91992883200 92718366720 =
    ⟨9496554968166157211164,9496554968166157211231⟩ := by
  change logI (92718366720 / 91992883200 : ℚ) = _
  have hp := rationalPoint 47159 46790 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92718366720 / 91992883200 : ℚ) = 47159/46790 by norm_num,
    logI, hp]
  rfl

theorem w0806_exact : logarithmicWidth 92083568640 92174254080 =
    ⟨1189984523996768317768,1189984523996768317833⟩ := by
  change logI (92174254080 / 92083568640 : ℚ) = _
  have hp := rationalPoint 375058 374689 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92174254080 / 92083568640 : ℚ) = 375058/374689 by norm_num,
    logI, hp]
  rfl

theorem w0807_exact : logarithmicWidth 92174254080 92264939520 =
    ⟨1188814335758072038750,1188814335758072038817⟩ := by
  change logI (92264939520 / 92174254080 : ℚ) = _
  have hp := rationalPoint 375427 375058 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92264939520 / 92174254080 : ℚ) = 375427/375058 by norm_num,
    logI, hp]
  rfl

theorem w0808_exact : logarithmicWidth 92174254080 92355624960 =
    ⟨2376460782459258603114,2376460782459258603181⟩ := by
  change logI (92355624960 / 92174254080 : ℚ) = _
  have hp := rationalPoint 187898 187529 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92355624960 / 92174254080 : ℚ) = 187898/187529 by norm_num,
    logI, hp]
  rfl

theorem w0809_exact : logarithmicWidth 92264939520 92355624960 =
    ⟨1187646446701186564358,1187646446701186564425⟩ := by
  change logI (92355624960 / 92264939520 : ℚ) = _
  have hp := rationalPoint 375796 375427 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92355624960 / 92264939520 : ℚ) = 375796/375427 by norm_num,
    logI, hp]
  rfl

theorem w0810_exact : logarithmicWidth 92306472960 92795043840 =
    ⟨6381874480596900160140,6381874480596900160207⟩ := by
  change logI (92795043840 / 92306472960 : ℚ) = _
  have hp := rationalPoint 94396 93899 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92795043840 / 92306472960 : ℚ) = 94396/93899 by norm_num,
    logI, hp]
  rfl

theorem w0811_exact : logarithmicWidth 92355624960 92446310400 =
    ⟨1186480850056624958558,1186480850056624958625⟩ := by
  change logI (92446310400 / 92355624960 : ℚ) = _
  have hp := rationalPoint 376165 375796 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92446310400 / 92355624960 : ℚ) = 376165/375796 by norm_num,
    logI, hp]
  rfl

theorem w0812_exact : logarithmicWidth 92355624960 92536995840 =
    ⟨2371798389138074413536,2371798389138074413603⟩ := by
  change logI (92536995840 / 92355624960 : ℚ) = _
  have hp := rationalPoint 188267 187898 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92536995840 / 92355624960 : ℚ) = 188267/187898 by norm_num,
    logI, hp]
  rfl

theorem w0813_exact : logarithmicWidth 92355624960 92718366720 =
    ⟨4738952643496687988360,4738952643496687988427⟩ := by
  change logI (92718366720 / 92355624960 : ℚ) = _
  have hp := rationalPoint 94318 93949 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92718366720 / 92355624960 : ℚ) = 94318/93949 by norm_num,
    logI, hp]
  rfl

theorem w0814_exact : logarithmicWidth 92446310400 92536995840 =
    ⟨1185317539081449454978,1185317539081449455043⟩ := by
  change logI (92536995840 / 92446310400 : ℚ) = _
  have hp := rationalPoint 376534 376165 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92536995840 / 92446310400 : ℚ) = 376534/376165 by norm_num,
    logI, hp]
  rfl

theorem w0815_exact : logarithmicWidth 92536995840 92627681280 =
    ⟨1184156507059141430786,1184156507059141430851⟩ := by
  change logI (92627681280 / 92536995840 : ℚ) = _
  have hp := rationalPoint 376903 376534 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92627681280 / 92536995840 : ℚ) = 376903/376534 by norm_num,
    logI, hp]
  rfl

theorem w0816_exact : logarithmicWidth 92536995840 92718366720 =
    ⟨2367154254358613574818,2367154254358613574883⟩ := by
  change logI (92718366720 / 92536995840 : ℚ) = _
  have hp := rationalPoint 188636 188267 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92718366720 / 92536995840 : ℚ) = 188636/188267 by norm_num,
    logI, hp]
  rfl

theorem w0817_exact : logarithmicWidth 92627681280 92718366720 =
    ⟨1182997747299472144030,1182997747299472144095⟩ := by
  change logI (92718366720 / 92627681280 : ℚ) = _
  have hp := rationalPoint 377272 376903 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92718366720 / 92627681280 : ℚ) = 377272/376903 by norm_num,
    logI, hp]
  rfl

theorem w0818_exact : logarithmicWidth 92718366720 92809052160 =
    ⟨1181841253138374229126,1181841253138374229193⟩ := by
  change logI (92809052160 / 92718366720 : ℚ) = _
  have hp := rationalPoint 377641 377272 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92809052160 / 92718366720 : ℚ) = 377641/377272 by norm_num,
    logI, hp]
  rfl

theorem w0819_exact : logarithmicWidth 92718366720 92899737600 =
    ⟨2362528271076188174538,2362528271076188174605⟩ := by
  change logI (92899737600 / 92718366720 : ℚ) = _
  have hp := rationalPoint 189005 188636 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92899737600 / 92718366720 : ℚ) = 189005/188636 by norm_num,
    logI, hp]
  rfl

theorem w0820_exact : logarithmicWidth 92718366720 93081108480 =
    ⟨4720448604157430502652,4720448604157430502717⟩ := by
  change logI (93081108480 / 92718366720 : ℚ) = _
  have hp := rationalPoint 94687 94318 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93081108480 / 92718366720 : ℚ) = 94687/94318 by norm_num,
    logI, hp]
  rfl

theorem w0821_exact : logarithmicWidth 92718366720 93443850240 =
    ⟨9422537111391204008652,9422537111391204008717⟩ := by
  change logI (93443850240 / 92718366720 : ℚ) = _
  have hp := rationalPoint 47528 47159 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93443850240 / 92718366720 : ℚ) = 47528/47159 by norm_num,
    logI, hp]
  rfl

theorem w0822_exact : logarithmicWidth 92795043840 93283614720 =
    ⟨6348361637984131849102,6348361637984131849167⟩ := by
  change logI (93283614720 / 92795043840 : ℚ) = _
  have hp := rationalPoint 94893 94396 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93283614720 / 92795043840 : ℚ) = 94893/94396 by norm_num,
    logI, hp]
  rfl

theorem w0823_exact : logarithmicWidth 92795043840 93772185600 =
    ⟨12663560564413021801228,12663560564413021801293⟩ := by
  change logI (93772185600 / 92795043840 : ℚ) = _
  have hp := rationalPoint 47695 47198 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93772185600 / 92795043840 : ℚ) = 47695/47198 by norm_num,
    logI, hp]
  rfl

theorem w0824_exact : logarithmicWidth 92795043840 94749327360 =
    ⟨25195843626828765937160,25195843626828765937225⟩ := by
  change logI (94749327360 / 92795043840 : ℚ) = _
  have hp := rationalPoint 24096 23599 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94749327360 / 92795043840 : ℚ) = 24096/23599 by norm_num,
    logI, hp]
  rfl

theorem w0825_exact : logarithmicWidth 92809052160 92899737600 =
    ⟨1180687017937813945408,1180687017937813945475⟩ := by
  change logI (92899737600 / 92809052160 : ℚ) = _
  have hp := rationalPoint 378010 377641 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92899737600 / 92809052160 : ℚ) = 378010/377641 by norm_num,
    logI, hp]
  rfl

theorem w0826_exact : logarithmicWidth 92899737600 92990423040 =
    ⟨1179535035085664173516,1179535035085664173581⟩ := by
  change logI (92990423040 / 92899737600 : ℚ) = _
  have hp := rationalPoint 378379 378010 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (92990423040 / 92899737600 : ℚ) = 378379/378010 by norm_num,
    logI, hp]
  rfl

theorem w0827_exact : logarithmicWidth 92899737600 93081108480 =
    ⟨2357920333081242328110,2357920333081242328175⟩ := by
  change logI (93081108480 / 92899737600 : ℚ) = _
  have hp := rationalPoint 189374 189005 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93081108480 / 92899737600 : ℚ) = 189374/189005 by norm_num,
    logI, hp]
  rfl

theorem w0828_exact : logarithmicWidth 92990423040 93081108480 =
    ⟨1178385297995578154592,1178385297995578154657⟩ := by
  change logI (93081108480 / 92990423040 : ℚ) = _
  have hp := rationalPoint 378748 378379 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93081108480 / 92990423040 : ℚ) = 378748/378379 by norm_num,
    logI, hp]
  rfl

theorem w0829_exact : logarithmicWidth 93081108480 93171793920 =
    ⟨1177237800106863967144,1177237800106863967211⟩ := by
  change logI (93171793920 / 93081108480 : ℚ) = _
  have hp := rationalPoint 379117 378748 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93171793920 / 93081108480 : ℚ) = 379117/378748 by norm_num,
    logI, hp]
  rfl

theorem w0830_exact : logarithmicWidth 93081108480 93262479360 =
    ⟨2353330334991223703792,2353330334991223703859⟩ := by
  change logI (93262479360 / 93081108480 : ℚ) = _
  have hp := rationalPoint 189743 189374 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93262479360 / 93081108480 : ℚ) = 189743/189374 by norm_num,
    logI, hp]
  rfl

theorem w0831_exact : logarithmicWidth 93081108480 93443850240 =
    ⟨4702088507233773505996,4702088507233773506063⟩ := by
  change logI (93443850240 / 93081108480 : ℚ) = _
  have hp := rationalPoint 95056 94687 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93443850240 / 93081108480 : ℚ) = 95056/94687 by norm_num,
    logI, hp]
  rfl

theorem w0832_exact : logarithmicWidth 93171793920 93262479360 =
    ⟨1176092534884359736644,1176092534884359736711⟩ := by
  change logI (93262479360 / 93171793920 : ℚ) = _
  have hp := rationalPoint 379486 379117 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93262479360 / 93171793920 : ℚ) = 379486/379117 by norm_num,
    logI, hp]
  rfl

theorem w0833_exact : logarithmicWidth 93262479360 93353164800 =
    ⟨1174949495818309572766,1174949495818309572831⟩ := by
  change logI (93353164800 / 93262479360 : ℚ) = _
  have hp := rationalPoint 379855 379486 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93353164800 / 93262479360 : ℚ) = 379855/379486 by norm_num,
    logI, hp]
  rfl

theorem w0834_exact : logarithmicWidth 93262479360 93443850240 =
    ⟨2348758172242549802200,2348758172242549802265⟩ := by
  change logI (93443850240 / 93262479360 : ℚ) = _
  have hp := rationalPoint 190112 189743 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93443850240 / 93262479360 : ℚ) = 190112/189743 by norm_num,
    logI, hp]
  rfl

theorem w0835_exact : logarithmicWidth 93283614720 93772185600 =
    ⟨6315198926428889952118,6315198926428889952185⟩ := by
  change logI (93772185600 / 93283614720 : ℚ) = _
  have hp := rationalPoint 95390 94893 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93772185600 / 93283614720 : ℚ) = 95390/94893 by norm_num,
    logI, hp]
  rfl

theorem w0836_exact : logarithmicWidth 93314088960 95520030720 =
    ⟨28246391865174410355724,28246391865174410355791⟩ := by
  change logI (95520030720 / 93314088960 : ℚ) = _
  have hp := rationalPoint 24292 23731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95520030720 / 93314088960 : ℚ) = 24292/23731 by norm_num,
    logI, hp]
  rfl

theorem w0837_exact : logarithmicWidth 93353164800 93443850240 =
    ⟨1173808676424240229430,1173808676424240229497⟩ := by
  change logI (93443850240 / 93353164800 : ℚ) = _
  have hp := rationalPoint 380224 379855 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93443850240 / 93353164800 : ℚ) = 380224/379855 by norm_num,
    logI, hp]
  rfl

theorem w0838_exact : logarithmicWidth 93443850240 93534535680 =
    ⟨1172670070242838482666,1172670070242838482731⟩ := by
  change logI (93534535680 / 93443850240 : ℚ) = _
  have hp := rationalPoint 380593 380224 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93534535680 / 93443850240 : ℚ) = 380593/380224 by norm_num,
    logI, hp]
  rfl

theorem w0839_exact : logarithmicWidth 93443850240 93625221120 =
    ⟨2344203741082667704136,2344203741082667704203⟩ := by
  change logI (93625221120 / 93443850240 : ℚ) = _
  have hp := rationalPoint 190481 190112 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93625221120 / 93443850240 : ℚ) = 190481/190112 by norm_num,
    logI, hp]
  rfl

theorem w0840_exact : logarithmicWidth 93443850240 93806592000 =
    ⟨4683870679644873724660,4683870679644873724725⟩ := by
  change logI (93806592000 / 93443850240 : ℚ) = _
  have hp := rationalPoint 95425 95056 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93806592000 / 93443850240 : ℚ) = 95425/95056 by norm_num,
    logI, hp]
  rfl

theorem w0841_exact : logarithmicWidth 93443850240 94169333760 =
    ⟨9349664153783604673294,9349664153783604673361⟩ := by
  change logI (94169333760 / 93443850240 : ℚ) = _
  have hp := rationalPoint 47897 47528 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94169333760 / 93443850240 : ℚ) = 47897/47528 by norm_num,
    logI, hp]
  rfl

theorem w0842_exact : logarithmicWidth 93534535680 93625221120 =
    ⟨1171533670839829221464,1171533670839829221529⟩ := by
  change logI (93625221120 / 93534535680 : ℚ) = _
  have hp := rationalPoint 380962 380593 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93625221120 / 93534535680 : ℚ) = 380962/380593 by norm_num,
    logI, hp]
  rfl

theorem w0843_exact : logarithmicWidth 93625221120 93715906560 =
    ⟨1170399471805854246754,1170399471805854246819⟩ := by
  change logI (93715906560 / 93625221120 : ℚ) = _
  have hp := rationalPoint 381331 380962 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93715906560 / 93625221120 : ℚ) = 381331/380962 by norm_num,
    logI, hp]
  rfl

theorem w0844_exact : logarithmicWidth 93625221120 93806592000 =
    ⟨2339666938562206020520,2339666938562206020587⟩ := by
  change logI (93806592000 / 93625221120 : ℚ) = _
  have hp := rationalPoint 190850 190481 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93806592000 / 93625221120 : ℚ) = 190850/190481 by norm_num,
    logI, hp]
  rfl

theorem w0845_exact : logarithmicWidth 93715906560 93806592000 =
    ⟨1169267466756351773764,1169267466756351773829⟩ := by
  change logI (93806592000 / 93715906560 : ℚ) = _
  have hp := rationalPoint 381700 381331 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93806592000 / 93715906560 : ℚ) = 381700/381331 by norm_num,
    logI, hp]
  rfl

theorem w0846_exact : logarithmicWidth 93772185600 94260756480 =
    ⟨6282380887353894426528,6282380887353894426593⟩ := by
  change logI (94260756480 / 93772185600 : ℚ) = _
  have hp := rationalPoint 95887 95390 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94260756480 / 93772185600 : ℚ) = 95887/95390 by norm_num,
    logI, hp]
  rfl

theorem w0847_exact : logarithmicWidth 93772185600 94749327360 =
    ⟨12532283062415744135928,12532283062415744135993⟩ := by
  change logI (94749327360 / 93772185600 : ℚ) = _
  have hp := rationalPoint 48192 47695 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94749327360 / 93772185600 : ℚ) = 48192/47695 by norm_num,
    logI, hp]
  rfl

theorem w0848_exact : logarithmicWidth 93806592000 93897277440 =
    ⟨1168137649331436632946,1168137649331436633013⟩ := by
  change logI (93897277440 / 93806592000 : ℚ) = _
  have hp := rationalPoint 382069 381700 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93897277440 / 93806592000 : ℚ) = 382069/381700 by norm_num,
    logI, hp]
  rfl

theorem w0849_exact : logarithmicWidth 93806592000 93987962880 =
    ⟨2335147662527217797734,2335147662527217797801⟩ := by
  change logI (93987962880 / 93806592000 : ℚ) = _
  have hp := rationalPoint 191219 190850 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93987962880 / 93806592000 : ℚ) = 191219/190850 by norm_num,
    logI, hp]
  rfl

theorem w0850_exact : logarithmicWidth 93806592000 94169333760 =
    ⟨4665793474138730948636,4665793474138730948701⟩ := by
  change logI (94169333760 / 93806592000 : ℚ) = _
  have hp := rationalPoint 95794 95425 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94169333760 / 93806592000 : ℚ) = 95794/95425 by norm_num,
    logI, hp]
  rfl

theorem w0851_exact : logarithmicWidth 93897277440 93987962880 =
    ⟨1167010013195781164786,1167010013195781164853⟩ := by
  change logI (93987962880 / 93897277440 : ℚ) = _
  have hp := rationalPoint 382438 382069 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (93987962880 / 93897277440 : ℚ) = 382438/382069 by norm_num,
    logI, hp]
  rfl

theorem w0852_exact : logarithmicWidth 93987962880 94078648320 =
    ⟨1165884552038496803804,1165884552038496803871⟩ := by
  change logI (94078648320 / 93987962880 : ℚ) = _
  have hp := rationalPoint 382807 382438 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94078648320 / 93987962880 : ℚ) = 382807/382438 by norm_num,
    logI, hp]
  rfl

theorem w0853_exact : logarithmicWidth 93987962880 94169333760 =
    ⟨2330645811611513150896,2330645811611513150963⟩ := by
  change logI (94169333760 / 93987962880 : ℚ) = _
  have hp := rationalPoint 191588 191219 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94169333760 / 93987962880 : ℚ) = 191588/191219 by norm_num,
    logI, hp]
  rfl

theorem w0854_exact : logarithmicWidth 94078648320 94169333760 =
    ⟨1164761259573016347090,1164761259573016347155⟩ := by
  change logI (94169333760 / 94078648320 : ℚ) = _
  have hp := rationalPoint 383176 382807 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94169333760 / 94078648320 : ℚ) = 383176/382807 by norm_num,
    logI, hp]
  rfl

theorem w0855_exact : logarithmicWidth 94169333760 94260019200 =
    ⟨1163640129536976902760,1163640129536976902827⟩ := by
  change logI (94260019200 / 94169333760 : ℚ) = _
  have hp := rationalPoint 383545 383176 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94260019200 / 94169333760 : ℚ) = 383545/383176 by norm_num,
    logI, hp]
  rfl

theorem w0856_exact : logarithmicWidth 94169333760 94350704640 =
    ⟨2326161285229080416562,2326161285229080416627⟩ := by
  change logI (94350704640 / 94169333760 : ℚ) = _
  have hp := rationalPoint 191957 191588 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94350704640 / 94169333760 : ℚ) = 191957/191588 by norm_num,
    logI, hp]
  rfl

theorem w0857_exact : logarithmicWidth 94169333760 94532075520 =
    ⟨4647855268795675051394,4647855268795675051461⟩ := by
  change logI (94532075520 / 94169333760 : ℚ) = _
  have hp := rationalPoint 96163 95794 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94532075520 / 94169333760 : ℚ) = 96163/95794 by norm_num,
    logI, hp]
  rfl

theorem w0858_exact : logarithmicWidth 94169333760 94894817280 =
    ⟨9277909735338937690266,9277909735338937690333⟩ := by
  change logI (94894817280 / 94169333760 : ℚ) = _
  have hp := rationalPoint 48266 47897 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94894817280 / 94169333760 : ℚ) = 48266/47897 by norm_num,
    logI, hp]
  rfl

theorem w0859_exact : logarithmicWidth 94260019200 94350704640 =
    ⟨1162521155692103513798,1162521155692103513865⟩ := by
  change logI (94350704640 / 94260019200 : ℚ) = _
  have hp := rationalPoint 383914 383545 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94350704640 / 94260019200 : ℚ) = 383914/383545 by norm_num,
    logI, hp]
  rfl

theorem w0860_exact : logarithmicWidth 94260756480 94749327360 =
    ⟨6249902175061849709394,6249902175061849709459⟩ := by
  change logI (94749327360 / 94260756480 : ℚ) = _
  have hp := rationalPoint 96384 95887 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94749327360 / 94260756480 : ℚ) = 96384/95887 by norm_num,
    logI, hp]
  rfl

theorem w0861_exact : logarithmicWidth 94350704640 94441390080 =
    ⟨1161404331824093452650,1161404331824093452715⟩ := by
  change logI (94441390080 / 94350704640 : ℚ) = _
  have hp := rationalPoint 384283 383914 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94441390080 / 94350704640 : ℚ) = 384283/383914 by norm_num,
    logI, hp]
  rfl

theorem w0862_exact : logarithmicWidth 94350704640 94532075520 =
    ⟨2321693983566594634828,2321693983566594634893⟩ := by
  change logI (94532075520 / 94350704640 : ℚ) = _
  have hp := rationalPoint 192326 191957 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94532075520 / 94350704640 : ℚ) = 192326/191957 by norm_num,
    logI, hp]
  rfl

theorem w0863_exact : logarithmicWidth 94441390080 94532075520 =
    ⟨1160289651742501182176,1160289651742501182243⟩ := by
  change logI (94532075520 / 94441390080 : ℚ) = _
  have hp := rationalPoint 384652 384283 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94532075520 / 94441390080 : ℚ) = 384652/384283 by norm_num,
    logI, hp]
  rfl

theorem w0864_exact : logarithmicWidth 94505041920 94749327360 =
    ⟨3120912250628687785646,3120912250628687785711⟩ := by
  change logI (94749327360 / 94505041920 : ℚ) = _
  have hp := rationalPoint 192768 192271 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94749327360 / 94505041920 : ℚ) = 192768/192271 by norm_num,
    logI, hp]
  rfl

theorem w0865_exact : logarithmicWidth 94532075520 94622760960 =
    ⟨1159177109280623978410,1159177109280623978475⟩ := by
  change logI (94622760960 / 94532075520 : ℚ) = _
  have hp := rationalPoint 385021 384652 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94622760960 / 94532075520 : ℚ) = 385021/384652 by norm_num,
    logI, hp]
  rfl

theorem w0866_exact : logarithmicWidth 94532075520 94713446400 =
    ⟨2317243807576012189108,2317243807576012189173⟩ := by
  change logI (94713446400 / 94532075520 : ℚ) = _
  have hp := rationalPoint 192695 192326 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94713446400 / 94532075520 : ℚ) = 192695/192326 by norm_num,
    logI, hp]
  rfl

theorem w0867_exact : logarithmicWidth 94532075520 94894817280 =
    ⟨4630054466543262638870,4630054466543262638935⟩ := by
  change logI (94894817280 / 94532075520 : ℚ) = _
  have hp := rationalPoint 96532 96163 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94894817280 / 94532075520 : ℚ) = 96532/96163 by norm_num,
    logI, hp]
  rfl

theorem w0868_exact : logarithmicWidth 94622760960 94713446400 =
    ⟨1158066698295388210692,1158066698295388210757⟩ := by
  change logI (94713446400 / 94622760960 : ℚ) = _
  have hp := rationalPoint 385390 385021 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94713446400 / 94622760960 : ℚ) = 385390/385021 by norm_num,
    logI, hp]
  rfl

theorem w0869_exact : logarithmicWidth 94713446400 94804131840 =
    ⟨1156958412667236274846,1156958412667236274913⟩ := by
  change logI (94804131840 / 94713446400 : ℚ) = _
  have hp := rationalPoint 385759 385390 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94804131840 / 94713446400 : ℚ) = 385759/385390 by norm_num,
    logI, hp]
  rfl

theorem w0870_exact : logarithmicWidth 94713446400 94894817280 =
    ⟨2312810658967250449758,2312810658967250449823⟩ := by
  change logI (94894817280 / 94713446400 : ℚ) = _
  have hp := rationalPoint 193064 192695 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94894817280 / 94713446400 : ℚ) = 193064/192695 by norm_num,
    logI, hp]
  rfl

theorem w0871_exact : logarithmicWidth 94749327360 95237898240 =
    ⟨6217757553832585740254,6217757553832585740321⟩ := by
  change logI (95237898240 / 94749327360 : ℚ) = _
  have hp := rationalPoint 96881 96384 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95237898240 / 94749327360 : ℚ) = 96881/96384 by norm_num,
    logI, hp]
  rfl

theorem w0872_exact : logarithmicWidth 94749327360 95726469120 =
    ⟨12403699448941907593648,12403699448941907593715⟩ := by
  change logI (95726469120 / 94749327360 : ℚ) = _
  have hp := rationalPoint 48689 48192 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95726469120 / 94749327360 : ℚ) = 48689/48192 by norm_num,
    logI, hp]
  rfl

theorem w0873_exact : logarithmicWidth 94749327360 96703610880 =
    ⟨24681427094199567708382,24681427094199567708447⟩ := by
  change logI (96703610880 / 94749327360 : ℚ) = _
  have hp := rationalPoint 24593 24096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96703610880 / 94749327360 : ℚ) = 24593/24096 by norm_num,
    logI, hp]
  rfl

theorem w0874_exact : logarithmicWidth 94749327360 98657894400 =
    ⟨48869023460407126670984,48869023460407126671051⟩ := by
  change logI (98657894400 / 94749327360 : ℚ) = _
  have hp := rationalPoint 12545 12048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (98657894400 / 94749327360 : ℚ) = 12545/12048 by norm_num,
    logI, hp]
  rfl

theorem w0875_exact : logarithmicWidth 94749327360 102566461440 =
    ⟨95839102984767609299482,95839102984767609299549⟩ := by
  change logI (102566461440 / 94749327360 : ℚ) = _
  have hp := rationalPoint 6521 6024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102566461440 / 94749327360 : ℚ) = 6521/6024 by norm_num,
    logI, hp]
  rfl

theorem w0876_exact : logarithmicWidth 94749327360 110383595520 =
    ⟨184635355744196839773834,184635355744196839773899⟩ := by
  change logI (110383595520 / 94749327360 : ℚ) = _
  have hp := rationalPoint 3509 3012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 94749327360 : ℚ) = 3509/3012 by norm_num,
    logI, hp]
  rfl

theorem w0877_exact : logarithmicWidth 94804131840 94894817280 =
    ⟨1155852246300014174906,1155852246300014174973⟩ := by
  change logI (94894817280 / 94804131840 : ℚ) = _
  have hp := rationalPoint 386128 385759 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94894817280 / 94804131840 : ℚ) = 386128/385759 by norm_num,
    logI, hp]
  rfl

theorem w0878_exact : logarithmicWidth 94894817280 94985502720 =
    ⟨1154748193120859749174,1154748193120859749241⟩ := by
  change logI (94985502720 / 94894817280 : ℚ) = _
  have hp := rationalPoint 386497 386128 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (94985502720 / 94894817280 : ℚ) = 386497/386128 by norm_num,
    logI, hp]
  rfl

theorem w0879_exact : logarithmicWidth 94894817280 95076188160 =
    ⟨2308394440200951285426,2308394440200951285493⟩ := by
  change logI (95076188160 / 94894817280 : ℚ) = _
  have hp := rationalPoint 193433 193064 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95076188160 / 94894817280 : ℚ) = 193433/193064 by norm_num,
    logI, hp]
  rfl

theorem w0880_exact : logarithmicWidth 94894817280 95257559040 =
    ⟨4612389494682278608604,4612389494682278608669⟩ := by
  change logI (95257559040 / 94894817280 : ℚ) = _
  have hp := rationalPoint 96901 96532 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95257559040 / 94894817280 : ℚ) = 96901/96532 by norm_num,
    logI, hp]
  rfl

theorem w0881_exact : logarithmicWidth 94894817280 95620300800 =
    ⟨9207248299105825774084,9207248299105825774149⟩ := by
  change logI (95620300800 / 94894817280 : ℚ) = _
  have hp := rationalPoint 48635 48266 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95620300800 / 94894817280 : ℚ) = 48635/48266 by norm_num,
    logI, hp]
  rfl

theorem w0882_exact : logarithmicWidth 94985502720 95076188160 =
    ⟨1153646247080091536248,1153646247080091536313⟩ := by
  change logI (95076188160 / 94985502720 : ℚ) = _
  have hp := rationalPoint 386866 386497 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95076188160 / 94985502720 : ℚ) = 386866/386497 by norm_num,
    logI, hp]
  rfl

theorem w0883_exact : logarithmicWidth 94993612800 95237898240 =
    ⟨3104881378382841032728,3104881378382841032795⟩ := by
  change logI (95237898240 / 94993612800 : ℚ) = _
  have hp := rationalPoint 193762 193265 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95237898240 / 94993612800 : ℚ) = 193762/193265 by norm_num,
    logI, hp]
  rfl

theorem w0884_exact : logarithmicWidth 95076188160 95166873600 =
    ⟨1152546402151098276728,1152546402151098276795⟩ := by
  change logI (95166873600 / 95076188160 : ℚ) = _
  have hp := rationalPoint 387235 386866 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95166873600 / 95076188160 : ℚ) = 387235/386866 by norm_num,
    logI, hp]
  rfl

theorem w0885_exact : logarithmicWidth 95076188160 95257559040 =
    ⟨2303995054481327323172,2303995054481327323237⟩ := by
  change logI (95257559040 / 95076188160 : ℚ) = _
  have hp := rationalPoint 193802 193433 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95257559040 / 95076188160 : ℚ) = 193802/193433 by norm_num,
    logI, hp]
  rfl

theorem w0886_exact : logarithmicWidth 95166873600 95257559040 =
    ⟨1151448652330229046438,1151448652330229046505⟩ := by
  change logI (95257559040 / 95166873600 : ℚ) = _
  have hp := rationalPoint 387604 387235 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95257559040 / 95166873600 : ℚ) = 387604/387235 by norm_num,
    logI, hp]
  rfl

theorem w0887_exact : logarithmicWidth 95237898240 95726469120 =
    ⟨6185941895109321853386,6185941895109321853453⟩ := by
  change logI (95726469120 / 95237898240 : ℚ) = _
  have hp := rationalPoint 97378 96881 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95726469120 / 95237898240 : ℚ) = 97378/96881 by norm_num,
    logI, hp]
  rfl

theorem w0888_exact : logarithmicWidth 95257559040 95348244480 =
    ⟨1150352991636684016866,1150352991636684016931⟩ := by
  change logI (95348244480 / 95257559040 : ℚ) = _
  have hp := rationalPoint 387973 387604 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95348244480 / 95257559040 : ℚ) = 387973/387604 by norm_num,
    logI, hp]
  rfl

theorem w0889_exact : logarithmicWidth 95257559040 95438929920 =
    ⟨2299612405749089855594,2299612405749089855661⟩ := by
  change logI (95438929920 / 95257559040 : ℚ) = _
  have hp := rationalPoint 194171 193802 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95438929920 / 95257559040 : ℚ) = 194171/193802 by norm_num,
    logI, hp]
  rfl

theorem w0890_exact : logarithmicWidth 95257559040 95620300800 =
    ⟨4594858804423547165476,4594858804423547165541⟩ := by
  change logI (95620300800 / 95257559040 : ℚ) = _
  have hp := rationalPoint 97270 96901 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95620300800 / 95257559040 : ℚ) = 97270/96901 by norm_num,
    logI, hp]
  rfl

theorem w0891_exact : logarithmicWidth 95348244480 95438929920 =
    ⟨1149259414112405838720,1149259414112405838787⟩ := by
  change logI (95438929920 / 95348244480 : ℚ) = _
  have hp := rationalPoint 388342 387973 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95438929920 / 95348244480 : ℚ) = 388342/387973 by norm_num,
    logI, hp]
  rfl

theorem w0892_exact : logarithmicWidth 95438929920 95529615360 =
    ⟨1148167913821971644426,1148167913821971644493⟩ := by
  change logI (95529615360 / 95438929920 : ℚ) = _
  have hp := rationalPoint 388711 388342 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95529615360 / 95438929920 : ℚ) = 388711/388342 by norm_num,
    logI, hp]
  rfl

theorem w0893_exact : logarithmicWidth 95438929920 95620300800 =
    ⟨2295246398674457309876,2295246398674457309943⟩ := by
  change logI (95620300800 / 95438929920 : ℚ) = _
  have hp := rationalPoint 194540 194171 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95620300800 / 95438929920 : ℚ) = 194540/194171 by norm_num,
    logI, hp]
  rfl

theorem w0894_exact : logarithmicWidth 95482183680 95726469120 =
    ⟨3089014352910568254662,3089014352910568254727⟩ := by
  change logI (95726469120 / 95482183680 : ℚ) = _
  have hp := rationalPoint 194756 194259 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95726469120 / 95482183680 : ℚ) = 194756/194259 by norm_num,
    logI, hp]
  rfl

theorem w0895_exact : logarithmicWidth 95520030720 97725972480 =
    ⟨27601458762821539364418,27601458762821539364483⟩ := by
  change logI (97725972480 / 95520030720 : ℚ) = _
  have hp := rationalPoint 24853 24292 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97725972480 / 95520030720 : ℚ) = 24853/24292 by norm_num,
    logI, hp]
  rfl

theorem w0896_exact : logarithmicWidth 95520030720 99931914240 =
    ⟨54586778947408058929410,54586778947408058929475⟩ := by
  change logI (99931914240 / 95520030720 : ℚ) = _
  have hp := rationalPoint 12707 12146 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (99931914240 / 95520030720 : ℚ) = 12707/12146 by norm_num,
    logI, hp]
  rfl

theorem w0897_exact : logarithmicWidth 95520030720 104343797760 =
    ⟨106814911119254791362264,106814911119254791362331⟩ := by
  change logI (104343797760 / 95520030720 : ℚ) = _
  have hp := rationalPoint 6634 6073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104343797760 / 95520030720 : ℚ) = 6634/6073 by norm_num,
    logI, hp]
  rfl

theorem w0898_exact : logarithmicWidth 95529615360 95620300800 =
    ⟨1147078484852485665442,1147078484852485665509⟩ := by
  change logI (95620300800 / 95529615360 : ℚ) = _
  have hp := rationalPoint 389080 388711 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95620300800 / 95529615360 : ℚ) = 389080/388711 by norm_num,
    logI, hp]
  rfl

theorem w0899_exact : logarithmicWidth 95620300800 95710986240 =
    ⟨1145991121313472460358,1145991121313472460423⟩ := by
  change logI (95710986240 / 95620300800 : ℚ) = _
  have hp := rationalPoint 389449 389080 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95710986240 / 95620300800 : ℚ) = 389449/389080 by norm_num,
    logI, hp]
  rfl

theorem w0900_exact : logarithmicWidth 95620300800 95801671680 =
    ⟨2290896938650243210040,2290896938650243210105⟩ := by
  change logI (95801671680 / 95620300800 : ℚ) = _
  have hp := rationalPoint 194909 194540 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95801671680 / 95620300800 : ℚ) = 194909/194540 by norm_num,
    logI, hp]
  rfl

theorem w0901_exact : logarithmicWidth 95620300800 95983042560 =
    ⟨4577460870435265790022,4577460870435265790087⟩ := by
  change logI (95983042560 / 95620300800 : ℚ) = _
  have hp := rationalPoint 97639 97270 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95983042560 / 95620300800 : ℚ) = 97639/97270 by norm_num,
    logI, hp]
  rfl

theorem w0902_exact : logarithmicWidth 95620300800 96345784320 =
    ⟨9137655060835850091376,9137655060835850091443⟩ := by
  change logI (96345784320 / 95620300800 : ℚ) = _
  have hp := rationalPoint 49004 48635 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96345784320 / 95620300800 : ℚ) = 49004/48635 by norm_num,
    logI, hp]
  rfl

theorem w0903_exact : logarithmicWidth 95710986240 95801671680 =
    ⟨1144905817336770749674,1144905817336770749741⟩ := by
  change logI (95801671680 / 95710986240 : ℚ) = _
  have hp := rationalPoint 389818 389449 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95801671680 / 95710986240 : ℚ) = 389818/389449 by norm_num,
    logI, hp]
  rfl

theorem w0904_exact : logarithmicWidth 95726469120 96215040000 =
    ⟨6154450174770877517548,6154450174770877517615⟩ := by
  change logI (96215040000 / 95726469120 : ℚ) = _
  have hp := rationalPoint 97875 97378 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96215040000 / 95726469120 : ℚ) = 97875/97378 by norm_num,
    logI, hp]
  rfl

theorem w0905_exact : logarithmicWidth 95726469120 96703610880 =
    ⟨12277727645257660114730,12277727645257660114797⟩ := by
  change logI (96703610880 / 95726469120 : ℚ) = _
  have hp := rationalPoint 49186 48689 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96703610880 / 95726469120 : ℚ) = 49186/48689 by norm_num,
    logI, hp]
  rfl

theorem w0906_exact : logarithmicWidth 95801671680 95892357120 =
    ⟨1143822567076427853292,1143822567076427853357⟩ := by
  change logI (95892357120 / 95801671680 : ℚ) = _
  have hp := rationalPoint 390187 389818 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95892357120 / 95801671680 : ℚ) = 390187/389818 by norm_num,
    logI, hp]
  rfl

theorem w0907_exact : logarithmicWidth 95801671680 95983042560 =
    ⟨2286563931785022579978,2286563931785022580043⟩ := by
  change logI (95983042560 / 95801671680 : ℚ) = _
  have hp := rationalPoint 195278 194909 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95983042560 / 95801671680 : ℚ) = 195278/194909 by norm_num,
    logI, hp]
  rfl

theorem w0908_exact : logarithmicWidth 95892357120 95983042560 =
    ⟨1142741364708594726680,1142741364708594726747⟩ := by
  change logI (95983042560 / 95892357120 : ℚ) = _
  have hp := rationalPoint 390556 390187 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95983042560 / 95892357120 : ℚ) = 390556/390187 by norm_num,
    logI, hp]
  rfl

theorem w0909_exact : logarithmicWidth 95970754560 96215040000 =
    ⟨3073308675038515493572,3073308675038515493639⟩ := by
  change logI (96215040000 / 95970754560 : ℚ) = _
  have hp := rationalPoint 195750 195253 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96215040000 / 95970754560 : ℚ) = 195750/195253 by norm_num,
    logI, hp]
  rfl

theorem w0910_exact : logarithmicWidth 95983042560 96073728000 =
    ⟨1141662204431421591804,1141662204431421591871⟩ := by
  change logI (96073728000 / 95983042560 : ℚ) = _
  have hp := rationalPoint 390925 390556 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96073728000 / 95983042560 : ℚ) = 390925/390556 by norm_num,
    logI, hp]
  rfl

theorem w0911_exact : logarithmicWidth 95983042560 96164413440 =
    ⟨2282247284896375750678,2282247284896375750745⟩ := by
  change logI (96164413440 / 95983042560 : ℚ) = _
  have hp := rationalPoint 195647 195278 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96164413440 / 95983042560 : ℚ) = 195647/195278 by norm_num,
    logI, hp]
  rfl

theorem w0912_exact : logarithmicWidth 95983042560 96345784320 =
    ⟨4560194190400584301350,4560194190400584301417⟩ := by
  change logI (96345784320 / 95983042560 : ℚ) = _
  have hp := rationalPoint 98008 97639 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96345784320 / 95983042560 : ℚ) = 98008/97639 by norm_num,
    logI, hp]
  rfl

theorem w0913_exact : logarithmicWidth 96073728000 96164413440 =
    ⟨1140585080464954158866,1140585080464954158933⟩ := by
  change logI (96164413440 / 96073728000 : ℚ) = _
  have hp := rationalPoint 391294 390925 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96164413440 / 96073728000 : ℚ) = 391294/390925 by norm_num,
    logI, hp]
  rfl

theorem w0914_exact : logarithmicWidth 96164413440 96255098880 =
    ⟨1139509987051030434948,1139509987051030435015⟩ := by
  change logI (96255098880 / 96164413440 : ℚ) = _
  have hp := rationalPoint 391663 391294 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96255098880 / 96164413440 : ℚ) = 391663/391294 by norm_num,
    logI, hp]
  rfl

theorem w0915_exact : logarithmicWidth 96164413440 96345784320 =
    ⟨2277946905504208550666,2277946905504208550731⟩ := by
  change logI (96345784320 / 96164413440 : ℚ) = _
  have hp := rationalPoint 196016 195647 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96345784320 / 96164413440 : ℚ) = 196016/195647 by norm_num,
    logI, hp]
  rfl

theorem w0916_exact : logarithmicWidth 96215040000 96703610880 =
    ⟨6123277470486782597174,6123277470486782597241⟩ := by
  change logI (96703610880 / 96215040000 : ℚ) = _
  have hp := rationalPoint 98372 97875 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96703610880 / 96215040000 : ℚ) = 98372/97875 by norm_num,
    logI, hp]
  rfl

theorem w0917_exact : logarithmicWidth 96255098880 96345784320 =
    ⟨1138436918453178115714,1138436918453178115781⟩ := by
  change logI (96345784320 / 96255098880 : ℚ) = _
  have hp := rationalPoint 392032 391663 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96345784320 / 96255098880 : ℚ) = 392032/391663 by norm_num,
    logI, hp]
  rfl

theorem w0918_exact : logarithmicWidth 96345784320 96436469760 =
    ⟨1137365868956512556326,1137365868956512556391⟩ := by
  change logI (96436469760 / 96345784320 : ℚ) = _
  have hp := rationalPoint 392401 392032 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96436469760 / 96345784320 : ℚ) = 392401/392032 by norm_num,
    logI, hp]
  rfl

theorem w0919_exact : logarithmicWidth 96345784320 96527155200 =
    ⟨2273662701824147874078,2273662701824147874145⟩ := by
  change logI (96527155200 / 96345784320 : ℚ) = _
  have hp := rationalPoint 196385 196016 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96527155200 / 96345784320 : ℚ) = 196385/196016 by norm_num,
    logI, hp]
  rfl

theorem w0920_exact : logarithmicWidth 96345784320 96708526080 =
    ⟨4543057284585159509972,4543057284585159510039⟩ := by
  change logI (96708526080 / 96345784320 : ℚ) = _
  have hp := rationalPoint 98377 98008 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96708526080 / 96345784320 : ℚ) = 98377/98008 by norm_num,
    logI, hp]
  rfl

theorem w0921_exact : logarithmicWidth 96345784320 97071267840 =
    ⟨9069105979999583537984,9069105979999583538051⟩ := by
  change logI (97071267840 / 96345784320 : ℚ) = _
  have hp := rationalPoint 49373 49004 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (97071267840 / 96345784320 : ℚ) = 49373/49004 by norm_num,
    logI, hp]
  rfl

theorem w0922_exact : logarithmicWidth 96436469760 96527155200 =
    ⟨1136296832867635317748,1136296832867635317813⟩ := by
  change logI (96527155200 / 96436469760 : ℚ) = _
  have hp := rationalPoint 392770 392401 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96527155200 / 96436469760 : ℚ) = 392770/392401 by norm_num,
    logI, hp]
  rfl

theorem w0923_exact : logarithmicWidth 96459325440 96703610880 =
    ⟨3057761896163138354034,3057761896163138354099⟩ := by
  change logI (96703610880 / 96459325440 : ℚ) = _
  have hp := rationalPoint 196744 196247 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96703610880 / 96459325440 : ℚ) = 196744/196247 by norm_num,
    logI, hp]
  rfl

theorem w0924_exact : logarithmicWidth 96527155200 96617840640 =
    ⟨1135229804514533284656,1135229804514533284723⟩ := by
  change logI (96617840640 / 96527155200 : ℚ) = _
  have hp := rationalPoint 393139 392770 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96617840640 / 96527155200 : ℚ) = 393139/392770 by norm_num,
    logI, hp]
  rfl

theorem w0925_exact : logarithmicWidth 96527155200 96708526080 =
    ⟨2269394582761011635890,2269394582761011635955⟩ := by
  change logI (96708526080 / 96527155200 : ℚ) = _
  have hp := rationalPoint 196754 196385 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96708526080 / 96527155200 : ℚ) = 196754/196385 by norm_num,
    logI, hp]
  rfl

theorem w0926_exact : logarithmicWidth 96617840640 96708526080 =
    ⟨1134164778246478351228,1134164778246478351293⟩ := by
  change logI (96708526080 / 96617840640 : ℚ) = _
  have hp := rationalPoint 393508 393139 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96708526080 / 96617840640 : ℚ) = 393508/393139 by norm_num,
    logI, hp]
  rfl

theorem w0927_exact : logarithmicWidth 96703610880 96947896320 =
    ⟨3050047342174299258916,3050047342174299258981⟩ := by
  change logI (96947896320 / 96703610880 : ℚ) = _
  have hp := rationalPoint 197241 196744 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (96947896320 / 96703610880 : ℚ) = 197241/196744 by norm_num,
    logI, hp]
  rfl

#print axioms w0800_exact
#print axioms w0801_exact
#print axioms w0802_exact
#print axioms w0803_exact
#print axioms w0804_exact
#print axioms w0805_exact
#print axioms w0806_exact
#print axioms w0807_exact
#print axioms w0808_exact
#print axioms w0809_exact
#print axioms w0810_exact
#print axioms w0811_exact
#print axioms w0812_exact
#print axioms w0813_exact
#print axioms w0814_exact
#print axioms w0815_exact
#print axioms w0816_exact
#print axioms w0817_exact
#print axioms w0818_exact
#print axioms w0819_exact
#print axioms w0820_exact
#print axioms w0821_exact
#print axioms w0822_exact
#print axioms w0823_exact
#print axioms w0824_exact
#print axioms w0825_exact
#print axioms w0826_exact
#print axioms w0827_exact
#print axioms w0828_exact
#print axioms w0829_exact
#print axioms w0830_exact
#print axioms w0831_exact
#print axioms w0832_exact
#print axioms w0833_exact
#print axioms w0834_exact
#print axioms w0835_exact
#print axioms w0836_exact
#print axioms w0837_exact
#print axioms w0838_exact
#print axioms w0839_exact
#print axioms w0840_exact
#print axioms w0841_exact
#print axioms w0842_exact
#print axioms w0843_exact
#print axioms w0844_exact
#print axioms w0845_exact
#print axioms w0846_exact
#print axioms w0847_exact
#print axioms w0848_exact
#print axioms w0849_exact
#print axioms w0850_exact
#print axioms w0851_exact
#print axioms w0852_exact
#print axioms w0853_exact
#print axioms w0854_exact
#print axioms w0855_exact
#print axioms w0856_exact
#print axioms w0857_exact
#print axioms w0858_exact
#print axioms w0859_exact
#print axioms w0860_exact
#print axioms w0861_exact
#print axioms w0862_exact
#print axioms w0863_exact
#print axioms w0864_exact
#print axioms w0865_exact
#print axioms w0866_exact
#print axioms w0867_exact
#print axioms w0868_exact
#print axioms w0869_exact
#print axioms w0870_exact
#print axioms w0871_exact
#print axioms w0872_exact
#print axioms w0873_exact
#print axioms w0874_exact
#print axioms w0875_exact
#print axioms w0876_exact
#print axioms w0877_exact
#print axioms w0878_exact
#print axioms w0879_exact
#print axioms w0880_exact
#print axioms w0881_exact
#print axioms w0882_exact
#print axioms w0883_exact
#print axioms w0884_exact
#print axioms w0885_exact
#print axioms w0886_exact
#print axioms w0887_exact
#print axioms w0888_exact
#print axioms w0889_exact
#print axioms w0890_exact
#print axioms w0891_exact
#print axioms w0892_exact
#print axioms w0893_exact
#print axioms w0894_exact
#print axioms w0895_exact
#print axioms w0896_exact
#print axioms w0897_exact
#print axioms w0898_exact
#print axioms w0899_exact
#print axioms w0900_exact
#print axioms w0901_exact
#print axioms w0902_exact
#print axioms w0903_exact
#print axioms w0904_exact
#print axioms w0905_exact
#print axioms w0906_exact
#print axioms w0907_exact
#print axioms w0908_exact
#print axioms w0909_exact
#print axioms w0910_exact
#print axioms w0911_exact
#print axioms w0912_exact
#print axioms w0913_exact
#print axioms w0914_exact
#print axioms w0915_exact
#print axioms w0916_exact
#print axioms w0917_exact
#print axioms w0918_exact
#print axioms w0919_exact
#print axioms w0920_exact
#print axioms w0921_exact
#print axioms w0922_exact
#print axioms w0923_exact
#print axioms w0924_exact
#print axioms w0925_exact
#print axioms w0926_exact
#print axioms w0927_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0800To0927
