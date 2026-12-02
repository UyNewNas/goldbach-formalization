import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 544 through 671.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0544To0671

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0544_exact : logarithmicWidth 82046484480 82535055360 =
    ⟨7177569089763899787824,7177569089763899787891⟩ := by
  change logI (82535055360 / 82046484480 : ℚ) = _
  have hp := rationalPoint 83959 83462 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82535055360 / 82046484480 : ℚ) = 83959/83462 by norm_num,
    logI, hp]
  rfl

theorem w0545_exact : logarithmicWidth 82046484480 83023626240 =
    ⟨14312775294869047435592,14312775294869047435659⟩ := by
  change logI (83023626240 / 82046484480 : ℚ) = _
  have hp := rationalPoint 42228 41731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83023626240 / 82046484480 : ℚ) = 42228/41731 by norm_num,
    logI, hp]
  rfl

theorem w0546_exact : logarithmicWidth 82198855680 82380226560 =
    ⟨2664543094261666108438,2664543094261666108505⟩ := by
  change logI (82380226560 / 82198855680 : ℚ) = _
  have hp := rationalPoint 167603 167234 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82380226560 / 82198855680 : ℚ) = 167603/167234 by norm_num,
    logI, hp]
  rfl

theorem w0547_exact : logarithmicWidth 82198855680 82561597440 =
    ⟨5323226293148435854896,5323226293148435854963⟩ := by
  change logI (82561597440 / 82198855680 : ℚ) = _
  have hp := rationalPoint 83986 83617 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82561597440 / 82198855680 : ℚ) = 83986/83617 by norm_num,
    logI, hp]
  rfl

theorem w0548_exact : logarithmicWidth 82284380160 84490321920 =
    ⟨31982974135578736117124,31982974135578736117189⟩ := by
  change logI (84490321920 / 82284380160 : ℚ) = _
  have hp := rationalPoint 21487 20926 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84490321920 / 82284380160 : ℚ) = 21487/20926 by norm_num,
    logI, hp]
  rfl

theorem w0549_exact : logarithmicWidth 82284380160 86696263680 =
    ⟨63141578852036083284272,63141578852036083284339⟩ := by
  change logI (86696263680 / 82284380160 : ℚ) = _
  have hp := rationalPoint 11024 10463 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86696263680 / 82284380160 : ℚ) = 11024/10463 by norm_num,
    logI, hp]
  rfl

theorem w0550_exact : logarithmicWidth 82380226560 82470912000 =
    ⟨1330072475028643929970,1330072475028643930035⟩ := by
  change logI (82470912000 / 82380226560 : ℚ) = _
  have hp := rationalPoint 335575 335206 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82470912000 / 82380226560 : ℚ) = 335575/335206 by norm_num,
    logI, hp]
  rfl

theorem w0551_exact : logarithmicWidth 82380226560 82561597440 =
    ⟨2658683198886769746452,2658683198886769746519⟩ := by
  change logI (82561597440 / 82380226560 : ℚ) = _
  have hp := rationalPoint 167972 167603 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82561597440 / 82380226560 : ℚ) = 167972/167603 by norm_num,
    logI, hp]
  rfl

theorem w0552_exact : logarithmicWidth 82470912000 82561597440 =
    ⟨1328610723858125816478,1328610723858125816545⟩ := by
  change logI (82561597440 / 82470912000 : ℚ) = _
  have hp := rationalPoint 335944 335575 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82561597440 / 82470912000 : ℚ) = 335944/335575 by norm_num,
    logI, hp]
  rfl

theorem w0553_exact : logarithmicWidth 82535055360 83023626240 =
    ⟨7135206205105147647764,7135206205105147647831⟩ := by
  change logI (83023626240 / 82535055360 : ℚ) = _
  have hp := rationalPoint 84456 83959 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83023626240 / 82535055360 : ℚ) = 84456/83959 by norm_num,
    logI, hp]
  rfl

theorem w0554_exact : logarithmicWidth 82561597440 82652282880 =
    ⟨1327152182093204732896,1327152182093204732961⟩ := by
  change logI (82652282880 / 82561597440 : ℚ) = _
  have hp := rationalPoint 336313 335944 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82652282880 / 82561597440 : ℚ) = 336313/335944 by norm_num,
    logI, hp]
  rfl

theorem w0555_exact : logarithmicWidth 82561597440 82742968320 =
    ⟨2652849021268869014204,2652849021268869014271⟩ := by
  change logI (82742968320 / 82561597440 : ℚ) = _
  have hp := rationalPoint 168341 167972 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82742968320 / 82561597440 : ℚ) = 168341/167972 by norm_num,
    logI, hp]
  rfl

theorem w0556_exact : logarithmicWidth 82561597440 82924339200 =
    ⟨5299889413743332409828,5299889413743332409895⟩ := by
  change logI (82924339200 / 82561597440 : ℚ) = _
  have hp := rationalPoint 84355 83986 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82924339200 / 82561597440 : ℚ) = 84355/83986 by norm_num,
    logI, hp]
  rfl

theorem w0557_exact : logarithmicWidth 82561597440 83287080960 =
    ⟨10576645671777490482116,10576645671777490482183⟩ := by
  change logI (83287080960 / 82561597440 : ℚ) = _
  have hp := rationalPoint 42362 41993 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83287080960 / 82561597440 : ℚ) = 42362/41993 by norm_num,
    logI, hp]
  rfl

theorem w0558_exact : logarithmicWidth 82652282880 82742968320 =
    ⟨1325696839175664281304,1325696839175664281369⟩ := by
  change logI (82742968320 / 82652282880 : ℚ) = _
  have hp := rationalPoint 336682 336313 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82742968320 / 82652282880 : ℚ) = 336682/336313 by norm_num,
    logI, hp]
  rfl

theorem w0559_exact : logarithmicWidth 82669731840 119978065920 =
    ⟨450270957640446901770804,450270957640446901770873⟩ := by
  change logI (119978065920 / 82669731840 : ℚ) = _
  have hp := rationalPoint 1907 1314 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119978065920 / 82669731840 : ℚ) = 1907/1314 by norm_num,
    logI, hp]
  rfl

theorem w0560_exact : logarithmicWidth 82669731840 157286400000 =
    ⟨777598993557772764321084,777598993557772764321151⟩ := by
  change logI (157286400000 / 82669731840 : ℚ) = _
  have hp := rationalPoint 1250 657 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 82669731840 : ℚ) = 1250/657 by norm_num,
    logI, hp]
  rfl

theorem w0561_exact : logarithmicWidth 82742968320 82833653760 =
    ⟨1324244684593549521094,1324244684593549521161⟩ := by
  change logI (82833653760 / 82742968320 : ℚ) = _
  have hp := rationalPoint 337051 336682 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82833653760 / 82742968320 : ℚ) = 337051/336682 by norm_num,
    logI, hp]
  rfl

theorem w0562_exact : logarithmicWidth 82742968320 82924339200 =
    ⟨2647040392474463395616,2647040392474463395683⟩ := by
  change logI (82924339200 / 82742968320 : ℚ) = _
  have hp := rationalPoint 168710 168341 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82924339200 / 82742968320 : ℚ) = 168710/168341 by norm_num,
    logI, hp]
  rfl

theorem w0563_exact : logarithmicWidth 82779340800 83023626240 =
    ⟨3562339018844083306094,3562339018844083306159⟩ := by
  change logI (83023626240 / 82779340800 : ℚ) = _
  have hp := rationalPoint 168912 168415 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83023626240 / 82779340800 : ℚ) = 168912/168415 by norm_num,
    logI, hp]
  rfl

theorem w0564_exact : logarithmicWidth 82833653760 82924339200 =
    ⟨1322795707880913874518,1322795707880913874583⟩ := by
  change logI (82924339200 / 82833653760 : ℚ) = _
  have hp := rationalPoint 337420 337051 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (82924339200 / 82833653760 : ℚ) = 337420/337051 by norm_num,
    logI, hp]
  rfl

theorem w0565_exact : logarithmicWidth 82924339200 83015024640 =
    ⟨1321349898617567691982,1321349898617567692049⟩ := by
  change logI (83015024640 / 82924339200 : ℚ) = _
  have hp := rationalPoint 337789 337420 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83015024640 / 82924339200 : ℚ) = 337789/337420 by norm_num,
    logI, hp]
  rfl

theorem w0566_exact : logarithmicWidth 82924339200 83105710080 =
    ⟨2641257145046396156468,2641257145046396156535⟩ := by
  change logI (83105710080 / 82924339200 : ℚ) = _
  have hp := rationalPoint 169079 168710 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83105710080 / 82924339200 : ℚ) = 169079/168710 by norm_num,
    logI, hp]
  rfl

theorem w0567_exact : logarithmicWidth 82924339200 83287080960 =
    ⟨5276756258034158072286,5276756258034158072351⟩ := by
  change logI (83287080960 / 82924339200 : ℚ) = _
  have hp := rationalPoint 84724 84355 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83287080960 / 82924339200 : ℚ) = 84724/84355 by norm_num,
    logI, hp]
  rfl

theorem w0568_exact : logarithmicWidth 83015024640 83105710080 =
    ⟨1319907246428828464482,1319907246428828464549⟩ := by
  change logI (83105710080 / 83015024640 : ℚ) = _
  have hp := rationalPoint 338158 337789 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83105710080 / 83015024640 : ℚ) = 338158/337789 by norm_num,
    logI, hp]
  rfl

theorem w0569_exact : logarithmicWidth 83023626240 83512197120 =
    ⟨7093340449547223667046,7093340449547223667111⟩ := by
  change logI (83512197120 / 83023626240 : ℚ) = _
  have hp := rationalPoint 84953 84456 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83512197120 / 83023626240 : ℚ) = 84953/84456 by norm_num,
    logI, hp]
  rfl

theorem w0570_exact : logarithmicWidth 83023626240 84000768000 =
    ⟨14145303572931700333532,14145303572931700333599⟩ := by
  change logI (84000768000 / 83023626240 : ℚ) = _
  have hp := rationalPoint 42725 42228 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84000768000 / 83023626240 : ℚ) = 42725/42228 by norm_num,
    logI, hp]
  rfl

theorem w0571_exact : logarithmicWidth 83023626240 84977909760 =
    ⟨28127009265337682767286,28127009265337682767353⟩ := by
  change logI (84977909760 / 83023626240 : ℚ) = _
  have hp := rationalPoint 21611 21114 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84977909760 / 83023626240 : ℚ) = 21611/21114 by norm_num,
    logI, hp]
  rfl

theorem w0572_exact : logarithmicWidth 83023626240 86932193280 =
    ⟨55614464006268414294868,55614464006268414294935⟩ := by
  change logI (86932193280 / 83023626240 : ℚ) = _
  have hp := rationalPoint 11054 10557 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86932193280 / 83023626240 : ℚ) = 11054/10557 by norm_num,
    logI, hp]
  rfl

theorem w0573_exact : logarithmicWidth 83105710080 83196395520 =
    ⟨1318467740985272670552,1318467740985272670619⟩ := by
  change logI (83196395520 / 83105710080 : ℚ) = _
  have hp := rationalPoint 338527 338158 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83196395520 / 83105710080 : ℚ) = 338527/338158 by norm_num,
    logI, hp]
  rfl

theorem w0574_exact : logarithmicWidth 83105710080 83287080960 =
    ⟨2635499112987761915812,2635499112987761915879⟩ := by
  change logI (83287080960 / 83105710080 : ℚ) = _
  have hp := rationalPoint 169448 169079 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83287080960 / 83105710080 : ℚ) = 169448/169079 by norm_num,
    logI, hp]
  rfl

theorem w0575_exact : logarithmicWidth 83196395520 83287080960 =
    ⟨1317031372002489245254,1317031372002489245319⟩ := by
  change logI (83287080960 / 83196395520 : ℚ) = _
  have hp := rationalPoint 338896 338527 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83287080960 / 83196395520 : ℚ) = 338896/338527 by norm_num,
    logI, hp]
  rfl

theorem w0576_exact : logarithmicWidth 83287080960 83377766400 =
    ⟨1315598129240834658920,1315598129240834658987⟩ := by
  change logI (83377766400 / 83287080960 : ℚ) = _
  have hp := rationalPoint 339265 338896 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83377766400 / 83287080960 : ℚ) = 339265/338896 by norm_num,
    logI, hp]
  rfl

theorem w0577_exact : logarithmicWidth 83287080960 83468451840 =
    ⟨2629766131746024252226,2629766131746024252291⟩ := by
  change logI (83468451840 / 83287080960 : ℚ) = _
  have hp := rationalPoint 169817 169448 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83468451840 / 83287080960 : ℚ) = 169817/169448 by norm_num,
    logI, hp]
  rfl

theorem w0578_exact : logarithmicWidth 83287080960 83649822720 =
    ⟨5253824169943364405890,5253824169943364405957⟩ := by
  change logI (83649822720 / 83287080960 : ℚ) = _
  have hp := rationalPoint 85093 84724 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83649822720 / 83287080960 : ℚ) = 85093/84724 by norm_num,
    logI, hp]
  rfl

theorem w0579_exact : logarithmicWidth 83287080960 84012564480 =
    ⟨10484914709309049801230,10484914709309049801295⟩ := by
  change logI (84012564480 / 83287080960 : ℚ) = _
  have hp := rationalPoint 42731 42362 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84012564480 / 83287080960 : ℚ) = 42731/42362 by norm_num,
    logI, hp]
  rfl

theorem w0580_exact : logarithmicWidth 83377766400 83468451840 =
    ⟨1314168002505189593302,1314168002505189593367⟩ := by
  change logI (83468451840 / 83377766400 : ℚ) = _
  have hp := rationalPoint 339634 339265 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83468451840 / 83377766400 : ℚ) = 339634/339265 by norm_num,
    logI, hp]
  rfl

theorem w0581_exact : logarithmicWidth 83468451840 83559137280 =
    ⟨1312740981644717203072,1312740981644717203139⟩ := by
  change logI (83559137280 / 83468451840 : ℚ) = _
  have hp := rationalPoint 340003 339634 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83559137280 / 83468451840 : ℚ) = 340003/339634 by norm_num,
    logI, hp]
  rfl

theorem w0582_exact : logarithmicWidth 83468451840 83649822720 =
    ⟨2624058038197340153660,2624058038197340153725⟩ := by
  change logI (83649822720 / 83468451840 : ℚ) = _
  have hp := rationalPoint 170186 169817 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83649822720 / 83468451840 : ℚ) = 170186/169817 by norm_num,
    logI, hp]
  rfl

theorem w0583_exact : logarithmicWidth 83512197120 84000768000 =
    ⟨7051963123384476666484,7051963123384476666549⟩ := by
  change logI (84000768000 / 83512197120 : ℚ) = _
  have hp := rationalPoint 85450 84953 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84000768000 / 83512197120 : ℚ) = 85450/84953 by norm_num,
    logI, hp]
  rfl

theorem w0584_exact : logarithmicWidth 83559137280 83649822720 =
    ⟨1311317056552622950584,1311317056552622950649⟩ := by
  change logI (83649822720 / 83559137280 : ℚ) = _
  have hp := rationalPoint 340372 340003 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83649822720 / 83559137280 : ℚ) = 340372/340003 by norm_num,
    logI, hp]
  rfl

theorem w0585_exact : logarithmicWidth 83649822720 83740508160 =
    ⟨1309896217165916001984,1309896217165916002051⟩ := by
  change logI (83740508160 / 83649822720 : ℚ) = _
  have hp := rationalPoint 340741 340372 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83740508160 / 83649822720 : ℚ) = 340741/340372 by norm_num,
    logI, hp]
  rfl

theorem w0586_exact : logarithmicWidth 83649822720 83831193600 =
    ⟨2618374670631088174834,2618374670631088174899⟩ := by
  change logI (83831193600 / 83649822720 : ℚ) = _
  have hp := rationalPoint 170555 170186 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83831193600 / 83649822720 : ℚ) = 170555/170186 by norm_num,
    logI, hp]
  rfl

theorem w0587_exact : logarithmicWidth 83649822720 84012564480 =
    ⟨5231090539365685395336,5231090539365685395403⟩ := by
  change logI (84012564480 / 83649822720 : ℚ) = _
  have hp := rationalPoint 85462 85093 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84012564480 / 83649822720 : ℚ) = 85462/85093 by norm_num,
    logI, hp]
  rfl

theorem w0588_exact : logarithmicWidth 83740508160 83831193600 =
    ⟨1308478453465172172844,1308478453465172172909⟩ := by
  change logI (83831193600 / 83740508160 : ℚ) = _
  have hp := rationalPoint 341110 340741 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83831193600 / 83740508160 : ℚ) = 341110/340741 by norm_num,
    logI, hp]
  rfl

theorem w0589_exact : logarithmicWidth 83756482560 84000768000 =
    ⟨3520839588485497465262,3520839588485497465329⟩ := by
  change logI (84000768000 / 83756482560 : ℚ) = _
  have hp := rationalPoint 170900 170403 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84000768000 / 83756482560 : ℚ) = 170900/170403 by norm_num,
    logI, hp]
  rfl

theorem w0590_exact : logarithmicWidth 83831193600 83921879040 =
    ⟨1307063755474298411560,1307063755474298411625⟩ := by
  change logI (83921879040 / 83831193600 : ℚ) = _
  have hp := rationalPoint 341479 341110 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (83921879040 / 83831193600 : ℚ) = 341479/341110 by norm_num,
    logI, hp]
  rfl

theorem w0591_exact : logarithmicWidth 83831193600 84012564480 =
    ⟨2612715868734597220500,2612715868734597220565⟩ := by
  change logI (84012564480 / 83831193600 : ℚ) = _
  have hp := rationalPoint 170924 170555 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84012564480 / 83831193600 : ℚ) = 170924/170555 by norm_num,
    logI, hp]
  rfl

theorem w0592_exact : logarithmicWidth 83921879040 84012564480 =
    ⟨1305652113260298808938,1305652113260298809005⟩ := by
  change logI (84012564480 / 83921879040 : ℚ) = _
  have hp := rationalPoint 341848 341479 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84012564480 / 83921879040 : ℚ) = 341848/341479 by norm_num,
    logI, hp]
  rfl

theorem w0593_exact : logarithmicWidth 84000768000 84489338880 =
    ⟨7011065728726457201010,7011065728726457201075⟩ := by
  change logI (84489338880 / 84000768000 : ℚ) = _
  have hp := rationalPoint 85947 85450 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84489338880 / 84000768000 : ℚ) = 85947/85450 by norm_num,
    logI, hp]
  rfl

theorem w0594_exact : logarithmicWidth 84000768000 84977909760 =
    ⟨13981705692405982433752,13981705692405982433817⟩ := by
  change logI (84977909760 / 84000768000 : ℚ) = _
  have hp := rationalPoint 43222 42725 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84977909760 / 84000768000 : ℚ) = 43222/42725 by norm_num,
    logI, hp]
  rfl

theorem w0595_exact : logarithmicWidth 84012564480 84103249920 =
    ⟨1304243516933042122420,1304243516933042122487⟩ := by
  change logI (84103249920 / 84012564480 : ℚ) = _
  have hp := rationalPoint 342217 341848 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84103249920 / 84012564480 : ℚ) = 342217/341848 by norm_num,
    logI, hp]
  rfl

theorem w0596_exact : logarithmicWidth 84012564480 84193935360 =
    ⟨2607081473578072925914,2607081473578072925981⟩ := by
  change logI (84193935360 / 84012564480 : ℚ) = _
  have hp := rationalPoint 171293 170924 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84193935360 / 84012564480 : ℚ) = 171293/170924 by norm_num,
    logI, hp]
  rfl

theorem w0597_exact : logarithmicWidth 84012564480 84375306240 =
    ⟨5208552801177791584004,5208552801177791584069⟩ := by
  change logI (84375306240 / 84012564480 : ℚ) = _
  have hp := rationalPoint 85831 85462 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84375306240 / 84012564480 : ℚ) = 85831/85462 by norm_num,
    logI, hp]
  rfl

theorem w0598_exact : logarithmicWidth 84012564480 84738048000 =
    ⟨10394761235451227126616,10394761235451227126681⟩ := by
  change logI (84738048000 / 84012564480 : ℚ) = _
  have hp := rationalPoint 43100 42731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84738048000 / 84012564480 : ℚ) = 43100/42731 by norm_num,
    logI, hp]
  rfl

theorem w0599_exact : logarithmicWidth 84103249920 84193935360 =
    ⟨1302837956645030803492,1302837956645030803557⟩ := by
  change logI (84193935360 / 84103249920 : ℚ) = _
  have hp := rationalPoint 342586 342217 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84193935360 / 84103249920 : ℚ) = 342586/342217 by norm_num,
    logI, hp]
  rfl

theorem w0600_exact : logarithmicWidth 84193935360 84284620800 =
    ⟨1301435422591171516992,1301435422591171517059⟩ := by
  change logI (84284620800 / 84193935360 : ℚ) = _
  have hp := rationalPoint 342955 342586 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84284620800 / 84193935360 : ℚ) = 342955/342586 by norm_num,
    logI, hp]
  rfl

theorem w0601_exact : logarithmicWidth 84193935360 84375306240 =
    ⟨2601471327599718658088,2601471327599718658153⟩ := by
  change logI (84375306240 / 84193935360 : ℚ) = _
  have hp := rationalPoint 171662 171293 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84375306240 / 84193935360 : ℚ) = 171662/171293 by norm_num,
    logI, hp]
  rfl

theorem w0602_exact : logarithmicWidth 84284620800 84375306240 =
    ⟨1300035905008547141092,1300035905008547141159⟩ := by
  change logI (84375306240 / 84284620800 : ℚ) = _
  have hp := rationalPoint 343324 342955 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84375306240 / 84284620800 : ℚ) = 343324/342955 by norm_num,
    logI, hp]
  rfl

theorem w0603_exact : logarithmicWidth 84375306240 84465991680 =
    ⟨1298639394176190236764,1298639394176190236829⟩ := by
  change logI (84465991680 / 84375306240 : ℚ) = _
  have hp := rationalPoint 343693 343324 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84465991680 / 84375306240 : ℚ) = 343693/343324 by norm_num,
    logI, hp]
  rfl

theorem w0604_exact : logarithmicWidth 84375306240 84556677120 =
    ⟨2595885274591048212504,2595885274591048212569⟩ := by
  change logI (84556677120 / 84375306240 : ℚ) = _
  have hp := rationalPoint 172031 171662 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84556677120 / 84375306240 : ℚ) = 172031/171662 by norm_num,
    logI, hp]
  rfl

theorem w0605_exact : logarithmicWidth 84375306240 84738048000 =
    ⟨5186208434273435542606,5186208434273435542671⟩ := by
  change logI (84738048000 / 84375306240 : ℚ) = _
  have hp := rationalPoint 86200 85831 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84738048000 / 84375306240 : ℚ) = 86200/85831 by norm_num,
    logI, hp]
  rfl

theorem w0606_exact : logarithmicWidth 84465991680 84556677120 =
    ⟨1297245880414857975738,1297245880414857975805⟩ := by
  change logI (84556677120 / 84465991680 : ℚ) = _
  have hp := rationalPoint 344062 343693 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84556677120 / 84465991680 : ℚ) = 344062/343693 by norm_num,
    logI, hp]
  rfl

theorem w0607_exact : logarithmicWidth 84489338880 84977909760 =
    ⟨6970639963679525232734,6970639963679525232801⟩ := by
  change logI (84977909760 / 84489338880 : ℚ) = _
  have hp := rationalPoint 86444 85947 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84977909760 / 84489338880 : ℚ) = 86444/85947 by norm_num,
    logI, hp]
  rfl

theorem w0608_exact : logarithmicWidth 84490321920 86696263680 =
    ⟨31158604716457347167144,31158604716457347167209⟩ := by
  change logI (86696263680 / 84490321920 : ℚ) = _
  have hp := rationalPoint 22048 21487 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86696263680 / 84490321920 : ℚ) = 22048/21487 by norm_num,
    logI, hp]
  rfl

theorem w0609_exact : logarithmicWidth 84556677120 84647362560 =
    ⟨1295855354086808516022,1295855354086808516087⟩ := by
  change logI (84647362560 / 84556677120 : ℚ) = _
  have hp := rationalPoint 344431 344062 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84647362560 / 84556677120 : ℚ) = 344431/344062 by norm_num,
    logI, hp]
  rfl

theorem w0610_exact : logarithmicWidth 84556677120 84738048000 =
    ⟨2590323159682387330094,2590323159682387330161⟩ := by
  change logI (84738048000 / 84556677120 : ℚ) = _
  have hp := rationalPoint 172400 172031 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84738048000 / 84556677120 : ℚ) = 172400/172031 by norm_num,
    logI, hp]
  rfl

theorem w0611_exact : logarithmicWidth 84647362560 84738048000 =
    ⟨1294467805595578814070,1294467805595578814137⟩ := by
  change logI (84738048000 / 84647362560 : ℚ) = _
  have hp := rationalPoint 344800 344431 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84738048000 / 84647362560 : ℚ) = 344800/344431 by norm_num,
    logI, hp]
  rfl

theorem w0612_exact : logarithmicWidth 84733624320 84977909760 =
    ⟨3480295919010083410290,3480295919010083410357⟩ := by
  change logI (84977909760 / 84733624320 : ℚ) = _
  have hp := rationalPoint 172888 172391 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84977909760 / 84733624320 : ℚ) = 172888/172391 by norm_num,
    logI, hp]
  rfl

theorem w0613_exact : logarithmicWidth 84738048000 84828733440 =
    ⟨1293083225385763862916,1293083225385763862983⟩ := by
  change logI (84828733440 / 84738048000 : ℚ) = _
  have hp := rationalPoint 345169 344800 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84828733440 / 84738048000 : ℚ) = 345169/344800 by norm_num,
    logI, hp]
  rfl

theorem w0614_exact : logarithmicWidth 84738048000 84919418880 =
    ⟨2584784829328561208470,2584784829328561208535⟩ := by
  change logI (84919418880 / 84738048000 : ℚ) = _
  have hp := rationalPoint 172769 172400 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84919418880 / 84738048000 : ℚ) = 172769/172400 by norm_num,
    logI, hp]
  rfl

theorem w0615_exact : logarithmicWidth 84738048000 85100789760 =
    ⟨5164054960623326438152,5164054960623326438219⟩ := by
  change logI (85100789760 / 84738048000 : ℚ) = _
  have hp := rationalPoint 86569 86200 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85100789760 / 84738048000 : ℚ) = 86569/86200 by norm_num,
    logI, hp]
  rfl

theorem w0616_exact : logarithmicWidth 84738048000 85463531520 =
    ⟨10306144904982323847806,10306144904982323847873⟩ := by
  change logI (85463531520 / 84738048000 : ℚ) = _
  have hp := rationalPoint 43469 43100 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85463531520 / 84738048000 : ℚ) = 43469/43100 by norm_num,
    logI, hp]
  rfl

theorem w0617_exact : logarithmicWidth 84828733440 84919418880 =
    ⟨1291701603942797345554,1291701603942797345619⟩ := by
  change logI (84919418880 / 84828733440 : ℚ) = _
  have hp := rationalPoint 345538 345169 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (84919418880 / 84828733440 : ℚ) = 345538/345169 by norm_num,
    logI, hp]
  rfl

theorem w0618_exact : logarithmicWidth 84919418880 85010104320 =
    ⟨1290322931792733693014,1290322931792733693079⟩ := by
  change logI (85010104320 / 84919418880 : ℚ) = _
  have hp := rationalPoint 345907 345538 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85010104320 / 84919418880 : ℚ) = 345907/345538 by norm_num,
    logI, hp]
  rfl

theorem w0619_exact : logarithmicWidth 84919418880 85100789760 =
    ⟨2579270131294765229678,2579270131294765229745⟩ := by
  change logI (85100789760 / 84919418880 : ℚ) = _
  have hp := rationalPoint 173138 172769 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85100789760 / 84919418880 : ℚ) = 173138/172769 by norm_num,
    logI, hp]
  rfl

theorem w0620_exact : logarithmicWidth 84977909760 85466480640 =
    ⟨6930677716728599505106,6930677716728599505171⟩ := by
  change logI (85466480640 / 84977909760 : ℚ) = _
  have hp := rationalPoint 86941 86444 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85466480640 / 84977909760 : ℚ) = 86941/86444 by norm_num,
    logI, hp]
  rfl

theorem w0621_exact : logarithmicWidth 84977909760 85955051520 =
    ⟨13821848778039661974048,13821848778039661974113⟩ := by
  change logI (85955051520 / 84977909760 : ℚ) = _
  have hp := rationalPoint 43719 43222 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85955051520 / 84977909760 : ℚ) = 43719/43222 by norm_num,
    logI, hp]
  rfl

theorem w0622_exact : logarithmicWidth 84977909760 86932193280 =
    ⟨27487454740930731527574,27487454740930731527641⟩ := by
  change logI (86932193280 / 84977909760 : ℚ) = _
  have hp := rationalPoint 22108 21611 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86932193280 / 84977909760 : ℚ) = 22108/21611 by norm_num,
    logI, hp]
  rfl

theorem w0623_exact : logarithmicWidth 85010104320 85100789760 =
    ⟨1288947199502031536662,1288947199502031536729⟩ := by
  change logI (85100789760 / 85010104320 : ℚ) = _
  have hp := rationalPoint 346276 345907 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85100789760 / 85010104320 : ℚ) = 346276/345907 by norm_num,
    logI, hp]
  rfl

theorem w0624_exact : logarithmicWidth 85100789760 85191475200 =
    ⟨1287574397677338544284,1287574397677338544349⟩ := by
  change logI (85191475200 / 85100789760 : ℚ) = _
  have hp := rationalPoint 346645 346276 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85191475200 / 85100789760 : ℚ) = 346645/346276 by norm_num,
    logI, hp]
  rfl

theorem w0625_exact : logarithmicWidth 85100789760 85282160640 =
    ⟨2573778914642616173986,2573778914642616174053⟩ := by
  change logI (85282160640 / 85100789760 : ℚ) = _
  have hp := rationalPoint 173507 173138 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85282160640 / 85100789760 : ℚ) = 173507/173138 by norm_num,
    logI, hp]
  rfl

theorem w0626_exact : logarithmicWidth 85100789760 85463531520 =
    ⟨5142089944358997409650,5142089944358997409715⟩ := by
  change logI (85463531520 / 85100789760 : ℚ) = _
  have hp := rationalPoint 86938 86569 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85463531520 / 85100789760 : ℚ) = 86938/86569 by norm_num,
    logI, hp]
  rfl

theorem w0627_exact : logarithmicWidth 85191475200 85282160640 =
    ⟨1286204516965277629702,1286204516965277629767⟩ := by
  change logI (85282160640 / 85191475200 : ℚ) = _
  have hp := rationalPoint 347014 346645 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85282160640 / 85191475200 : ℚ) = 347014/346645 by norm_num,
    logI, hp]
  rfl

theorem w0628_exact : logarithmicWidth 85282160640 85372846080 =
    ⟨1284837548052234525680,1284837548052234525747⟩ := by
  change logI (85372846080 / 85282160640 : ℚ) = _
  have hp := rationalPoint 347383 347014 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85372846080 / 85282160640 : ℚ) = 347383/347014 by norm_num,
    logI, hp]
  rfl

theorem w0629_exact : logarithmicWidth 85282160640 85463531520 =
    ⟨2568311029716381235658,2568311029716381235723⟩ := by
  change logI (85463531520 / 85282160640 : ℚ) = _
  have hp := rationalPoint 173876 173507 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85463531520 / 85282160640 : ℚ) = 173876/173507 by norm_num,
    logI, hp]
  rfl

theorem w0630_exact : logarithmicWidth 85372846080 85463531520 =
    ⟨1283473481664146709974,1283473481664146710041⟩ := by
  change logI (85463531520 / 85372846080 : ℚ) = _
  have hp := rationalPoint 347752 347383 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85463531520 / 85372846080 : ℚ) = 347752/347383 by norm_num,
    logI, hp]
  rfl

theorem w0631_exact : logarithmicWidth 85463531520 85554216960 =
    ⟨1282112308566293674502,1282112308566293674569⟩ := by
  change logI (85554216960 / 85463531520 : ℚ) = _
  have hp := rationalPoint 348121 347752 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85554216960 / 85463531520 : ℚ) = 348121/347752 by norm_num,
    logI, hp]
  rfl

theorem w0632_exact : logarithmicWidth 85463531520 85644902400 =
    ⟨2562866328129382202180,2562866328129382202245⟩ := by
  change logI (85644902400 / 85463531520 : ℚ) = _
  have hp := rationalPoint 174245 173876 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85644902400 / 85463531520 : ℚ) = 174245/173876 by norm_num,
    logI, hp]
  rfl

theorem w0633_exact : logarithmicWidth 85463531520 85826273280 =
    ⟨5120310990879954405276,5120310990879954405341⟩ := by
  change logI (85826273280 / 85463531520 : ℚ) = _
  have hp := rationalPoint 87307 86938 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85826273280 / 85463531520 : ℚ) = 87307/86938 by norm_num,
    logI, hp]
  rfl

theorem w0634_exact : logarithmicWidth 85463531520 86189015040 =
    ⟨10219026736863373542544,10219026736863373542609⟩ := by
  change logI (86189015040 / 85463531520 : ℚ) = _
  have hp := rationalPoint 43838 43469 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86189015040 / 85463531520 : ℚ) = 43838/43469 by norm_num,
    logI, hp]
  rfl

theorem w0635_exact : logarithmicWidth 85466480640 85955051520 =
    ⟨6891171061311062468934,6891171061311062468999⟩ := by
  change logI (85955051520 / 85466480640 : ℚ) = _
  have hp := rationalPoint 87438 86941 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85955051520 / 85466480640 : ℚ) = 87438/86941 by norm_num,
    logI, hp]
  rfl

theorem w0636_exact : logarithmicWidth 85554216960 85644902400 =
    ⟨1280754019563088527676,1280754019563088527741⟩ := by
  change logI (85644902400 / 85554216960 : ℚ) = _
  have hp := rationalPoint 348490 348121 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85644902400 / 85554216960 : ℚ) = 348490/348121 by norm_num,
    logI, hp]
  rfl

theorem w0637_exact : logarithmicWidth 85644902400 85735587840 =
    ⟨1279398605497870919986,1279398605497870920051⟩ := by
  change logI (85735587840 / 85644902400 : ℚ) = _
  have hp := rationalPoint 348859 348490 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85735587840 / 85644902400 : ℚ) = 348859/348490 by norm_num,
    logI, hp]
  rfl

theorem w0638_exact : logarithmicWidth 85644902400 85826273280 =
    ⟨2557444662750572203090,2557444662750572203157⟩ := by
  change logI (85826273280 / 85644902400 : ℚ) = _
  have hp := rationalPoint 174614 174245 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85826273280 / 85644902400 : ℚ) = 174614/174245 by norm_num,
    logI, hp]
  rfl

theorem w0639_exact : logarithmicWidth 85735587840 85826273280 =
    ⟨1278046057252701283102,1278046057252701283167⟩ := by
  change logI (85826273280 / 85735587840 : ℚ) = _
  have hp := rationalPoint 349228 348859 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85826273280 / 85735587840 : ℚ) = 349228/348859 by norm_num,
    logI, hp]
  rfl

theorem w0640_exact : logarithmicWidth 85826273280 85916958720 =
    ⟨1276696365748156372730,1276696365748156372795⟩ := by
  change logI (85916958720 / 85826273280 : ℚ) = _
  have hp := rationalPoint 349597 349228 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (85916958720 / 85826273280 : ℚ) = 349597/349228 by norm_num,
    logI, hp]
  rfl

theorem w0641_exact : logarithmicWidth 85826273280 86007644160 =
    ⟨2552045887691282478326,2552045887691282478391⟩ := by
  change logI (86007644160 / 85826273280 : ℚ) = _
  have hp := rationalPoint 174983 174614 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86007644160 / 85826273280 : ℚ) = 174983/174614 by norm_num,
    logI, hp]
  rfl

theorem w0642_exact : logarithmicWidth 85826273280 86189015040 =
    ⟨5098715745983419137264,5098715745983419137329⟩ := by
  change logI (86189015040 / 85826273280 : ℚ) = _
  have hp := rationalPoint 87676 87307 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86189015040 / 85826273280 : ℚ) = 87676/87307 by norm_num,
    logI, hp]
  rfl

theorem w0643_exact : logarithmicWidth 85916958720 86007644160 =
    ⟨1275349521943126105590,1275349521943126105657⟩ := by
  change logI (86007644160 / 85916958720 : ℚ) = _
  have hp := rationalPoint 349966 349597 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86007644160 / 85916958720 : ℚ) = 349966/349597 by norm_num,
    logI, hp]
  rfl

theorem w0644_exact : logarithmicWidth 85955051520 86443622400 =
    ⟨6852112250575196738516,6852112250575196738581⟩ := by
  change logI (86443622400 / 85955051520 : ℚ) = _
  have hp := rationalPoint 87935 87438 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86443622400 / 85955051520 : ℚ) = 87935/87438 by norm_num,
    logI, hp]
  rfl

theorem w0645_exact : logarithmicWidth 85955051520 86932193280 =
    ⟨13665605962891069553522,13665605962891069553589⟩ := by
  change logI (86932193280 / 85955051520 : ℚ) = _
  have hp := rationalPoint 44216 43719 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86932193280 / 85955051520 : ℚ) = 44216/43719 by norm_num,
    logI, hp]
  rfl

theorem w0646_exact : logarithmicWidth 86007644160 86098329600 =
    ⟨1274005516834611681058,1274005516834611681123⟩ := by
  change logI (86098329600 / 86007644160 : ℚ) = _
  have hp := rationalPoint 350335 349966 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86098329600 / 86007644160 : ℚ) = 350335/349966 by norm_num,
    logI, hp]
  rfl

theorem w0647_exact : logarithmicWidth 86007644160 86189015040 =
    ⟨2546669858292136658938,2546669858292136659005⟩ := by
  change logI (86189015040 / 86007644160 : ℚ) = _
  have hp := rationalPoint 175352 174983 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86189015040 / 86007644160 : ℚ) = 175352/174983 by norm_num,
    logI, hp]
  rfl

theorem w0648_exact : logarithmicWidth 86098329600 86189015040 =
    ⟨1272664341457524977874,1272664341457524977939⟩ := by
  change logI (86189015040 / 86098329600 : ℚ) = _
  have hp := rationalPoint 350704 350335 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86189015040 / 86098329600 : ℚ) = 350704/350335 by norm_num,
    logI, hp]
  rfl

theorem w0649_exact : logarithmicWidth 86189015040 86279700480 =
    ⟨1271325986884489216636,1271325986884489216703⟩ := by
  change logI (86279700480 / 86189015040 : ℚ) = _
  have hp := rationalPoint 351073 350704 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86279700480 / 86189015040 : ℚ) = 351073/350704 by norm_num,
    logI, hp]
  rfl

theorem w0650_exact : logarithmicWidth 86189015040 86370385920 =
    ⟨2541316431110130095366,2541316431110130095431⟩ := by
  change logI (86370385920 / 86189015040 : ℚ) = _
  have hp := rationalPoint 175721 175352 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86370385920 / 86189015040 : ℚ) = 175721/175352 by norm_num,
    logI, hp]
  rfl

theorem w0651_exact : logarithmicWidth 86189015040 86551756800 =
    ⟨5077301895016001904936,5077301895016001905001⟩ := by
  change logI (86551756800 / 86189015040 : ℚ) = _
  have hp := rationalPoint 88045 87676 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86551756800 / 86189015040 : ℚ) = 88045/87676 by norm_num,
    logI, hp]
  rfl

theorem w0652_exact : logarithmicWidth 86189015040 86914498560 =
    ⟨10133369057062664166010,10133369057062664166077⟩ := by
  change logI (86914498560 / 86189015040 : ℚ) = _
  have hp := rationalPoint 44207 43838 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86914498560 / 86189015040 : ℚ) = 44207/43838 by norm_num,
    logI, hp]
  rfl

theorem w0653_exact : logarithmicWidth 86279700480 86370385920 =
    ⟨1269990444225640878724,1269990444225640878791⟩ := by
  change logI (86370385920 / 86279700480 : ℚ) = _
  have hp := rationalPoint 351442 351073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86370385920 / 86279700480 : ℚ) = 351442/351073 by norm_num,
    logI, hp]
  rfl

theorem w0654_exact : logarithmicWidth 86370385920 86461071360 =
    ⟨1268657704628432872426,1268657704628432872493⟩ := by
  change logI (86461071360 / 86370385920 : ℚ) = _
  have hp := rationalPoint 351811 351442 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86461071360 / 86370385920 : ℚ) = 351811/351442 by norm_num,
    logI, hp]
  rfl

theorem w0655_exact : logarithmicWidth 86370385920 86551756800 =
    ⟨2535985463905871809564,2535985463905871809629⟩ := by
  change logI (86551756800 / 86370385920 : ℚ) = _
  have hp := rationalPoint 176090 175721 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86551756800 / 86370385920 : ℚ) = 176090/175721 by norm_num,
    logI, hp]
  rfl

theorem w0656_exact : logarithmicWidth 86443622400 86932193280 =
    ⟨6813493712315872815002,6813493712315872815069⟩ := by
  change logI (86932193280 / 86443622400 : ℚ) = _
  have hp := rationalPoint 88432 87935 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86932193280 / 86443622400 : ℚ) = 88432/87935 by norm_num,
    logI, hp]
  rfl

theorem w0657_exact : logarithmicWidth 86461071360 86551756800 =
    ⟨1267327759277438937132,1267327759277438937197⟩ := by
  change logI (86551756800 / 86461071360 : ℚ) = _
  have hp := rationalPoint 352180 351811 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86551756800 / 86461071360 : ℚ) = 352180/351811 by norm_num,
    logI, hp]
  rfl

theorem w0658_exact : logarithmicWidth 86551756800 86642442240 =
    ⟨1266000599394159276494,1266000599394159276561⟩ := by
  change logI (86642442240 / 86551756800 : ℚ) = _
  have hp := rationalPoint 352549 352180 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86642442240 / 86551756800 : ℚ) = 352549/352180 by norm_num,
    logI, hp]
  rfl

theorem w0659_exact : logarithmicWidth 86551756800 86733127680 =
    ⟨2530676815630986688092,2530676815630986688159⟩ := by
  change logI (86733127680 / 86551756800 : ℚ) = _
  have hp := rationalPoint 176459 176090 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86733127680 / 86551756800 : ℚ) = 176459/176090 by norm_num,
    logI, hp]
  rfl

theorem w0660_exact : logarithmicWidth 86551756800 86914498560 =
    ⟨5056067162046662261072,5056067162046662261139⟩ := by
  change logI (86914498560 / 86551756800 : ℚ) = _
  have hp := rationalPoint 88414 88045 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86914498560 / 86551756800 : ℚ) = 88414/88045 by norm_num,
    logI, hp]
  rfl

theorem w0661_exact : logarithmicWidth 86642442240 86733127680 =
    ⟨1264676216236827411590,1264676216236827411655⟩ := by
  change logI (86733127680 / 86642442240 : ℚ) = _
  have hp := rationalPoint 352918 352549 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86733127680 / 86642442240 : ℚ) = 352918/352549 by norm_num,
    logI, hp]
  rfl

theorem w0662_exact : logarithmicWidth 86696263680 88902205440 =
    ⟨30375666307484176709974,30375666307484176710041⟩ := by
  change logI (88902205440 / 86696263680 : ℚ) = _
  have hp := rationalPoint 22609 22048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (88902205440 / 86696263680 : ℚ) = 22609/22048 by norm_num,
    logI, hp]
  rfl

theorem w0663_exact : logarithmicWidth 86696263680 91108147200 =
    ⟨60006778277645805794622,60006778277645805794687⟩ := by
  change logI (91108147200 / 86696263680 : ℚ) = _
  have hp := rationalPoint 11585 11024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (91108147200 / 86696263680 : ℚ) = 11585/11024 by norm_num,
    logI, hp]
  rfl

theorem w0664_exact : logarithmicWidth 86696263680 95520030720 =
    ⟨117175356546291524996786,117175356546291524996853⟩ := by
  change logI (95520030720 / 86696263680 : ℚ) = _
  have hp := rationalPoint 6073 5512 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (95520030720 / 86696263680 : ℚ) = 6073/5512 by norm_num,
    logI, hp]
  rfl

theorem w0665_exact : logarithmicWidth 86696263680 104343797760 =
    ⟨223990267665546316359058,223990267665546316359123⟩ := by
  change logI (104343797760 / 86696263680 : ℚ) = _
  have hp := rationalPoint 3317 2756 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104343797760 / 86696263680 : ℚ) = 3317/2756 by norm_num,
    logI, hp]
  rfl

theorem w0666_exact : logarithmicWidth 86696263680 121991331840 =
    ⟨412895561726131526996454,412895561726131526996521⟩ := by
  change logI (121991331840 / 86696263680 : ℚ) = _
  have hp := rationalPoint 1939 1378 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121991331840 / 86696263680 : ℚ) = 1939/1378 by norm_num,
    logI, hp]
  rfl

theorem w0667_exact : logarithmicWidth 86696263680 157286400000 =
    ⟨720105803065473444258612,720105803065473444258677⟩ := by
  change logI (157286400000 / 86696263680 : ℚ) = _
  have hp := rationalPoint 1250 689 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 86696263680 : ℚ) = 1250/689 by norm_num,
    logI, hp]
  rfl

theorem w0668_exact : logarithmicWidth 86733127680 86823813120 =
    ⟨1263354601100218245124,1263354601100218245191⟩ := by
  change logI (86823813120 / 86733127680 : ℚ) = _
  have hp := rationalPoint 353287 352918 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86823813120 / 86733127680 : ℚ) = 353287/352918 by norm_num,
    logI, hp]
  rfl

theorem w0669_exact : logarithmicWidth 86733127680 86914498560 =
    ⟨2525390346415675572976,2525390346415675573041⟩ := by
  change logI (86914498560 / 86733127680 : ℚ) = _
  have hp := rationalPoint 176828 176459 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86914498560 / 86733127680 : ℚ) = 176828/176459 by norm_num,
    logI, hp]
  rfl

theorem w0670_exact : logarithmicWidth 86823813120 86914498560 =
    ⟨1262035745315457327844,1262035745315457327911⟩ := by
  change logI (86914498560 / 86823813120 : ℚ) = _
  have hp := rationalPoint 353656 353287 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86914498560 / 86823813120 : ℚ) = 353656/353287 by norm_num,
    logI, hp]
  rfl

theorem w0671_exact : logarithmicWidth 86914498560 87005184000 =
    ⟨1260719640249831318392,1260719640249831318457⟩ := by
  change logI (87005184000 / 86914498560 : ℚ) = _
  have hp := rationalPoint 354025 353656 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (87005184000 / 86914498560 : ℚ) = 354025/353656 by norm_num,
    logI, hp]
  rfl

#print axioms w0544_exact
#print axioms w0545_exact
#print axioms w0546_exact
#print axioms w0547_exact
#print axioms w0548_exact
#print axioms w0549_exact
#print axioms w0550_exact
#print axioms w0551_exact
#print axioms w0552_exact
#print axioms w0553_exact
#print axioms w0554_exact
#print axioms w0555_exact
#print axioms w0556_exact
#print axioms w0557_exact
#print axioms w0558_exact
#print axioms w0559_exact
#print axioms w0560_exact
#print axioms w0561_exact
#print axioms w0562_exact
#print axioms w0563_exact
#print axioms w0564_exact
#print axioms w0565_exact
#print axioms w0566_exact
#print axioms w0567_exact
#print axioms w0568_exact
#print axioms w0569_exact
#print axioms w0570_exact
#print axioms w0571_exact
#print axioms w0572_exact
#print axioms w0573_exact
#print axioms w0574_exact
#print axioms w0575_exact
#print axioms w0576_exact
#print axioms w0577_exact
#print axioms w0578_exact
#print axioms w0579_exact
#print axioms w0580_exact
#print axioms w0581_exact
#print axioms w0582_exact
#print axioms w0583_exact
#print axioms w0584_exact
#print axioms w0585_exact
#print axioms w0586_exact
#print axioms w0587_exact
#print axioms w0588_exact
#print axioms w0589_exact
#print axioms w0590_exact
#print axioms w0591_exact
#print axioms w0592_exact
#print axioms w0593_exact
#print axioms w0594_exact
#print axioms w0595_exact
#print axioms w0596_exact
#print axioms w0597_exact
#print axioms w0598_exact
#print axioms w0599_exact
#print axioms w0600_exact
#print axioms w0601_exact
#print axioms w0602_exact
#print axioms w0603_exact
#print axioms w0604_exact
#print axioms w0605_exact
#print axioms w0606_exact
#print axioms w0607_exact
#print axioms w0608_exact
#print axioms w0609_exact
#print axioms w0610_exact
#print axioms w0611_exact
#print axioms w0612_exact
#print axioms w0613_exact
#print axioms w0614_exact
#print axioms w0615_exact
#print axioms w0616_exact
#print axioms w0617_exact
#print axioms w0618_exact
#print axioms w0619_exact
#print axioms w0620_exact
#print axioms w0621_exact
#print axioms w0622_exact
#print axioms w0623_exact
#print axioms w0624_exact
#print axioms w0625_exact
#print axioms w0626_exact
#print axioms w0627_exact
#print axioms w0628_exact
#print axioms w0629_exact
#print axioms w0630_exact
#print axioms w0631_exact
#print axioms w0632_exact
#print axioms w0633_exact
#print axioms w0634_exact
#print axioms w0635_exact
#print axioms w0636_exact
#print axioms w0637_exact
#print axioms w0638_exact
#print axioms w0639_exact
#print axioms w0640_exact
#print axioms w0641_exact
#print axioms w0642_exact
#print axioms w0643_exact
#print axioms w0644_exact
#print axioms w0645_exact
#print axioms w0646_exact
#print axioms w0647_exact
#print axioms w0648_exact
#print axioms w0649_exact
#print axioms w0650_exact
#print axioms w0651_exact
#print axioms w0652_exact
#print axioms w0653_exact
#print axioms w0654_exact
#print axioms w0655_exact
#print axioms w0656_exact
#print axioms w0657_exact
#print axioms w0658_exact
#print axioms w0659_exact
#print axioms w0660_exact
#print axioms w0661_exact
#print axioms w0662_exact
#print axioms w0663_exact
#print axioms w0664_exact
#print axioms w0665_exact
#print axioms w0666_exact
#print axioms w0667_exact
#print axioms w0668_exact
#print axioms w0669_exact
#print axioms w0670_exact
#print axioms w0671_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0544To0671
