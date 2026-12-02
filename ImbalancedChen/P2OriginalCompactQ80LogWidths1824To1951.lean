import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 1824 through 1951.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1824To1951

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1824_exact : logarithmicWidth 129193574400 129437859840 =
    ⟨2283736812293063118368,2283736812293063118435⟩ := by
  change logI (129437859840 / 129193574400 : ℚ) = _
  have hp := rationalPoint 263342 262845 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129437859840 / 129193574400 : ℚ) = 263342/262845 by norm_num,
    logI, hp]
  rfl

theorem w1825_exact : logarithmicWidth 129315717120 129437859840 =
    ⟨1141329140940209828674,1141329140940209828741⟩ := by
  change logI (129437859840 / 129315717120 : ℚ) = _
  have hp := rationalPoint 526684 526187 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129437859840 / 129315717120 : ℚ) = 526684/526187 by norm_num,
    logI, hp]
  rfl

theorem w1826_exact : logarithmicWidth 129355284480 129536655360 =
    ⟨1693864828428343895042,1693864828428343895107⟩ := by
  change logI (129536655360 / 129355284480 : ℚ) = _
  have hp := rationalPoint 263543 263174 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129536655360 / 129355284480 : ℚ) = 263543/263174 by norm_num,
    logI, hp]
  rfl

theorem w1827_exact : logarithmicWidth 129355284480 129718026240 =
    ⟨3385359648701414286408,3385359648701414286475⟩ := by
  change logI (129718026240 / 129355284480 : ℚ) = _
  have hp := rationalPoint 131956 131587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129718026240 / 129355284480 : ℚ) = 131956/131587 by norm_num,
    logI, hp]
  rfl

theorem w1828_exact : logarithmicWidth 129437859840 129682145280 =
    ⟨2279430823007166112770,2279430823007166112837⟩ := by
  change logI (129682145280 / 129437859840 : ℚ) = _
  have hp := rationalPoint 263839 263342 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129682145280 / 129437859840 : ℚ) = 263839/263342 by norm_num,
    logI, hp]
  rfl

theorem w1829_exact : logarithmicWidth 129437859840 129926430720 =
    ⟨4554571864073149153110,4554571864073149153175⟩ := by
  change logI (129926430720 / 129437859840 : ℚ) = _
  have hp := rationalPoint 132168 131671 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129926430720 / 129437859840 : ℚ) = 132168/131671 by norm_num,
    logI, hp]
  rfl

theorem w1830_exact : logarithmicWidth 129536655360 129718026240 =
    ⟨1691494820273070391366,1691494820273070391431⟩ := by
  change logI (129718026240 / 129536655360 : ℚ) = _
  have hp := rationalPoint 263912 263543 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129718026240 / 129536655360 : ℚ) = 263912/263543 by norm_num,
    logI, hp]
  rfl

theorem w1831_exact : logarithmicWidth 129682145280 129926430720 =
    ⟨2275141041065983040338,2275141041065983040403⟩ := by
  change logI (129926430720 / 129682145280 : ℚ) = _
  have hp := rationalPoint 264336 263839 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129926430720 / 129682145280 : ℚ) = 264336/263839 by norm_num,
    logI, hp]
  rfl

theorem w1832_exact : logarithmicWidth 129712128000 130815098880 =
    ⟨10236303956478202200246,10236303956478202200313⟩ := by
  change logI (130815098880 / 129712128000 : ℚ) = _
  have hp := rationalPoint 66536 65975 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130815098880 / 129712128000 : ℚ) = 66536/65975 by norm_num,
    logI, hp]
  rfl

theorem w1833_exact : logarithmicWidth 129718026240 129899397120 =
    ⟨1689131434950259361034,1689131434950259361101⟩ := by
  change logI (129899397120 / 129718026240 : ℚ) = _
  have hp := rationalPoint 264281 263912 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129899397120 / 129718026240 : ℚ) = 264281/263912 by norm_num,
    logI, hp]
  rfl

theorem w1834_exact : logarithmicWidth 129718026240 130080768000 =
    ⟨3375906079688292250896,3375906079688292250963⟩ := by
  change logI (130080768000 / 129718026240 : ℚ) = _
  have hp := rationalPoint 132325 131956 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130080768000 / 129718026240 : ℚ) = 132325/131956 by norm_num,
    logI, hp]
  rfl

theorem w1835_exact : logarithmicWidth 129718026240 130443509760 =
    ⟨6742411241286565895952,6742411241286565896017⟩ := by
  change logI (130443509760 / 129718026240 : ℚ) = _
  have hp := rationalPoint 66347 65978 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130443509760 / 129718026240 : ℚ) = 66347/65978 by norm_num,
    logI, hp]
  rfl

theorem w1836_exact : logarithmicWidth 129718026240 131168993280 =
    ⟨13447427225605768303084,13447427225605768303149⟩ := by
  change logI (131168993280 / 129718026240 : ℚ) = _
  have hp := rationalPoint 33358 32989 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131168993280 / 129718026240 : ℚ) = 33358/32989 by norm_num,
    logI, hp]
  rfl

theorem w1837_exact : logarithmicWidth 129804288000 129926430720 =
    ⟨1137035307173651859486,1137035307173651859551⟩ := by
  change logI (129926430720 / 129804288000 : ℚ) = _
  have hp := rationalPoint 528672 528175 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129926430720 / 129804288000 : ℚ) = 528672/528175 by norm_num,
    logI, hp]
  rfl

theorem w1838_exact : logarithmicWidth 129899397120 130080768000 =
    ⟨1686774644738032889858,1686774644738032889923⟩ := by
  change logI (130080768000 / 129899397120 : ℚ) = _
  have hp := rationalPoint 264650 264281 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130080768000 / 129899397120 : ℚ) = 264650/264281 by norm_num,
    logI, hp]
  rfl

theorem w1839_exact : logarithmicWidth 129926430720 130170716160 =
    ⟨2270867375136954848006,2270867375136954848071⟩ := by
  change logI (130170716160 / 129926430720 : ℚ) = _
  have hp := rationalPoint 264833 264336 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130170716160 / 129926430720 : ℚ) = 264833/264336 by norm_num,
    logI, hp]
  rfl

theorem w1840_exact : logarithmicWidth 129926430720 130415001600 =
    ⟨4537477109709434199980,4537477109709434200045⟩ := by
  change logI (130415001600 / 129926430720 : ℚ) = _
  have hp := rationalPoint 132665 132168 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130415001600 / 129926430720 : ℚ) = 132665/132168 by norm_num,
    logI, hp]
  rfl

theorem w1841_exact : logarithmicWidth 129926430720 130903572480 =
    ⟨9057987309446115583322,9057987309446115583389⟩ := by
  change logI (130903572480 / 129926430720 : ℚ) = _
  have hp := rationalPoint 66581 66084 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130903572480 / 129926430720 : ℚ) = 66581/66084 by norm_num,
    logI, hp]
  rfl

theorem w1842_exact : logarithmicWidth 129926430720 131880714240 =
    ⟨18048611233779074442138,18048611233779074442203⟩ := by
  change logI (131880714240 / 129926430720 : ℚ) = _
  have hp := rationalPoint 33539 33042 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131880714240 / 129926430720 : ℚ) = 33539/33042 by norm_num,
    logI, hp]
  rfl

theorem w1843_exact : logarithmicWidth 129926430720 133834997760 =
    ⟨35831725295678861809250,35831725295678861809315⟩ := by
  change logI (133834997760 / 129926430720 : ℚ) = _
  have hp := rationalPoint 17018 16521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133834997760 / 129926430720 : ℚ) = 17018/16521 by norm_num,
    logI, hp]
  rfl

theorem w1844_exact : logarithmicWidth 130080768000 130262138880 =
    ⟨1684424422069015309358,1684424422069015309425⟩ := by
  change logI (130262138880 / 130080768000 : ℚ) = _
  have hp := rationalPoint 265019 264650 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130262138880 / 130080768000 : ℚ) = 265019/264650 by norm_num,
    logI, hp]
  rfl

theorem w1845_exact : logarithmicWidth 130080768000 130443509760 =
    ⟨3366505161598273645050,3366505161598273645117⟩ := by
  change logI (130443509760 / 130080768000 : ℚ) = _
  have hp := rationalPoint 132694 132325 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130443509760 / 130080768000 : ℚ) = 132694/132325 by norm_num,
    logI, hp]
  rfl

theorem w1846_exact : logarithmicWidth 130170716160 130415001600 =
    ⟨2266609734572479351970,2266609734572479352035⟩ := by
  change logI (130415001600 / 130170716160 : ℚ) = _
  have hp := rationalPoint 265330 264833 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130415001600 / 130170716160 : ℚ) = 265330/264833 by norm_num,
    logI, hp]
  rfl

theorem w1847_exact : logarithmicWidth 130262138880 130443509760 =
    ⟨1682080739529258335684,1682080739529258335751⟩ := by
  change logI (130443509760 / 130262138880 : ℚ) = _
  have hp := rationalPoint 265388 265019 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130443509760 / 130262138880 : ℚ) = 265388/265019 by norm_num,
    logI, hp]
  rfl

theorem w1848_exact : logarithmicWidth 130292858880 130415001600 =
    ⟨1132773660278640357886,1132773660278640357953⟩ := by
  change logI (130415001600 / 130292858880 : ℚ) = _
  have hp := rationalPoint 530660 530163 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130415001600 / 130292858880 : ℚ) = 530660/530163 by norm_num,
    logI, hp]
  rfl

theorem w1849_exact : logarithmicWidth 130415001600 130659287040 =
    ⟨2262368029403502131484,2262368029403502131549⟩ := by
  change logI (130659287040 / 130415001600 : ℚ) = _
  have hp := rationalPoint 265827 265330 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130659287040 / 130415001600 : ℚ) = 265827/265330 by norm_num,
    logI, hp]
  rfl

theorem w1850_exact : logarithmicWidth 130415001600 130903572480 =
    ⟨4520510199736681383338,4520510199736681383405⟩ := by
  change logI (130903572480 / 130415001600 : ℚ) = _
  have hp := rationalPoint 133162 132665 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130903572480 / 130415001600 : ℚ) = 133162/132665 by norm_num,
    logI, hp]
  rfl

theorem w1851_exact : logarithmicWidth 130443509760 130624880640 =
    ⟨1679743569857175169354,1679743569857175169419⟩ := by
  change logI (130624880640 / 130443509760 : ℚ) = _
  have hp := rationalPoint 265757 265388 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130624880640 / 130443509760 : ℚ) = 265757/265388 by norm_num,
    logI, hp]
  rfl

theorem w1852_exact : logarithmicWidth 130443509760 130806251520 =
    ⟨3357156455799658638118,3357156455799658638183⟩ := by
  change logI (130806251520 / 130443509760 : ℚ) = _
  have hp := rationalPoint 133063 132694 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130806251520 / 130443509760 : ℚ) = 133063/132694 by norm_num,
    logI, hp]
  rfl

theorem w1853_exact : logarithmicWidth 130443509760 131168993280 =
    ⟨6705015984319202407128,6705015984319202407195⟩ := by
  change logI (131168993280 / 130443509760 : ℚ) = _
  have hp := rationalPoint 66716 66347 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131168993280 / 130443509760 : ℚ) = 66716/66347 by norm_num,
    logI, hp]
  rfl

theorem w1854_exact : logarithmicWidth 130624880640 130806251520 =
    ⟨1677412885942483468758,1677412885942483468823⟩ := by
  change logI (130806251520 / 130624880640 : ℚ) = _
  have hp := rationalPoint 266126 265757 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130806251520 / 130624880640 : ℚ) = 266126/265757 by norm_num,
    logI, hp]
  rfl

theorem w1855_exact : logarithmicWidth 130659287040 130903572480 =
    ⟨2258142170333179251854,2258142170333179251919⟩ := by
  change logI (130903572480 / 130659287040 : ℚ) = _
  have hp := rationalPoint 266324 265827 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130903572480 / 130659287040 : ℚ) = 266324/265827 by norm_num,
    logI, hp]
  rfl

theorem w1856_exact : logarithmicWidth 130781429760 130903572480 =
    ⟨1128543839694059132964,1128543839694059133031⟩ := by
  change logI (130903572480 / 130781429760 : ℚ) = _
  have hp := rationalPoint 532648 532151 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130903572480 / 130781429760 : ℚ) = 532648/532151 by norm_num,
    logI, hp]
  rfl

theorem w1857_exact : logarithmicWidth 130806251520 130987622400 =
    ⟨1675088660825157111382,1675088660825157111447⟩ := by
  change logI (130987622400 / 130806251520 : ℚ) = _
  have hp := rationalPoint 266495 266126 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130987622400 / 130806251520 : ℚ) = 266495/266126 by norm_num,
    logI, hp]
  rfl

theorem w1858_exact : logarithmicWidth 130806251520 131168993280 =
    ⟨3347859528519543769006,3347859528519543769071⟩ := by
  change logI (131168993280 / 130806251520 : ℚ) = _
  have hp := rationalPoint 133432 133063 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131168993280 / 130806251520 : ℚ) = 133432/133063 by norm_num,
    logI, hp]
  rfl

theorem w1859_exact : logarithmicWidth 130815098880 131918069760 =
    ⟨10150357606749719291140,10150357606749719291205⟩ := by
  change logI (131918069760 / 130815098880 : ℚ) = _
  have hp := rationalPoint 67097 66536 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131918069760 / 130815098880 : ℚ) = 67097/66536 by norm_num,
    logI, hp]
  rfl

theorem w1860_exact : logarithmicWidth 130815098880 133021040640 =
    ⟨20216200105503634457248,20216200105503634457315⟩ := by
  change logI (133021040640 / 130815098880 : ℚ) = _
  have hp := rationalPoint 33829 33268 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133021040640 / 130815098880 : ℚ) = 33829/33268 by norm_num,
    logI, hp]
  rfl

theorem w1861_exact : logarithmicWidth 130815098880 135226982400 =
    ⟨40099888626931955378992,40099888626931955379059⟩ := by
  change logI (135226982400 / 130815098880 : ℚ) = _
  have hp := rationalPoint 17195 16634 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135226982400 / 130815098880 : ℚ) = 17195/16634 by norm_num,
    logI, hp]
  rfl

theorem w1862_exact : logarithmicWidth 130815098880 139638865920 =
    ⟨78912262370158619932176,78912262370158619932241⟩ := by
  change logI (139638865920 / 130815098880 : ℚ) = _
  have hp := rationalPoint 8878 8317 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (139638865920 / 130815098880 : ℚ) = 8878/8317 by norm_num,
    logI, hp]
  rfl

theorem w1863_exact : logarithmicWidth 130903572480 131147857920 =
    ⟨2253932068730610879216,2253932068730610879281⟩ := by
  change logI (131147857920 / 130903572480 : ℚ) = _
  have hp := rationalPoint 266821 266324 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131147857920 / 130903572480 : ℚ) = 266821/266324 by norm_num,
    logI, hp]
  rfl

theorem w1864_exact : logarithmicWidth 130903572480 131392143360 =
    ⟨4503669705355255742844,4503669705355255742911⟩ := by
  change logI (131392143360 / 130903572480 : ℚ) = _
  have hp := rationalPoint 133659 133162 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131392143360 / 130903572480 : ℚ) = 133659/133162 by norm_num,
    logI, hp]
  rfl

theorem w1865_exact : logarithmicWidth 130903572480 131880714240 =
    ⟨8990623924332958858812,8990623924332958858877⟩ := by
  change logI (131880714240 / 130903572480 : ℚ) = _
  have hp := rationalPoint 67078 66581 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131880714240 / 130903572480 : ℚ) = 67078/66581 by norm_num,
    logI, hp]
  rfl

theorem w1866_exact : logarithmicWidth 130987622400 131168993280 =
    ⟨1672770867694386657620,1672770867694386657687⟩ := by
  change logI (131168993280 / 130987622400 : ℚ) = _
  have hp := rationalPoint 266864 266495 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131168993280 / 130987622400 : ℚ) = 266864/266495 by norm_num,
    logI, hp]
  rfl

theorem w1867_exact : logarithmicWidth 131147857920 131392143360 =
    ⟨2249737636624644863622,2249737636624644863689⟩ := by
  change logI (131392143360 / 131147857920 : ℚ) = _
  have hp := rationalPoint 267318 266821 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131392143360 / 131147857920 : ℚ) = 267318/266821 by norm_num,
    logI, hp]
  rfl

theorem w1868_exact : logarithmicWidth 131168993280 131350364160 =
    ⟨1670459479887548433010,1670459479887548433075⟩ := by
  change logI (131350364160 / 131168993280 : ℚ) = _
  have hp := rationalPoint 267233 266864 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131350364160 / 131168993280 : ℚ) = 267233/266864 by norm_num,
    logI, hp]
  rfl

theorem w1869_exact : logarithmicWidth 131168993280 131531735040 =
    ⟨3338613950776730578640,3338613950776730578705⟩ := by
  change logI (131531735040 / 131168993280 : ℚ) = _
  have hp := rationalPoint 133801 133432 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131531735040 / 131168993280 : ℚ) = 133801/133432 by norm_num,
    logI, hp]
  rfl

theorem w1870_exact : logarithmicWidth 131168993280 131894476800 =
    ⟨6668033249092473455478,6668033249092473455543⟩ := by
  change logI (131894476800 / 131168993280 : ℚ) = _
  have hp := rationalPoint 67085 66716 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131894476800 / 131168993280 : ℚ) = 67085/66716 by norm_num,
    logI, hp]
  rfl

theorem w1871_exact : logarithmicWidth 131168993280 132619960320 =
    ⟨13299489496092049306608,13299489496092049306675⟩ := by
  change logI (132619960320 / 131168993280 : ℚ) = _
  have hp := rationalPoint 33727 33358 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132619960320 / 131168993280 : ℚ) = 33727/33358 by norm_num,
    logI, hp]
  rfl

theorem w1872_exact : logarithmicWidth 131270000640 131392143360 =
    ⟨1124345490224155212572,1124345490224155212639⟩ := by
  change logI (131392143360 / 131270000640 : ℚ) = _
  have hp := rationalPoint 534636 534139 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131392143360 / 131270000640 : ℚ) = 534636/534139 by norm_num,
    logI, hp]
  rfl

theorem w1873_exact : logarithmicWidth 131350364160 131531735040 =
    ⟨1668154470889182145626,1668154470889182145693⟩ := by
  change logI (131531735040 / 131350364160 : ℚ) = _
  have hp := rationalPoint 267602 267233 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131531735040 / 131350364160 : ℚ) = 267602/267233 by norm_num,
    logI, hp]
  rfl

theorem w1874_exact : logarithmicWidth 131392143360 131636428800 =
    ⟨2245558786697749380652,2245558786697749380717⟩ := by
  change logI (131636428800 / 131392143360 : ℚ) = _
  have hp := rationalPoint 267815 267318 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131636428800 / 131392143360 : ℚ) = 267815/267318 by norm_num,
    logI, hp]
  rfl

theorem w1875_exact : logarithmicWidth 131392143360 131880714240 =
    ⟨4486954218977703115964,4486954218977703116031⟩ := by
  change logI (131880714240 / 131392143360 : ℚ) = _
  have hp := rationalPoint 134156 133659 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131880714240 / 131392143360 : ℚ) = 134156/133659 by norm_num,
    logI, hp]
  rfl

theorem w1876_exact : logarithmicWidth 131531735040 131713105920 =
    ⟨1665855814329976956342,1665855814329976956407⟩ := by
  change logI (131713105920 / 131531735040 : ℚ) = _
  have hp := rationalPoint 267971 267602 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131713105920 / 131531735040 : ℚ) = 267971/267602 by norm_num,
    logI, hp]
  rfl

theorem w1877_exact : logarithmicWidth 131531735040 131894476800 =
    ⟨3329419298315742876832,3329419298315742876897⟩ := by
  change logI (131894476800 / 131531735040 : ℚ) = _
  have hp := rationalPoint 134170 133801 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131894476800 / 131531735040 : ℚ) = 134170/133801 by norm_num,
    logI, hp]
  rfl

theorem w1878_exact : logarithmicWidth 131636428800 131880714240 =
    ⟨2241395432279953735308,2241395432279953735373⟩ := by
  change logI (131880714240 / 131636428800 : ℚ) = _
  have hp := rationalPoint 268312 267815 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131880714240 / 131636428800 : ℚ) = 268312/267815 by norm_num,
    logI, hp]
  rfl

theorem w1879_exact : logarithmicWidth 131713105920 131894476800 =
    ⟨1663563483985765920486,1663563483985765920553⟩ := by
  change logI (131894476800 / 131713105920 : ℚ) = _
  have hp := rationalPoint 268340 267971 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131894476800 / 131713105920 : ℚ) = 268340/267971 by norm_num,
    logI, hp]
  rfl

theorem w1880_exact : logarithmicWidth 131758571520 131880714240 =
    ⟨1120178261939108997068,1120178261939108997133⟩ := by
  change logI (131880714240 / 131758571520 : ℚ) = _
  have hp := rationalPoint 536624 536127 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (131880714240 / 131758571520 : ℚ) = 536624/536127 by norm_num,
    logI, hp]
  rfl

theorem w1881_exact : logarithmicWidth 131880714240 132124999680 =
    ⟨2237247487342856445216,2237247487342856445283⟩ := by
  change logI (132124999680 / 131880714240 : ℚ) = _
  have hp := rationalPoint 268809 268312 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132124999680 / 131880714240 : ℚ) = 268809/268312 by norm_num,
    logI, hp]
  rfl

theorem w1882_exact : logarithmicWidth 131880714240 132369285120 =
    ⟨4470362353836556178364,4470362353836556178431⟩ := by
  change logI (132369285120 / 131880714240 : ℚ) = _
  have hp := rationalPoint 134653 134156 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132369285120 / 131880714240 : ℚ) = 134653/134156 by norm_num,
    logI, hp]
  rfl

theorem w1883_exact : logarithmicWidth 131880714240 132857856000 =
    ⟨8924255097437366186334,8924255097437366186401⟩ := by
  change logI (132857856000 / 131880714240 : ℚ) = _
  have hp := rationalPoint 67575 67078 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132857856000 / 131880714240 : ℚ) = 67575/67078 by norm_num,
    logI, hp]
  rfl

theorem w1884_exact : logarithmicWidth 131880714240 133834997760 =
    ⟨17783114061899787367104,17783114061899787367171⟩ := by
  change logI (133834997760 / 131880714240 : ℚ) = _
  have hp := rationalPoint 34036 33539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133834997760 / 131880714240 : ℚ) = 34036/33539 by norm_num,
    logI, hp]
  rfl

theorem w1885_exact : logarithmicWidth 131894476800 132075847680 =
    ⟨1661277453776528720420,1661277453776528720485⟩ := by
  change logI (132075847680 / 131894476800 : ℚ) = _
  have hp := rationalPoint 268709 268340 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132075847680 / 131894476800 : ℚ) = 268709/268340 by norm_num,
    logI, hp]
  rfl

theorem w1886_exact : logarithmicWidth 131894476800 132257218560 =
    ⟨3320275151541931329778,3320275151541931329845⟩ := by
  change logI (132257218560 / 131894476800 : ℚ) = _
  have hp := rationalPoint 134539 134170 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132257218560 / 131894476800 : ℚ) = 134539/134170 by norm_num,
    logI, hp]
  rfl

theorem w1887_exact : logarithmicWidth 131894476800 132619960320 =
    ⟨6631456246999575851126,6631456246999575851191⟩ := by
  change logI (132619960320 / 131894476800 : ℚ) = _
  have hp := rationalPoint 67454 67085 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132619960320 / 131894476800 : ℚ) = 67454/67085 by norm_num,
    logI, hp]
  rfl

theorem w1888_exact : logarithmicWidth 131918069760 133021040640 =
    ⟨10065842498753915166106,10065842498753915166173⟩ := by
  change logI (133021040640 / 131918069760 : ℚ) = _
  have hp := rationalPoint 67658 67097 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133021040640 / 131918069760 : ℚ) = 67658/67097 by norm_num,
    logI, hp]
  rfl

theorem w1889_exact : logarithmicWidth 132075847680 132257218560 =
    ⟨1658997697765402609354,1658997697765402609419⟩ := by
  change logI (132257218560 / 132075847680 : ℚ) = _
  have hp := rationalPoint 269078 268709 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132257218560 / 132075847680 : ℚ) = 269078/268709 by norm_num,
    logI, hp]
  rfl

theorem w1890_exact : logarithmicWidth 132124999680 132369285120 =
    ⟨2233114866493699733144,2233114866493699733211⟩ := by
  change logI (132369285120 / 132124999680 : ℚ) = _
  have hp := rationalPoint 269306 268809 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132369285120 / 132124999680 : ℚ) = 269306/268809 by norm_num,
    logI, hp]
  rfl

theorem w1891_exact : logarithmicWidth 132247142400 132369285120 =
    ⟨1116041810077807385204,1116041810077807385269⟩ := by
  change logI (132369285120 / 132247142400 : ℚ) = _
  have hp := rationalPoint 538612 538115 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132369285120 / 132247142400 : ℚ) = 538612/538115 by norm_num,
    logI, hp]
  rfl

theorem w1892_exact : logarithmicWidth 132257218560 132438589440 =
    ⟨1656724190157701487648,1656724190157701487713⟩ := by
  change logI (132438589440 / 132257218560 : ℚ) = _
  have hp := rationalPoint 269447 269078 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132438589440 / 132257218560 : ℚ) = 269447/269078 by norm_num,
    logI, hp]
  rfl

theorem w1893_exact : logarithmicWidth 132257218560 132619960320 =
    ⟨3311181095457644521344,3311181095457644521411⟩ := by
  change logI (132619960320 / 132257218560 : ℚ) = _
  have hp := rationalPoint 134908 134539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132619960320 / 132257218560 : ℚ) = 134908/134539 by norm_num,
    logI, hp]
  rfl

theorem w1894_exact : logarithmicWidth 132369285120 132613570560 =
    ⟨2228997484969509571774,2228997484969509571841⟩ := by
  change logI (132613570560 / 132369285120 : ℚ) = _
  have hp := rationalPoint 269803 269306 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132613570560 / 132369285120 : ℚ) = 269803/269306 by norm_num,
    logI, hp]
  rfl

theorem w1895_exact : logarithmicWidth 132369285120 132857856000 =
    ⟨4453892743600810007968,4453892743600810008035⟩ := by
  change logI (132857856000 / 132369285120 : ℚ) = _
  have hp := rationalPoint 135150 134653 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132857856000 / 132369285120 : ℚ) = 135150/134653 by norm_num,
    logI, hp]
  rfl

theorem w1896_exact : logarithmicWidth 132438589440 132619960320 =
    ⟨1654456905299943033694,1654456905299943033759⟩ := by
  change logI (132619960320 / 132438589440 : ℚ) = _
  have hp := rationalPoint 269816 269447 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132619960320 / 132438589440 : ℚ) = 269816/269447 by norm_num,
    logI, hp]
  rfl

theorem w1897_exact : logarithmicWidth 132613570560 132857856000 =
    ⟨2224895258631300436190,2224895258631300436257⟩ := by
  change logI (132857856000 / 132613570560 : ℚ) = _
  have hp := rationalPoint 270300 269803 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132857856000 / 132613570560 : ℚ) = 270300/269803 by norm_num,
    logI, hp]
  rfl

theorem w1898_exact : logarithmicWidth 132619960320 132801331200 =
    ⟨1652195817678883812302,1652195817678883812369⟩ := by
  change logI (132801331200 / 132619960320 : ℚ) = _
  have hp := rationalPoint 270185 269816 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132801331200 / 132619960320 : ℚ) = 270185/269816 by norm_num,
    logI, hp]
  rfl

theorem w1899_exact : logarithmicWidth 132619960320 132982702080 =
    ⟨3302136719599446096734,3302136719599446096801⟩ := by
  change logI (132982702080 / 132619960320 : ℚ) = _
  have hp := rationalPoint 135277 134908 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132982702080 / 132619960320 : ℚ) = 135277/134908 by norm_num,
    logI, hp]
  rfl

theorem w1900_exact : logarithmicWidth 132619960320 133345443840 =
    ⟨6595278337575804138412,6595278337575804138477⟩ := by
  change logI (133345443840 / 132619960320 : ℚ) = _
  have hp := rationalPoint 67823 67454 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133345443840 / 132619960320 : ℚ) = 67823/67454 by norm_num,
    logI, hp]
  rfl

theorem w1901_exact : logarithmicWidth 132619960320 134070927360 =
    ⟨13154771362055294346278,13154771362055294346343⟩ := by
  change logI (134070927360 / 132619960320 : ℚ) = _
  have hp := rationalPoint 34096 33727 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134070927360 / 132619960320 : ℚ) = 34096/33727 by norm_num,
    logI, hp]
  rfl

theorem w1902_exact : logarithmicWidth 132735713280 132857856000 =
    ⟨1111935794952763137686,1111935794952763137751⟩ := by
  change logI (132857856000 / 132735713280 : ℚ) = _
  have hp := rationalPoint 540600 540103 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132857856000 / 132735713280 : ℚ) = 540600/540103 by norm_num,
    logI, hp]
  rfl

theorem w1903_exact : logarithmicWidth 132801331200 132982702080 =
    ⟨1649940901920562284428,1649940901920562284495⟩ := by
  change logI (132982702080 / 132801331200 : ℚ) = _
  have hp := rationalPoint 270554 270185 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (132982702080 / 132801331200 : ℚ) = 270554/270185 by norm_num,
    logI, hp]
  rfl

theorem w1904_exact : logarithmicWidth 132857856000 133102141440 =
    ⟨2220808103958343932028,2220808103958343932095⟩ := by
  change logI (133102141440 / 132857856000 : ℚ) = _
  have hp := rationalPoint 270797 270300 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133102141440 / 132857856000 : ℚ) = 270797/270300 by norm_num,
    logI, hp]
  rfl

theorem w1905_exact : logarithmicWidth 132857856000 133346426880 =
    ⟨4437544042000844411446,4437544042000844411513⟩ := by
  change logI (133346426880 / 132857856000 : ℚ) = _
  have hp := rationalPoint 135647 135150 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133346426880 / 132857856000 : ℚ) = 135647/135150 by norm_num,
    logI, hp]
  rfl

theorem w1906_exact : logarithmicWidth 132857856000 133834997760 =
    ⟨8858858964462421180764,8858858964462421180831⟩ := by
  change logI (133834997760 / 132857856000 : ℚ) = _
  have hp := rationalPoint 68072 67575 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133834997760 / 132857856000 : ℚ) = 68072/67575 by norm_num,
    logI, hp]
  rfl

theorem w1907_exact : logarithmicWidth 132982702080 133164072960 =
    ⟨1647692132789349642796,1647692132789349642861⟩ := by
  change logI (133164072960 / 132982702080 : ℚ) = _
  have hp := rationalPoint 270923 270554 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133164072960 / 132982702080 : ℚ) = 270923/270554 by norm_num,
    logI, hp]
  rfl

theorem w1908_exact : logarithmicWidth 132982702080 133345443840 =
    ⟨3293141617976358041670,3293141617976358041737⟩ := by
  change logI (133345443840 / 132982702080 : ℚ) = _
  have hp := rationalPoint 135646 135277 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133345443840 / 132982702080 : ℚ) = 135646/135277 by norm_num,
    logI, hp]
  rfl

theorem w1909_exact : logarithmicWidth 133021040640 134124011520 =
    ⟨9982723176375675413116,9982723176375675413181⟩ := by
  change logI (134124011520 / 133021040640 : ℚ) = _
  have hp := rationalPoint 68219 67658 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134124011520 / 133021040640 : ℚ) = 68219/67658 by norm_num,
    logI, hp]
  rfl

theorem w1910_exact : logarithmicWidth 133021040640 135226982400 =
    ⟨19883688521428320921740,19883688521428320921805⟩ := by
  change logI (135226982400 / 133021040640 : ℚ) = _
  have hp := rationalPoint 34390 33829 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135226982400 / 133021040640 : ℚ) = 34390/33829 by norm_num,
    logI, hp]
  rfl

theorem w1911_exact : logarithmicWidth 133102141440 133346426880 =
    ⟨2216735938042500479412,2216735938042500479479⟩ := by
  change logI (133346426880 / 133102141440 : ℚ) = _
  have hp := rationalPoint 271294 270797 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133346426880 / 133102141440 : ℚ) = 271294/270797 by norm_num,
    logI, hp]
  rfl

theorem w1912_exact : logarithmicWidth 133164072960 133345443840 =
    ⟨1645449485187008398870,1645449485187008398937⟩ := by
  change logI (133345443840 / 133164072960 : ℚ) = _
  have hp := rationalPoint 271292 270923 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133345443840 / 133164072960 : ℚ) = 271292/270923 by norm_num,
    logI, hp]
  rfl

theorem w1913_exact : logarithmicWidth 133224284160 133346426880 =
    ⟨1107859881857125407576,1107859881857125407641⟩ := by
  change logI (133346426880 / 133224284160 : ℚ) = _
  have hp := rationalPoint 542588 542091 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133346426880 / 133224284160 : ℚ) = 542588/542091 by norm_num,
    logI, hp]
  rfl

theorem w1914_exact : logarithmicWidth 133345443840 133526814720 =
    ⟨1643212934151758647486,1643212934151758647551⟩ := by
  change logI (133526814720 / 133345443840 : ℚ) = _
  have hp := rationalPoint 271661 271292 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133526814720 / 133345443840 : ℚ) = 271661/271292 by norm_num,
    logI, hp]
  rfl

theorem w1915_exact : logarithmicWidth 133345443840 133708185600 =
    ⟨3284195389009110583574,3284195389009110583641⟩ := by
  change logI (133708185600 / 133345443840 : ℚ) = _
  have hp := rationalPoint 136015 135646 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133708185600 / 133345443840 : ℚ) = 136015/135646 by norm_num,
    logI, hp]
  rfl

theorem w1916_exact : logarithmicWidth 133345443840 134070927360 =
    ⟨6559493024479490207864,6559493024479490207931⟩ := by
  change logI (134070927360 / 133345443840 : ℚ) = _
  have hp := rationalPoint 68192 67823 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134070927360 / 133345443840 : ℚ) = 68192/67823 by norm_num,
    logI, hp]
  rfl

theorem w1917_exact : logarithmicWidth 133346426880 133590712320 =
    ⟨2212678678582613244774,2212678678582613244839⟩ := by
  change logI (133590712320 / 133346426880 : ℚ) = _
  have hp := rationalPoint 271791 271294 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133590712320 / 133346426880 : ℚ) = 271791/271294 by norm_num,
    logI, hp]
  rfl

theorem w1918_exact : logarithmicWidth 133346426880 133834997760 =
    ⟨4421314922461576769316,4421314922461576769381⟩ := by
  change logI (133834997760 / 133346426880 : ℚ) = _
  have hp := rationalPoint 136144 135647 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133834997760 / 133346426880 : ℚ) = 136144/135647 by norm_num,
    logI, hp]
  rfl

theorem w1919_exact : logarithmicWidth 133526814720 133708185600 =
    ⟨1640982454857351936086,1640982454857351936151⟩ := by
  change logI (133708185600 / 133526814720 : ℚ) = _
  have hp := rationalPoint 272030 271661 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133708185600 / 133526814720 : ℚ) = 272030/271661 by norm_num,
    logI, hp]
  rfl

theorem w1920_exact : logarithmicWidth 133590712320 133834997760 =
    ⟨2208636243878963524536,2208636243878963524603⟩ := by
  change logI (133834997760 / 133590712320 : ℚ) = _
  have hp := rationalPoint 272288 271791 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133834997760 / 133590712320 : ℚ) = 272288/271791 by norm_num,
    logI, hp]
  rfl

theorem w1921_exact : logarithmicWidth 133708185600 133889556480 =
    ⟨1638758022612152666492,1638758022612152666557⟩ := by
  change logI (133889556480 / 133708185600 : ℚ) = _
  have hp := rationalPoint 272399 272030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133889556480 / 133708185600 : ℚ) = 272399/272030 by norm_num,
    logI, hp]
  rfl

theorem w1922_exact : logarithmicWidth 133708185600 134070927360 =
    ⟨3275297635470379624286,3275297635470379624351⟩ := by
  change logI (134070927360 / 133708185600 : ℚ) = _
  have hp := rationalPoint 136384 136015 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134070927360 / 133708185600 : ℚ) = 136384/136015 by norm_num,
    logI, hp]
  rfl

theorem w1923_exact : logarithmicWidth 133712855040 133834997760 =
    ⟨1103813740973727975838,1103813740973727975905⟩ := by
  change logI (133834997760 / 133712855040 : ℚ) = _
  have hp := rationalPoint 544576 544079 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133834997760 / 133712855040 : ℚ) = 544576/544079 by norm_num,
    logI, hp]
  rfl

theorem w1924_exact : logarithmicWidth 133834997760 134079283200 =
    ⟨2204608552827786796166,2204608552827786796233⟩ := by
  change logI (134079283200 / 133834997760 : ℚ) = _
  have hp := rationalPoint 272785 272288 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134079283200 / 133834997760 : ℚ) = 272785/272288 by norm_num,
    logI, hp]
  rfl

theorem w1925_exact : logarithmicWidth 133834997760 134323568640 =
    ⟨4405204077743635459780,4405204077743635459845⟩ := by
  change logI (134323568640 / 133834997760 : ℚ) = _
  have hp := rationalPoint 136641 136144 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134323568640 / 133834997760 : ℚ) = 136641/136144 by norm_num,
    logI, hp]
  rfl

theorem w1926_exact : logarithmicWidth 133834997760 134812139520 =
    ⟨8794414297335985478968,8794414297335985479035⟩ := by
  change logI (134812139520 / 133834997760 : ℚ) = _
  have hp := rationalPoint 68569 68072 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134812139520 / 133834997760 : ℚ) = 68569/68072 by norm_num,
    logI, hp]
  rfl

theorem w1927_exact : logarithmicWidth 133834997760 135789281280 =
    ⟨17525314778571996541066,17525314778571996541131⟩ := by
  change logI (135789281280 / 133834997760 : ℚ) = _
  have hp := rationalPoint 34533 34036 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135789281280 / 133834997760 : ℚ) = 34533/34036 by norm_num,
    logI, hp]
  rfl

theorem w1928_exact : logarithmicWidth 133834997760 137743564800 =
    ⟨34800198149275619518206,34800198149275619518273⟩ := by
  change logI (137743564800 / 133834997760 : ℚ) = _
  have hp := rationalPoint 17515 17018 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (137743564800 / 133834997760 : ℚ) = 17515/17018 by norm_num,
    logI, hp]
  rfl

theorem w1929_exact : logarithmicWidth 133834997760 141652131840 =
    ⟨68626602401565006599150,68626602401565006599215⟩ := by
  change logI (141652131840 / 133834997760 : ℚ) = _
  have hp := rationalPoint 9006 8509 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141652131840 / 133834997760 : ℚ) = 9006/8509 by norm_num,
    logI, hp]
  rfl

theorem w1930_exact : logarithmicWidth 133889556480 134070927360 =
    ⟨1636539612858226957790,1636539612858226957855⟩ := by
  change logI (134070927360 / 133889556480 : ℚ) = _
  have hp := rationalPoint 272768 272399 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134070927360 / 133889556480 : ℚ) = 272768/272399 by norm_num,
    logI, hp]
  rfl

theorem w1931_exact : logarithmicWidth 134070927360 134252298240 =
    ⟨1634327201170438899716,1634327201170438899783⟩ := by
  change logI (134252298240 / 134070927360 : ℚ) = _
  have hp := rationalPoint 273137 272768 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134252298240 / 134070927360 : ℚ) = 273137/272768 by norm_num,
    logI, hp]
  rfl

theorem w1932_exact : logarithmicWidth 134070927360 134433669120 =
    ⟨3266447964425993026452,3266447964425993026519⟩ := by
  change logI (134433669120 / 134070927360 : ℚ) = _
  have hp := rationalPoint 136753 136384 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134433669120 / 134070927360 : ℚ) = 136753/136384 by norm_num,
    logI, hp]
  rfl

theorem w1933_exact : logarithmicWidth 134070927360 134796410880 =
    ⟨6524093951603080504806,6524093951603080504871⟩ := by
  change logI (134796410880 / 134070927360 : ℚ) = _
  have hp := rationalPoint 68561 68192 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134796410880 / 134070927360 : ℚ) = 68561/68192 by norm_num,
    logI, hp]
  rfl

theorem w1934_exact : logarithmicWidth 134070927360 135521894400 =
    ⟨13013168850912541535708,13013168850912541535775⟩ := by
  change logI (135521894400 / 134070927360 : ℚ) = _
  have hp := rationalPoint 34465 34096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135521894400 / 134070927360 : ℚ) = 34465/34096 by norm_num,
    logI, hp]
  rfl

theorem w1935_exact : logarithmicWidth 134079283200 134323568640 =
    ⟨2200595524915848663610,2200595524915848663677⟩ := by
  change logI (134323568640 / 134079283200 : ℚ) = _
  have hp := rationalPoint 273282 272785 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134323568640 / 134079283200 : ℚ) = 273282/272785 by norm_num,
    logI, hp]
  rfl

theorem w1936_exact : logarithmicWidth 134124011520 135226982400 =
    ⟨9900965345052645508618,9900965345052645508683⟩ := by
  change logI (135226982400 / 134124011520 : ℚ) = _
  have hp := rationalPoint 68780 68219 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135226982400 / 134124011520 : ℚ) = 68780/68219 by norm_num,
    logI, hp]
  rfl

theorem w1937_exact : logarithmicWidth 134201425920 134323568640 =
    ⟨1099797047286123286622,1099797047286123286689⟩ := by
  change logI (134323568640 / 134201425920 : ℚ) = _
  have hp := rationalPoint 546564 546067 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134323568640 / 134201425920 : ℚ) = 546564/546067 by norm_num,
    logI, hp]
  rfl

theorem w1938_exact : logarithmicWidth 134252298240 134433669120 =
    ⟨1632120763255554126734,1632120763255554126799⟩ := by
  change logI (134433669120 / 134252298240 : ℚ) = _
  have hp := rationalPoint 273506 273137 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134433669120 / 134252298240 : ℚ) = 273506/273137 by norm_num,
    logI, hp]
  rfl

theorem w1939_exact : logarithmicWidth 134323568640 134567854080 =
    ⟨2196597080215079935280,2196597080215079935347⟩ := by
  change logI (134567854080 / 134323568640 : ℚ) = _
  have hp := rationalPoint 273779 273282 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134567854080 / 134323568640 : ℚ) = 273779/273282 by norm_num,
    logI, hp]
  rfl

theorem w1940_exact : logarithmicWidth 134323568640 134812139520 =
    ⟨4389210219592350019188,4389210219592350019253⟩ := by
  change logI (134812139520 / 134323568640 : ℚ) = _
  have hp := rationalPoint 137138 136641 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134812139520 / 134323568640 : ℚ) = 137138/136641 by norm_num,
    logI, hp]
  rfl

theorem w1941_exact : logarithmicWidth 134433669120 134615040000 =
    ⟨1629920274951350643678,1629920274951350643745⟩ := by
  change logI (134615040000 / 134433669120 : ℚ) = _
  have hp := rationalPoint 273875 273506 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134615040000 / 134433669120 : ℚ) = 273875/273506 by norm_num,
    logI, hp]
  rfl

theorem w1942_exact : logarithmicWidth 134433669120 134796410880 =
    ⟨3257645987177087478350,3257645987177087478415⟩ := by
  change logI (134796410880 / 134433669120 : ℚ) = _
  have hp := rationalPoint 137122 136753 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134796410880 / 134433669120 : ℚ) = 137122/136753 by norm_num,
    logI, hp]
  rfl

theorem w1943_exact : logarithmicWidth 134567854080 134812139520 =
    ⟨2192613139377270083902,2192613139377270083969⟩ := by
  change logI (134812139520 / 134567854080 : ℚ) = _
  have hp := rationalPoint 274276 273779 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134812139520 / 134567854080 : ℚ) = 274276/273779 by norm_num,
    logI, hp]
  rfl

theorem w1944_exact : logarithmicWidth 134615040000 134796410880 =
    ⟨1627725712225736834668,1627725712225736834733⟩ := by
  change logI (134796410880 / 134615040000 : ℚ) = _
  have hp := rationalPoint 274244 273875 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134796410880 / 134615040000 : ℚ) = 274244/273875 by norm_num,
    logI, hp]
  rfl

theorem w1945_exact : logarithmicWidth 134675496960 135226982400 =
    ⟨4940346727954000935296,4940346727954000935361⟩ := by
  change logI (135226982400 / 134675496960 : ℚ) = _
  have hp := rationalPoint 137560 136999 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135226982400 / 134675496960 : ℚ) = 137560/136999 by norm_num,
    logI, hp]
  rfl

theorem w1946_exact : logarithmicWidth 134689996800 134812139520 =
    ⟨1095809480491551882448,1095809480491551882513⟩ := by
  change logI (134812139520 / 134689996800 : ℚ) = _
  have hp := rationalPoint 548552 548055 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134812139520 / 134689996800 : ℚ) = 548552/548055 by norm_num,
    logI, hp]
  rfl

theorem w1947_exact : logarithmicWidth 134796410880 134977781760 =
    ⟨1625537051175876587578,1625537051175876587643⟩ := by
  change logI (134977781760 / 134796410880 : ℚ) = _
  have hp := rationalPoint 274613 274244 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (134977781760 / 134796410880 : ℚ) = 274613/274244 by norm_num,
    logI, hp]
  rfl

theorem w1948_exact : logarithmicWidth 134796410880 135159152640 =
    ⟨3248891319203198054910,3248891319203198054977⟩ := by
  change logI (135159152640 / 134796410880 : ℚ) = _
  have hp := rationalPoint 137491 137122 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135159152640 / 134796410880 : ℚ) = 137491/137122 by norm_num,
    logI, hp]
  rfl

theorem w1949_exact : logarithmicWidth 134796410880 135521894400 =
    ⟨6489074899309461030900,6489074899309461030965⟩ := by
  change logI (135521894400 / 134796410880 : ℚ) = _
  have hp := rationalPoint 68930 68561 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135521894400 / 134796410880 : ℚ) = 68930/68561 by norm_num,
    logI, hp]
  rfl

theorem w1950_exact : logarithmicWidth 134812139520 135056424960 =
    ⟨2188643623628818348304,2188643623628818348369⟩ := by
  change logI (135056424960 / 134812139520 : ℚ) = _
  have hp := rationalPoint 274773 274276 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135056424960 / 134812139520 : ℚ) = 274773/274276 by norm_num,
    logI, hp]
  rfl

theorem w1951_exact : logarithmicWidth 134812139520 135300710400 =
    ⟨4373332078394360096336,4373332078394360096403⟩ := by
  change logI (135300710400 / 134812139520 : ℚ) = _
  have hp := rationalPoint 137635 137138 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (135300710400 / 134812139520 : ℚ) = 137635/137138 by norm_num,
    logI, hp]
  rfl

#print axioms w1824_exact
#print axioms w1825_exact
#print axioms w1826_exact
#print axioms w1827_exact
#print axioms w1828_exact
#print axioms w1829_exact
#print axioms w1830_exact
#print axioms w1831_exact
#print axioms w1832_exact
#print axioms w1833_exact
#print axioms w1834_exact
#print axioms w1835_exact
#print axioms w1836_exact
#print axioms w1837_exact
#print axioms w1838_exact
#print axioms w1839_exact
#print axioms w1840_exact
#print axioms w1841_exact
#print axioms w1842_exact
#print axioms w1843_exact
#print axioms w1844_exact
#print axioms w1845_exact
#print axioms w1846_exact
#print axioms w1847_exact
#print axioms w1848_exact
#print axioms w1849_exact
#print axioms w1850_exact
#print axioms w1851_exact
#print axioms w1852_exact
#print axioms w1853_exact
#print axioms w1854_exact
#print axioms w1855_exact
#print axioms w1856_exact
#print axioms w1857_exact
#print axioms w1858_exact
#print axioms w1859_exact
#print axioms w1860_exact
#print axioms w1861_exact
#print axioms w1862_exact
#print axioms w1863_exact
#print axioms w1864_exact
#print axioms w1865_exact
#print axioms w1866_exact
#print axioms w1867_exact
#print axioms w1868_exact
#print axioms w1869_exact
#print axioms w1870_exact
#print axioms w1871_exact
#print axioms w1872_exact
#print axioms w1873_exact
#print axioms w1874_exact
#print axioms w1875_exact
#print axioms w1876_exact
#print axioms w1877_exact
#print axioms w1878_exact
#print axioms w1879_exact
#print axioms w1880_exact
#print axioms w1881_exact
#print axioms w1882_exact
#print axioms w1883_exact
#print axioms w1884_exact
#print axioms w1885_exact
#print axioms w1886_exact
#print axioms w1887_exact
#print axioms w1888_exact
#print axioms w1889_exact
#print axioms w1890_exact
#print axioms w1891_exact
#print axioms w1892_exact
#print axioms w1893_exact
#print axioms w1894_exact
#print axioms w1895_exact
#print axioms w1896_exact
#print axioms w1897_exact
#print axioms w1898_exact
#print axioms w1899_exact
#print axioms w1900_exact
#print axioms w1901_exact
#print axioms w1902_exact
#print axioms w1903_exact
#print axioms w1904_exact
#print axioms w1905_exact
#print axioms w1906_exact
#print axioms w1907_exact
#print axioms w1908_exact
#print axioms w1909_exact
#print axioms w1910_exact
#print axioms w1911_exact
#print axioms w1912_exact
#print axioms w1913_exact
#print axioms w1914_exact
#print axioms w1915_exact
#print axioms w1916_exact
#print axioms w1917_exact
#print axioms w1918_exact
#print axioms w1919_exact
#print axioms w1920_exact
#print axioms w1921_exact
#print axioms w1922_exact
#print axioms w1923_exact
#print axioms w1924_exact
#print axioms w1925_exact
#print axioms w1926_exact
#print axioms w1927_exact
#print axioms w1928_exact
#print axioms w1929_exact
#print axioms w1930_exact
#print axioms w1931_exact
#print axioms w1932_exact
#print axioms w1933_exact
#print axioms w1934_exact
#print axioms w1935_exact
#print axioms w1936_exact
#print axioms w1937_exact
#print axioms w1938_exact
#print axioms w1939_exact
#print axioms w1940_exact
#print axioms w1941_exact
#print axioms w1942_exact
#print axioms w1943_exact
#print axioms w1944_exact
#print axioms w1945_exact
#print axioms w1946_exact
#print axioms w1947_exact
#print axioms w1948_exact
#print axioms w1949_exact
#print axioms w1950_exact
#print axioms w1951_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1824To1951
