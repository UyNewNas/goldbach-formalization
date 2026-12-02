import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 1696 through 1823.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1696To1823

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1696_exact : logarithmicWidth 123575009280 123697152000 =
    ⟨1194323688774787180854,1194323688774787180921⟩ := by
  change logI (123697152000 / 123575009280 : ℚ) = _
  have hp := rationalPoint 503325 502828 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123697152000 / 123575009280 : ℚ) = 503325/502828 by norm_num,
    logI, hp]
  rfl

theorem w1697_exact : logarithmicWidth 123575009280 123819294720 =
    ⟨2387468644018654728076,2387468644018654728143⟩ := by
  change logI (123819294720 / 123575009280 : ℚ) = _
  have hp := rationalPoint 251911 251414 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123819294720 / 123575009280 : ℚ) = 251911/251414 by norm_num,
    logI, hp]
  rfl

theorem w1698_exact : logarithmicWidth 123575009280 124063580160 =
    ⟨4770231644644573177730,4770231644644573177797⟩ := by
  change logI (124063580160 / 123575009280 : ℚ) = _
  have hp := rationalPoint 126204 125707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124063580160 / 123575009280 : ℚ) = 126204/125707 by norm_num,
    logI, hp]
  rfl

theorem w1699_exact : logarithmicWidth 123732787200 123914158080 =
    ⟨1770778789239280404020,1770778789239280404087⟩ := by
  change logI (123914158080 / 123732787200 : ℚ) = _
  have hp := rationalPoint 252104 251735 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (123914158080 / 123732787200 : ℚ) = 252104/251735 by norm_num,
    logI, hp]
  rfl

theorem w1700_exact : logarithmicWidth 123819294720 124063580160 =
    ⟨2382763000625918449644,2382763000625918449711⟩ := by
  change logI (124063580160 / 123819294720 : ℚ) = _
  have hp := rationalPoint 252408 251911 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124063580160 / 123819294720 : ℚ) = 252408/251911 by norm_num,
    logI, hp]
  rfl

theorem w1701_exact : logarithmicWidth 123914158080 124095528960 =
    ⟨1768188827325167995400,1768188827325167995467⟩ := by
  change logI (124095528960 / 123914158080 : ℚ) = _
  have hp := rationalPoint 252473 252104 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124095528960 / 123914158080 : ℚ) = 252473/252104 by norm_num,
    logI, hp]
  rfl

theorem w1702_exact : logarithmicWidth 123914158080 124276899840 =
    ⟨3533795257890289270114,3533795257890289270179⟩ := by
  change logI (124276899840 / 123914158080 : ℚ) = _
  have hp := rationalPoint 126421 126052 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124276899840 / 123914158080 : ℚ) = 126421/126052 by norm_num,
    logI, hp]
  rfl

theorem w1703_exact : logarithmicWidth 123914158080 124639641600 =
    ⟨7057291024060228211486,7057291024060228211551⟩ := by
  change logI (124639641600 / 123914158080 : ℚ) = _
  have hp := rationalPoint 63395 63026 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124639641600 / 123914158080 : ℚ) = 63395/63026 by norm_num,
    logI, hp]
  rfl

theorem w1704_exact : logarithmicWidth 123914158080 125365125120 =
    ⟨14073623011793838245100,14073623011793838245165⟩ := by
  change logI (125365125120 / 123914158080 : ℚ) = _
  have hp := rationalPoint 31882 31513 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125365125120 / 123914158080 : ℚ) = 31882/31513 by norm_num,
    logI, hp]
  rfl

theorem w1705_exact : logarithmicWidth 123941437440 124063580160 =
    ⟨1190794454513080498876,1190794454513080498941⟩ := by
  change logI (124063580160 / 123941437440 : ℚ) = _
  have hp := rationalPoint 504816 504319 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124063580160 / 123941437440 : ℚ) = 504816/504319 by norm_num,
    logI, hp]
  rfl

theorem w1706_exact : logarithmicWidth 124063580160 124185722880 =
    ⟨1189622673603013089168,1189622673603013089233⟩ := by
  change logI (124185722880 / 124063580160 : ℚ) = _
  have hp := rationalPoint 505313 504816 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124185722880 / 124063580160 : ℚ) = 505313/504816 by norm_num,
    logI, hp]
  rfl

theorem w1707_exact : logarithmicWidth 124063580160 124307865600 =
    ⟨2378075870170969608906,2378075870170969608971⟩ := by
  change logI (124307865600 / 124063580160 : ℚ) = _
  have hp := rationalPoint 252905 252408 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124307865600 / 124063580160 : ℚ) = 252905/252408 by norm_num,
    logI, hp]
  rfl

theorem w1708_exact : logarithmicWidth 124063580160 124552151040 =
    ⟨4751483013788853724780,4751483013788853724847⟩ := by
  change logI (124552151040 / 124063580160 : ℚ) = _
  have hp := rationalPoint 126701 126204 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124552151040 / 124063580160 : ℚ) = 126701/126204 by norm_num,
    logI, hp]
  rfl

theorem w1709_exact : logarithmicWidth 124063580160 125040721920 =
    ⟨9484364196912301741024,9484364196912301741089⟩ := by
  change logI (125040721920 / 124063580160 : ℚ) = _
  have hp := rationalPoint 63599 63102 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125040721920 / 124063580160 : ℚ) = 63599/63102 by norm_num,
    logI, hp]
  rfl

theorem w1710_exact : logarithmicWidth 124063580160 126017863680 =
    ⟨18894899711469508736238,18894899711469508736305⟩ := by
  change logI (126017863680 / 124063580160 : ℚ) = _
  have hp := rationalPoint 32048 31551 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126017863680 / 124063580160 : ℚ) = 32048/31551 by norm_num,
    logI, hp]
  rfl

theorem w1711_exact : logarithmicWidth 124095528960 124276899840 =
    ⟨1765606430565121274710,1765606430565121274775⟩ := by
  change logI (124276899840 / 124095528960 : ℚ) = _
  have hp := rationalPoint 252842 252473 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124276899840 / 124095528960 : ℚ) = 252842/252473 by norm_num,
    logI, hp]
  rfl

theorem w1712_exact : logarithmicWidth 124197273600 125300244480 =
    ⟨10688833074118659652370,10688833074118659652435⟩ := by
  change logI (125300244480 / 124197273600 : ℚ) = _
  have hp := rationalPoint 63731 63170 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125300244480 / 124197273600 : ℚ) = 63731/63170 by norm_num,
    logI, hp]
  rfl

theorem w1713_exact : logarithmicWidth 124197273600 126403215360 =
    ⟨21283987473965266817680,21283987473965266817745⟩ := by
  change logI (126403215360 / 124197273600 : ℚ) = _
  have hp := rationalPoint 32146 31585 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126403215360 / 124197273600 : ℚ) = 32146/31585 by norm_num,
    logI, hp]
  rfl

theorem w1714_exact : logarithmicWidth 124276899840 124458270720 =
    ⟨1763031565861296732576,1763031565861296732643⟩ := by
  change logI (124458270720 / 124276899840 : ℚ) = _
  have hp := rationalPoint 253211 252842 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124458270720 / 124276899840 : ℚ) = 253211/252842 by norm_num,
    logI, hp]
  rfl

theorem w1715_exact : logarithmicWidth 124276899840 124639641600 =
    ⟨3523495766169938941370,3523495766169938941435⟩ := by
  change logI (124639641600 / 124276899840 : ℚ) = _
  have hp := rationalPoint 126790 126421 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124639641600 / 124276899840 : ℚ) = 126790/126421 by norm_num,
    logI, hp]
  rfl

theorem w1716_exact : logarithmicWidth 124307865600 124552151040 =
    ⟨2373407143617884115868,2373407143617884115935⟩ := by
  change logI (124552151040 / 124307865600 : ℚ) = _
  have hp := rationalPoint 253402 252905 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124552151040 / 124307865600 : ℚ) = 253402/252905 by norm_num,
    logI, hp]
  rfl

theorem w1717_exact : logarithmicWidth 124430008320 124552151040 =
    ⟨1186121126997881733504,1186121126997881733569⟩ := by
  change logI (124552151040 / 124430008320 : ℚ) = _
  have hp := rationalPoint 506804 506307 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124552151040 / 124430008320 : ℚ) = 506804/506307 by norm_num,
    logI, hp]
  rfl

theorem w1718_exact : logarithmicWidth 124458270720 124639641600 =
    ⟨1760464200308642208786,1760464200308642208851⟩ := by
  change logI (124639641600 / 124458270720 : ℚ) = _
  have hp := rationalPoint 253580 253211 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124639641600 / 124458270720 : ℚ) = 253580/253211 by norm_num,
    logI, hp]
  rfl

theorem w1719_exact : logarithmicWidth 124552151040 124674293760 =
    ⟨1184958520966834537566,1184958520966834537633⟩ := by
  change logI (124674293760 / 124552151040 : ℚ) = _
  have hp := rationalPoint 507301 506804 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124674293760 / 124552151040 : ℚ) = 507301/506804 by norm_num,
    logI, hp]
  rfl

theorem w1720_exact : logarithmicWidth 124552151040 124796436480 =
    ⟨2368756712785314414834,2368756712785314414901⟩ := by
  change logI (124796436480 / 124552151040 : ℚ) = _
  have hp := rationalPoint 253899 253402 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124796436480 / 124552151040 : ℚ) = 253899/253402 by norm_num,
    logI, hp]
  rfl

theorem w1721_exact : logarithmicWidth 124552151040 125040721920 =
    ⟨4732881183123448016240,4732881183123448016305⟩ := by
  change logI (125040721920 / 124552151040 : ℚ) = _
  have hp := rationalPoint 127198 126701 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125040721920 / 124552151040 : ℚ) = 127198/126701 by norm_num,
    logI, hp]
  rfl

theorem w1722_exact : logarithmicWidth 124639641600 124821012480 =
    ⟨1757904301193495197312,1757904301193495197379⟩ := by
  change logI (124821012480 / 124639641600 : ℚ) = _
  have hp := rationalPoint 253949 253580 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (124821012480 / 124639641600 : ℚ) = 253949/253580 by norm_num,
    logI, hp]
  rfl

theorem w1723_exact : logarithmicWidth 124639641600 125002383360 =
    ⟨3513256137185688560216,3513256137185688560283⟩ := by
  change logI (125002383360 / 124639641600 : ℚ) = _
  have hp := rationalPoint 127159 126790 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125002383360 / 124639641600 : ℚ) = 127159/126790 by norm_num,
    logI, hp]
  rfl

theorem w1724_exact : logarithmicWidth 124639641600 125365125120 =
    ⟨7016331987733610033606,7016331987733610033671⟩ := by
  change logI (125365125120 / 124639641600 : ℚ) = _
  have hp := rationalPoint 63764 63395 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125365125120 / 124639641600 : ℚ) = 63764/63395 by norm_num,
    logI, hp]
  rfl

theorem w1725_exact : logarithmicWidth 124796436480 125040721920 =
    ⟨2364124470338133601398,2364124470338133601463⟩ := by
  change logI (125040721920 / 124796436480 : ℚ) = _
  have hp := rationalPoint 254396 253899 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125040721920 / 124796436480 : ℚ) = 254396/253899 by norm_num,
    logI, hp]
  rfl

theorem w1726_exact : logarithmicWidth 124821012480 125002383360 =
    ⟨1755351835992193362900,1755351835992193362967⟩ := by
  change logI (125002383360 / 124821012480 : ℚ) = _
  have hp := rationalPoint 254318 253949 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125002383360 / 124821012480 : ℚ) = 254318/253949 by norm_num,
    logI, hp]
  rfl

theorem w1727_exact : logarithmicWidth 124918579200 125040721920 =
    ⟨1181484337467446675596,1181484337467446675663⟩ := by
  change logI (125040721920 / 124918579200 : ℚ) = _
  have hp := rationalPoint 508792 508295 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125040721920 / 124918579200 : ℚ) = 508792/508295 by norm_num,
    logI, hp]
  rfl

theorem w1728_exact : logarithmicWidth 125002383360 125183754240 =
    ⟨1752806772369697145232,1752806772369697145297⟩ := by
  change logI (125183754240 / 125002383360 : ℚ) = _
  have hp := rationalPoint 254687 254318 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125183754240 / 125002383360 : ℚ) = 254687/254318 by norm_num,
    logI, hp]
  rfl

theorem w1729_exact : logarithmicWidth 125002383360 125365125120 =
    ⟨3503075850547921473384,3503075850547921473449⟩ := by
  change logI (125365125120 / 125002383360 : ℚ) = _
  have hp := rationalPoint 127528 127159 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125365125120 / 125002383360 : ℚ) = 127528/127159 by norm_num,
    logI, hp]
  rfl

theorem w1730_exact : logarithmicWidth 125040721920 125285007360 =
    ⟨2359510309779177390802,2359510309779177390869⟩ := by
  change logI (125285007360 / 125040721920 : ℚ) = _
  have hp := rationalPoint 254893 254396 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125285007360 / 125040721920 : ℚ) = 254893/254396 by norm_num,
    logI, hp]
  rfl

theorem w1731_exact : logarithmicWidth 125040721920 125529292800 =
    ⟨4714424435220259994120,4714424435220259994187⟩ := by
  change logI (125529292800 / 125040721920 : ℚ) = _
  have hp := rationalPoint 127695 127198 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125529292800 / 125040721920 : ℚ) = 127695/127198 by norm_num,
    logI, hp]
  rfl

theorem w1732_exact : logarithmicWidth 125040721920 126017863680 =
    ⟨9410535514557206995214,9410535514557206995279⟩ := by
  change logI (126017863680 / 125040721920 : ℚ) = _
  have hp := rationalPoint 64096 63599 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126017863680 / 125040721920 : ℚ) = 64096/63599 by norm_num,
    logI, hp]
  rfl

theorem w1733_exact : logarithmicWidth 125183754240 125365125120 =
    ⟨1750269078178224328148,1750269078178224328215⟩ := by
  change logI (125365125120 / 125183754240 : ℚ) = _
  have hp := rationalPoint 255056 254687 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125365125120 / 125183754240 : ℚ) = 255056/254687 by norm_num,
    logI, hp]
  rfl

theorem w1734_exact : logarithmicWidth 125285007360 125529292800 =
    ⟨2354914125441082603312,2354914125441082603379⟩ := by
  change logI (125529292800 / 125285007360 : ℚ) = _
  have hp := rationalPoint 255390 254893 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125529292800 / 125285007360 : ℚ) = 255390/254893 by norm_num,
    logI, hp]
  rfl

theorem w1735_exact : logarithmicWidth 125300244480 126403215360 =
    ⟨10595154399846607165304,10595154399846607165371⟩ := by
  change logI (126403215360 / 125300244480 : ℚ) = _
  have hp := rationalPoint 64292 63731 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126403215360 / 125300244480 : ℚ) = 64292/63731 by norm_num,
    logI, hp]
  rfl

theorem w1736_exact : logarithmicWidth 125365125120 125546496000 =
    ⟨1747738721455896452920,1747738721455896452987⟩ := by
  change logI (125546496000 / 125365125120 : ℚ) = _
  have hp := rationalPoint 255425 255056 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125546496000 / 125365125120 : ℚ) = 255425/255056 by norm_num,
    logI, hp]
  rfl

theorem w1737_exact : logarithmicWidth 125365125120 125727866880 =
    ⟨3492954391881293408682,3492954391881293408749⟩ := by
  change logI (125727866880 / 125365125120 : ℚ) = _
  have hp := rationalPoint 127897 127528 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125727866880 / 125365125120 : ℚ) = 127897/127528 by norm_num,
    logI, hp]
  rfl

theorem w1738_exact : logarithmicWidth 125365125120 126090608640 =
    ⟨6975845644619390585660,6975845644619390585725⟩ := by
  change logI (126090608640 / 125365125120 : ℚ) = _
  have hp := rationalPoint 64133 63764 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126090608640 / 125365125120 : ℚ) = 64133/63764 by norm_num,
    logI, hp]
  rfl

theorem w1739_exact : logarithmicWidth 125365125120 126816092160 =
    ⟨13911669503492479273010,13911669503492479273077⟩ := by
  change logI (126816092160 / 125365125120 : ℚ) = _
  have hp := rationalPoint 32251 31882 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126816092160 / 125365125120 : ℚ) = 32251/31882 by norm_num,
    logI, hp]
  rfl

theorem w1740_exact : logarithmicWidth 125407150080 125529292800 =
    ⟨1176883659086975955076,1176883659086975955141⟩ := by
  change logI (125529292800 / 125407150080 : ℚ) = _
  have hp := rationalPoint 510780 510283 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125529292800 / 125407150080 : ℚ) = 510780/510283 by norm_num,
    logI, hp]
  rfl

theorem w1741_exact : logarithmicWidth 125529292800 125773578240 =
    ⟨2350335812478220853168,2350335812478220853235⟩ := by
  change logI (125773578240 / 125529292800 : ℚ) = _
  have hp := rationalPoint 255887 255390 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125773578240 / 125529292800 : ℚ) = 255887/255390 by norm_num,
    logI, hp]
  rfl

theorem w1742_exact : logarithmicWidth 125529292800 126017863680 =
    ⟨4696111079336947001092,4696111079336947001157⟩ := by
  change logI (126017863680 / 125529292800 : ℚ) = _
  have hp := rationalPoint 128192 127695 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126017863680 / 125529292800 : ℚ) = 128192/127695 by norm_num,
    logI, hp]
  rfl

theorem w1743_exact : logarithmicWidth 125546496000 125727866880 =
    ⟨1745215670425396955756,1745215670425396955823⟩ := by
  change logI (125727866880 / 125546496000 : ℚ) = _
  have hp := rationalPoint 255794 255425 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125727866880 / 125546496000 : ℚ) = 255794/255425 by norm_num,
    logI, hp]
  rfl

theorem w1744_exact : logarithmicWidth 125727866880 125909237760 =
    ⟨1742699893492640911374,1742699893492640911439⟩ := by
  change logI (125909237760 / 125727866880 : ℚ) = _
  have hp := rationalPoint 256163 255794 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (125909237760 / 125727866880 : ℚ) = 256163/255794 by norm_num,
    logI, hp]
  rfl

theorem w1745_exact : logarithmicWidth 125727866880 126090608640 =
    ⟨3482891252738097176974,3482891252738097177041⟩ := by
  change logI (126090608640 / 125727866880 : ℚ) = _
  have hp := rationalPoint 128266 127897 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126090608640 / 125727866880 : ℚ) = 128266/127897 by norm_num,
    logI, hp]
  rfl

theorem w1746_exact : logarithmicWidth 125773578240 126017863680 =
    ⟨2345775266858726147918,2345775266858726147983⟩ := by
  change logI (126017863680 / 125773578240 : ℚ) = _
  have hp := rationalPoint 256384 255887 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126017863680 / 125773578240 : ℚ) = 256384/255887 by norm_num,
    logI, hp]
  rfl

theorem w1747_exact : logarithmicWidth 125895720960 126017863680 =
    ⟨1172318671644231226216,1172318671644231226281⟩ := by
  change logI (126017863680 / 125895720960 : ℚ) = _
  have hp := rationalPoint 512768 512271 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126017863680 / 125895720960 : ℚ) = 512768/512271 by norm_num,
    logI, hp]
  rfl

theorem w1748_exact : logarithmicWidth 125909237760 126090608640 =
    ⟨1740191359245456265596,1740191359245456265661⟩ := by
  change logI (126090608640 / 125909237760 : ℚ) = _
  have hp := rationalPoint 256532 256163 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126090608640 / 125909237760 : ℚ) = 256532/256163 by norm_num,
    logI, hp]
  rfl

theorem w1749_exact : logarithmicWidth 126017863680 126262149120 =
    ⟨2341232385356615125116,2341232385356615125183⟩ := by
  change logI (126262149120 / 126017863680 : ℚ) = _
  have hp := rationalPoint 256881 256384 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126262149120 / 126017863680 : ℚ) = 256881/256384 by norm_num,
    logI, hp]
  rfl

theorem w1750_exact : logarithmicWidth 126017863680 126506434560 =
    ⟨4677939450900613798068,4677939450900613798135⟩ := by
  change logI (126506434560 / 126017863680 : ℚ) = _
  have hp := rationalPoint 128689 128192 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126506434560 / 126017863680 : ℚ) = 128689/128192 by norm_num,
    logI, hp]
  rfl

theorem w1751_exact : logarithmicWidth 126017863680 126995005440 =
    ⟨9337847361904061343056,9337847361904061343123⟩ := by
  change logI (126995005440 / 126017863680 : ℚ) = _
  have hp := rationalPoint 64593 64096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126995005440 / 126017863680 : ℚ) = 64593/64096 by norm_num,
    logI, hp]
  rfl

theorem w1752_exact : logarithmicWidth 126017863680 127972147200 =
    ⟨18604120874389649438700,18604120874389649438765⟩ := by
  change logI (127972147200 / 126017863680 : ℚ) = _
  have hp := rationalPoint 32545 32048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127972147200 / 126017863680 : ℚ) = 32545/32048 by norm_num,
    logI, hp]
  rfl

theorem w1753_exact : logarithmicWidth 126017863680 129926430720 =
    ⟨36926277189528409483938,36926277189528409484005⟩ := by
  change logI (129926430720 / 126017863680 : ℚ) = _
  have hp := rationalPoint 16521 16024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129926430720 / 126017863680 : ℚ) = 16521/16024 by norm_num,
    logI, hp]
  rfl

theorem w1754_exact : logarithmicWidth 126017863680 133834997760 =
    ⟨72758002485207271293192,72758002485207271293259⟩ := by
  change logI (133834997760 / 126017863680 : ℚ) = _
  have hp := rationalPoint 8509 8012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (133834997760 / 126017863680 : ℚ) = 8509/8012 by norm_num,
    logI, hp]
  rfl

theorem w1755_exact : logarithmicWidth 126017863680 141652131840 =
    ⟨141384604886772277892348,141384604886772277892413⟩ := by
  change logI (141652131840 / 126017863680 : ℚ) = _
  have hp := rationalPoint 4503 4006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (141652131840 / 126017863680 : ℚ) = 4503/4006 by norm_num,
    logI, hp]
  rfl

theorem w1756_exact : logarithmicWidth 126090608640 126271979520 =
    ⟨1737690036452276441418,1737690036452276441485⟩ := by
  change logI (126271979520 / 126090608640 : ℚ) = _
  have hp := rationalPoint 256901 256532 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126271979520 / 126090608640 : ℚ) = 256901/256532 by norm_num,
    logI, hp]
  rfl

theorem w1757_exact : logarithmicWidth 126090608640 126453350400 =
    ⟨3472885930513120645678,3472885930513120645745⟩ := by
  change logI (126453350400 / 126090608640 : ℚ) = _
  have hp := rationalPoint 128635 128266 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126453350400 / 126090608640 : ℚ) = 128635/128266 by norm_num,
    logI, hp]
  rfl

theorem w1758_exact : logarithmicWidth 126090608640 126816092160 =
    ⟨6935823858873088687346,6935823858873088687411⟩ := by
  change logI (126816092160 / 126090608640 : ℚ) = _
  have hp := rationalPoint 64502 64133 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126816092160 / 126090608640 : ℚ) = 64502/64133 by norm_num,
    logI, hp]
  rfl

theorem w1759_exact : logarithmicWidth 126262149120 126506434560 =
    ⟨2336707065543998672950,2336707065543998673015⟩ := by
  change logI (126506434560 / 126262149120 : ℚ) = _
  have hp := rationalPoint 257378 256881 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126506434560 / 126262149120 : ℚ) = 257378/256881 by norm_num,
    logI, hp]
  rfl

theorem w1760_exact : logarithmicWidth 126271979520 126453350400 =
    ⟨1735195894060844204258,1735195894060844204323⟩ := by
  change logI (126453350400 / 126271979520 : ℚ) = _
  have hp := rationalPoint 257270 256901 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126453350400 / 126271979520 : ℚ) = 257270/256901 by norm_num,
    logI, hp]
  rfl

theorem w1761_exact : logarithmicWidth 126384291840 126506434560 =
    ⟨1167788961421590895526,1167788961421590895591⟩ := by
  change logI (126506434560 / 126384291840 : ℚ) = _
  have hp := rationalPoint 514756 514259 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126506434560 / 126384291840 : ℚ) = 514756/514259 by norm_num,
    logI, hp]
  rfl

theorem w1762_exact : logarithmicWidth 126403215360 127506186240 =
    ⟨10503103500144656625552,10503103500144656625617⟩ := by
  change logI (127506186240 / 126403215360 : ℚ) = _
  have hp := rationalPoint 64853 64292 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127506186240 / 126403215360 : ℚ) = 64853/64292 by norm_num,
    logI, hp]
  rfl

theorem w1763_exact : logarithmicWidth 126403215360 128609157120 =
    ⟨20915741813649323950664,20915741813649323950731⟩ := by
  change logI (128609157120 / 126403215360 : ℚ) = _
  have hp := rationalPoint 32707 32146 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128609157120 / 126403215360 : ℚ) = 32707/32146 by norm_num,
    logI, hp]
  rfl

theorem w1764_exact : logarithmicWidth 126403215360 130815098880 =
    ⟨41475763985332094889068,41475763985332094889135⟩ := by
  change logI (130815098880 / 126403215360 : ℚ) = _
  have hp := rationalPoint 16634 16073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130815098880 / 126403215360 : ℚ) = 16634/16073 by norm_num,
    logI, hp]
  rfl

theorem w1765_exact : logarithmicWidth 126453350400 126634721280 =
    ⟨1732708901196926673440,1732708901196926673507⟩ := by
  change logI (126634721280 / 126453350400 : ℚ) = _
  have hp := rationalPoint 257639 257270 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126634721280 / 126453350400 : ℚ) = 257639/257270 by norm_num,
    logI, hp]
  rfl

theorem w1766_exact : logarithmicWidth 126453350400 126816092160 =
    ⟨3462937928359968041664,3462937928359968041729⟩ := by
  change logI (126816092160 / 126453350400 : ℚ) = _
  have hp := rationalPoint 129004 128635 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126816092160 / 126453350400 : ℚ) = 129004/128635 by norm_num,
    logI, hp]
  rfl

theorem w1767_exact : logarithmicWidth 126506434560 126750720000 =
    ⟨2332199205783383700730,2332199205783383700797⟩ := by
  change logI (126750720000 / 126506434560 : ℚ) = _
  have hp := rationalPoint 257875 257378 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126750720000 / 126506434560 : ℚ) = 257875/257378 by norm_num,
    logI, hp]
  rfl

theorem w1768_exact : logarithmicWidth 126506434560 126995005440 =
    ⟨4659907911003447544984,4659907911003447545049⟩ := by
  change logI (126995005440 / 126506434560 : ℚ) = _
  have hp := rationalPoint 129186 128689 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126995005440 / 126506434560 : ℚ) = 129186/128689 by norm_num,
    logI, hp]
  rfl

theorem w1769_exact : logarithmicWidth 126634721280 126816092160 =
    ⟨1730229027163041368218,1730229027163041368283⟩ := by
  change logI (126816092160 / 126634721280 : ℚ) = _
  have hp := rationalPoint 258008 257639 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126816092160 / 126634721280 : ℚ) = 258008/257639 by norm_num,
    logI, hp]
  rfl

theorem w1770_exact : logarithmicWidth 126750720000 126995005440 =
    ⟨2327708705220063844248,2327708705220063844315⟩ := by
  change logI (126995005440 / 126750720000 : ℚ) = _
  have hp := rationalPoint 258372 257875 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126995005440 / 126750720000 : ℚ) = 258372/257875 by norm_num,
    logI, hp]
  rfl

theorem w1771_exact : logarithmicWidth 126816092160 126997463040 =
    ⟨1727756241437193177980,1727756241437193178045⟩ := by
  change logI (126997463040 / 126816092160 : ℚ) = _
  have hp := rationalPoint 258377 258008 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126997463040 / 126816092160 : ℚ) = 258377/258008 by norm_num,
    logI, hp]
  rfl

theorem w1772_exact : logarithmicWidth 126816092160 127178833920 =
    ⟨3453046755108815325462,3453046755108815325527⟩ := by
  change logI (127178833920 / 126816092160 : ℚ) = _
  have hp := rationalPoint 129373 129004 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127178833920 / 126816092160 : ℚ) = 129373/129004 by norm_num,
    logI, hp]
  rfl

theorem w1773_exact : logarithmicWidth 126816092160 127541575680 =
    ⟨6896258680294386370924,6896258680294386370991⟩ := by
  change logI (127541575680 / 126816092160 : ℚ) = _
  have hp := rationalPoint 64871 64502 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127541575680 / 126816092160 : ℚ) = 64871/64502 by norm_num,
    logI, hp]
  rfl

theorem w1774_exact : logarithmicWidth 126816092160 128267059200 =
    ⟨13753401019356486611962,13753401019356486612029⟩ := by
  change logI (128267059200 / 126816092160 : ℚ) = _
  have hp := rationalPoint 32620 32251 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128267059200 / 126816092160 : ℚ) = 32620/32251 by norm_num,
    logI, hp]
  rfl

theorem w1775_exact : logarithmicWidth 126872862720 126995005440 =
    ⟨1163294121071060609338,1163294121071060609403⟩ := by
  change logI (126995005440 / 126872862720 : ℚ) = _
  have hp := rationalPoint 516744 516247 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (126995005440 / 126872862720 : ℚ) = 516744/516247 by norm_num,
    logI, hp]
  rfl

theorem w1776_exact : logarithmicWidth 126995005440 127239290880 =
    ⟨2323235463774597909562,2323235463774597909629⟩ := by
  change logI (127239290880 / 126995005440 : ℚ) = _
  have hp := rationalPoint 258869 258372 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127239290880 / 126995005440 : ℚ) = 258869/258372 by norm_num,
    logI, hp]
  rfl

theorem w1777_exact : logarithmicWidth 126995005440 127483576320 =
    ⟨4642014845909972786832,4642014845909972786897⟩ := by
  change logI (127483576320 / 126995005440 : ℚ) = _
  have hp := rationalPoint 129683 129186 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127483576320 / 126995005440 : ℚ) = 129683/129186 by norm_num,
    logI, hp]
  rfl

theorem w1778_exact : logarithmicWidth 126995005440 127972147200 =
    ⟨9266273512485588095638,9266273512485588095703⟩ := by
  change logI (127972147200 / 126995005440 : ℚ) = _
  have hp := rationalPoint 65090 64593 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127972147200 / 126995005440 : ℚ) = 65090/64593 by norm_num,
    logI, hp]
  rfl

theorem w1779_exact : logarithmicWidth 126997463040 127178833920 =
    ⟨1725290513671622147476,1725290513671622147541⟩ := by
  change logI (127178833920 / 126997463040 : ℚ) = _
  have hp := rationalPoint 258746 258377 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127178833920 / 126997463040 : ℚ) = 258746/258377 by norm_num,
    logI, hp]
  rfl

theorem w1780_exact : logarithmicWidth 127178833920 127360204800 =
    ⟨1722831813691561969200,1722831813691561969265⟩ := by
  change logI (127360204800 / 127178833920 : ℚ) = _
  have hp := rationalPoint 259115 258746 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127360204800 / 127178833920 : ℚ) = 259115/258746 by norm_num,
    logI, hp]
  rfl

theorem w1781_exact : logarithmicWidth 127178833920 127541575680 =
    ⟨3443211925185571045460,3443211925185571045527⟩ := by
  change logI (127541575680 / 127178833920 : ℚ) = _
  have hp := rationalPoint 129742 129373 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127541575680 / 127178833920 : ℚ) = 129742/129373 by norm_num,
    logI, hp]
  rfl

theorem w1782_exact : logarithmicWidth 127239290880 127483576320 =
    ⟨2318779382135374877264,2318779382135374877329⟩ := by
  change logI (127483576320 / 127239290880 : ℚ) = _
  have hp := rationalPoint 259366 258869 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127483576320 / 127239290880 : ℚ) = 259366/258869 by norm_num,
    logI, hp]
  rfl

theorem w1783_exact : logarithmicWidth 127360204800 127541575680 =
    ⟨1720380111494009076252,1720380111494009076319⟩ := by
  change logI (127541575680 / 127360204800 : ℚ) = _
  have hp := rationalPoint 259484 259115 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127541575680 / 127360204800 : ℚ) = 259484/259115 by norm_num,
    logI, hp]
  rfl

theorem w1784_exact : logarithmicWidth 127361433600 127483576320 =
    ⟨1158833749492159195932,1158833749492159195997⟩ := by
  change logI (127483576320 / 127361433600 : ℚ) = _
  have hp := rationalPoint 518732 518235 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127483576320 / 127361433600 : ℚ) = 518732/518235 by norm_num,
    logI, hp]
  rfl

theorem w1785_exact : logarithmicWidth 127483576320 127727861760 =
    ⟨2314340361751264307224,2314340361751264307291⟩ := by
  change logI (127727861760 / 127483576320 : ℚ) = _
  have hp := rationalPoint 259863 259366 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127727861760 / 127483576320 : ℚ) = 259863/259366 by norm_num,
    logI, hp]
  rfl

theorem w1786_exact : logarithmicWidth 127483576320 127972147200 =
    ⟨4624258666575615308804,4624258666575615308869⟩ := by
  change logI (127972147200 / 127483576320 : ℚ) = _
  have hp := rationalPoint 130180 129683 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127972147200 / 127483576320 : ℚ) = 130180/129683 by norm_num,
    logI, hp]
  rfl

theorem w1787_exact : logarithmicWidth 127506186240 128609157120 =
    ⟨10412638313504667325104,10412638313504667325171⟩ := by
  change logI (128609157120 / 127506186240 : ℚ) = _
  have hp := rationalPoint 65414 64853 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128609157120 / 127506186240 : ℚ) = 65414/64853 by norm_num,
    logI, hp]
  rfl

theorem w1788_exact : logarithmicWidth 127541575680 127722946560 =
    ⟨1717935377246502230254,1717935377246502230319⟩ := by
  change logI (127722946560 / 127541575680 : ℚ) = _
  have hp := rationalPoint 259853 259484 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127722946560 / 127541575680 : ℚ) = 259853/259484 by norm_num,
    logI, hp]
  rfl

theorem w1789_exact : logarithmicWidth 127541575680 127904317440 =
    ⟨3433432958532414730290,3433432958532414730355⟩ := by
  change logI (127904317440 / 127541575680 : ℚ) = _
  have hp := rationalPoint 130111 129742 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127904317440 / 127541575680 : ℚ) = 130111/129742 by norm_num,
    logI, hp]
  rfl

theorem w1790_exact : logarithmicWidth 127541575680 128267059200 =
    ⟨6857142339062100241034,6857142339062100241101⟩ := by
  change logI (128267059200 / 127541575680 : ℚ) = _
  have hp := rationalPoint 65240 64871 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128267059200 / 127541575680 : ℚ) = 65240/64871 by norm_num,
    logI, hp]
  rfl

theorem w1791_exact : logarithmicWidth 127722946560 127904317440 =
    ⟨1715497581285912500032,1715497581285912500099⟩ := by
  change logI (127904317440 / 127722946560 : ℚ) = _
  have hp := rationalPoint 260222 259853 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127904317440 / 127722946560 : ℚ) = 260222/259853 by norm_num,
    logI, hp]
  rfl

theorem w1792_exact : logarithmicWidth 127727861760 127972147200 =
    ⟨2309918304824351001576,2309918304824351001641⟩ := by
  change logI (127972147200 / 127727861760 : ℚ) = _
  have hp := rationalPoint 260360 259863 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127972147200 / 127727861760 : ℚ) = 260360/259863 by norm_num,
    logI, hp]
  rfl

theorem w1793_exact : logarithmicWidth 127850004480 127972147200 =
    ⟨1154407451712603180212,1154407451712603180279⟩ := by
  change logI (127972147200 / 127850004480 : ℚ) = _
  have hp := rationalPoint 520720 520223 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (127972147200 / 127850004480 : ℚ) = 520720/520223 by norm_num,
    logI, hp]
  rfl

theorem w1794_exact : logarithmicWidth 127904317440 128085688320 =
    ⟨1713066694117243528054,1713066694117243528119⟩ := by
  change logI (128085688320 / 127904317440 : ℚ) = _
  have hp := rationalPoint 260591 260222 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128085688320 / 127904317440 : ℚ) = 260591/260222 by norm_num,
    logI, hp]
  rfl

theorem w1795_exact : logarithmicWidth 127904317440 128267059200 =
    ⟨3423709380529685510740,3423709380529685510807⟩ := by
  change logI (128267059200 / 127904317440 : ℚ) = _
  have hp := rationalPoint 130480 130111 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128267059200 / 127904317440 : ℚ) = 130480/130111 by norm_num,
    logI, hp]
  rfl

theorem w1796_exact : logarithmicWidth 127972147200 128216432640 =
    ⟨2305513114302752801186,2305513114302752801253⟩ := by
  change logI (128216432640 / 127972147200 : ℚ) = _
  have hp := rationalPoint 260857 260360 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128216432640 / 127972147200 : ℚ) = 260857/260360 by norm_num,
    logI, hp]
  rfl

theorem w1797_exact : logarithmicWidth 127972147200 128460718080 =
    ⟨4606637808176273209000,4606637808176273209067⟩ := by
  change logI (128460718080 / 127972147200 : ℚ) = _
  have hp := rationalPoint 130677 130180 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128460718080 / 127972147200 : ℚ) = 130677/130180 by norm_num,
    logI, hp]
  rfl

theorem w1798_exact : logarithmicWidth 127972147200 128949288960 =
    ⟨9195788537824875907202,9195788537824875907269⟩ := by
  change logI (128949288960 / 127972147200 : ℚ) = _
  have hp := rationalPoint 65587 65090 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128949288960 / 127972147200 : ℚ) = 65587/65090 by norm_num,
    logI, hp]
  rfl

theorem w1799_exact : logarithmicWidth 127972147200 129926430720 =
    ⟨18322156315138760045232,18322156315138760045299⟩ := by
  change logI (129926430720 / 127972147200 : ℚ) = _
  have hp := rationalPoint 33042 32545 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129926430720 / 127972147200 : ℚ) = 33042/32545 by norm_num,
    logI, hp]
  rfl

theorem w1800_exact : logarithmicWidth 128085688320 128267059200 =
    ⟨1710642686412441982680,1710642686412441982747⟩ := by
  change logI (128267059200 / 128085688320 : ℚ) = _
  have hp := rationalPoint 260960 260591 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128267059200 / 128085688320 : ℚ) = 260960/260591 by norm_num,
    logI, hp]
  rfl

theorem w1801_exact : logarithmicWidth 128216432640 128460718080 =
    ⟨2301124693873520407812,2301124693873520407877⟩ := by
  change logI (128460718080 / 128216432640 : ℚ) = _
  have hp := rationalPoint 261354 260857 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128460718080 / 128216432640 : ℚ) = 261354/260857 by norm_num,
    logI, hp]
  rfl

theorem w1802_exact : logarithmicWidth 128267059200 128448430080 =
    ⟨1708225529009218095466,1708225529009218095533⟩ := by
  change logI (128448430080 / 128267059200 : ℚ) = _
  have hp := rationalPoint 261329 260960 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128448430080 / 128267059200 : ℚ) = 261329/260960 by norm_num,
    logI, hp]
  rfl

theorem w1803_exact : logarithmicWidth 128267059200 128629800960 =
    ⟨3414040721919094279440,3414040721919094279505⟩ := by
  change logI (128629800960 / 128267059200 : ℚ) = _
  have hp := rationalPoint 130849 130480 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128629800960 / 128267059200 : ℚ) = 130849/130480 by norm_num,
    logI, hp]
  rfl

theorem w1804_exact : logarithmicWidth 128267059200 128992542720 =
    ⟨6818467240647327577378,6818467240647327577445⟩ := by
  change logI (128992542720 / 128267059200 : ℚ) = _
  have hp := rationalPoint 65609 65240 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128992542720 / 128267059200 : ℚ) = 65609/65240 by norm_num,
    logI, hp]
  rfl

theorem w1805_exact : logarithmicWidth 128267059200 129718026240 =
    ⟨13598693201545099610672,13598693201545099610737⟩ := by
  change logI (129718026240 / 128267059200 : ℚ) = _
  have hp := rationalPoint 32989 32620 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129718026240 / 128267059200 : ℚ) = 32989/32620 by norm_num,
    logI, hp]
  rfl

theorem w1806_exact : logarithmicWidth 128338575360 128460718080 =
    ⟨1150014838771715329392,1150014838771715329459⟩ := by
  change logI (128460718080 / 128338575360 : ℚ) = _
  have hp := rationalPoint 522708 522211 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128460718080 / 128338575360 : ℚ) = 522708/522211 by norm_num,
    logI, hp]
  rfl

theorem w1807_exact : logarithmicWidth 128448430080 128629800960 =
    ⟨1705815192909876183968,1705815192909876184035⟩ := by
  change logI (128629800960 / 128448430080 : ℚ) = _
  have hp := rationalPoint 261698 261329 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128629800960 / 128448430080 : ℚ) = 261698/261329 by norm_num,
    logI, hp]
  rfl

theorem w1808_exact : logarithmicWidth 128460718080 128705003520 =
    ⟨2296752947955618141232,2296752947955618141297⟩ := by
  change logI (128705003520 / 128460718080 : ℚ) = _
  have hp := rationalPoint 261851 261354 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128705003520 / 128460718080 : ℚ) = 261851/261354 by norm_num,
    logI, hp]
  rfl

theorem w1809_exact : logarithmicWidth 128460718080 128949288960 =
    ⟨4589150729648602698200,4589150729648602698265⟩ := by
  change logI (128949288960 / 128460718080 : ℚ) = _
  have hp := rationalPoint 131174 130677 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128949288960 / 128460718080 : ℚ) = 131174/130677 by norm_num,
    logI, hp]
  rfl

theorem w1810_exact : logarithmicWidth 128609157120 129712128000 =
    ⟨10323718215204568738146,10323718215204568738213⟩ := by
  change logI (129712128000 / 128609157120 : ℚ) = _
  have hp := rationalPoint 65975 65414 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129712128000 / 128609157120 : ℚ) = 65975/65414 by norm_num,
    logI, hp]
  rfl

theorem w1811_exact : logarithmicWidth 128609157120 130815098880 =
    ⟨20560022171682770938398,20560022171682770938465⟩ := by
  change logI (130815098880 / 128609157120 : ℚ) = _
  have hp := rationalPoint 33268 32707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (130815098880 / 128609157120 : ℚ) = 33268/32707 by norm_num,
    logI, hp]
  rfl

theorem w1812_exact : logarithmicWidth 128629800960 128811171840 =
    ⟨1703411649280155061488,1703411649280155061555⟩ := by
  change logI (128811171840 / 128629800960 : ℚ) = _
  have hp := rationalPoint 262067 261698 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128811171840 / 128629800960 : ℚ) = 262067/261698 by norm_num,
    logI, hp]
  rfl

theorem w1813_exact : logarithmicWidth 128629800960 128992542720 =
    ⟨3404426518728233297932,3404426518728233297999⟩ := by
  change logI (128992542720 / 128629800960 : ℚ) = _
  have hp := rationalPoint 131218 130849 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128992542720 / 128629800960 : ℚ) = 131218/130849 by norm_num,
    logI, hp]
  rfl

theorem w1814_exact : logarithmicWidth 128705003520 128949288960 =
    ⟨2292397781692984556960,2292397781692984557027⟩ := by
  change logI (128949288960 / 128705003520 : ℚ) = _
  have hp := rationalPoint 262348 261851 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128949288960 / 128705003520 : ℚ) = 262348/261851 by norm_num,
    logI, hp]
  rfl

theorem w1815_exact : logarithmicWidth 128811171840 128992542720 =
    ⟨1701014869448078236442,1701014869448078236507⟩ := by
  change logI (128992542720 / 128811171840 : ℚ) = _
  have hp := rationalPoint 262436 262067 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128992542720 / 128811171840 : ℚ) = 262436/262067 by norm_num,
    logI, hp]
  rfl

theorem w1816_exact : logarithmicWidth 128827146240 128949288960 =
    ⟨1145655527606484948548,1145655527606484948613⟩ := by
  change logI (128949288960 / 128827146240 : ℚ) = _
  have hp := rationalPoint 524696 524199 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (128949288960 / 128827146240 : ℚ) = 524696/524199 by norm_num,
    logI, hp]
  rfl

theorem w1817_exact : logarithmicWidth 128949288960 129193574400 =
    ⟨2288059100947671866540,2288059100947671866605⟩ := by
  change logI (129193574400 / 128949288960 : ℚ) = _
  have hp := rationalPoint 262845 262348 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129193574400 / 128949288960 : ℚ) = 262845/262348 by norm_num,
    logI, hp]
  rfl

theorem w1818_exact : logarithmicWidth 128949288960 129437859840 =
    ⟨4571795913240734984910,4571795913240734984977⟩ := by
  change logI (129437859840 / 128949288960 : ℚ) = _
  have hp := rationalPoint 131671 131174 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129437859840 / 128949288960 : ℚ) = 131671/131174 by norm_num,
    logI, hp]
  rfl

theorem w1819_exact : logarithmicWidth 128949288960 129926430720 =
    ⟨9126367777313884138024,9126367777313884138089⟩ := by
  change logI (129926430720 / 128949288960 : ℚ) = _
  have hp := rationalPoint 66084 65587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129926430720 / 128949288960 : ℚ) = 66084/65587 by norm_num,
    logI, hp]
  rfl

theorem w1820_exact : logarithmicWidth 128992542720 129173913600 =
    ⟨1698624824902813804996,1698624824902813805063⟩ := by
  change logI (129173913600 / 128992542720 : ℚ) = _
  have hp := rationalPoint 262805 262436 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129173913600 / 128992542720 : ℚ) = 262805/262436 by norm_num,
    logI, hp]
  rfl

theorem w1821_exact : logarithmicWidth 128992542720 129355284480 =
    ⟨3394866312196357746874,3394866312196357746941⟩ := by
  change logI (129355284480 / 128992542720 : ℚ) = _
  have hp := rationalPoint 131587 131218 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129355284480 / 128992542720 : ℚ) = 131587/131218 by norm_num,
    logI, hp]
  rfl

theorem w1822_exact : logarithmicWidth 128992542720 129718026240 =
    ⟨6780225960897772033286,6780225960897772033351⟩ := by
  change logI (129718026240 / 128992542720 : ℚ) = _
  have hp := rationalPoint 65978 65609 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129718026240 / 128992542720 : ℚ) = 65978/65609 by norm_num,
    logI, hp]
  rfl

theorem w1823_exact : logarithmicWidth 129173913600 129355284480 =
    ⟨1696241487293543941872,1696241487293543941939⟩ := by
  change logI (129355284480 / 129173913600 : ℚ) = _
  have hp := rationalPoint 263174 262805 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (129355284480 / 129173913600 : ℚ) = 263174/262805 by norm_num,
    logI, hp]
  rfl

#print axioms w1696_exact
#print axioms w1697_exact
#print axioms w1698_exact
#print axioms w1699_exact
#print axioms w1700_exact
#print axioms w1701_exact
#print axioms w1702_exact
#print axioms w1703_exact
#print axioms w1704_exact
#print axioms w1705_exact
#print axioms w1706_exact
#print axioms w1707_exact
#print axioms w1708_exact
#print axioms w1709_exact
#print axioms w1710_exact
#print axioms w1711_exact
#print axioms w1712_exact
#print axioms w1713_exact
#print axioms w1714_exact
#print axioms w1715_exact
#print axioms w1716_exact
#print axioms w1717_exact
#print axioms w1718_exact
#print axioms w1719_exact
#print axioms w1720_exact
#print axioms w1721_exact
#print axioms w1722_exact
#print axioms w1723_exact
#print axioms w1724_exact
#print axioms w1725_exact
#print axioms w1726_exact
#print axioms w1727_exact
#print axioms w1728_exact
#print axioms w1729_exact
#print axioms w1730_exact
#print axioms w1731_exact
#print axioms w1732_exact
#print axioms w1733_exact
#print axioms w1734_exact
#print axioms w1735_exact
#print axioms w1736_exact
#print axioms w1737_exact
#print axioms w1738_exact
#print axioms w1739_exact
#print axioms w1740_exact
#print axioms w1741_exact
#print axioms w1742_exact
#print axioms w1743_exact
#print axioms w1744_exact
#print axioms w1745_exact
#print axioms w1746_exact
#print axioms w1747_exact
#print axioms w1748_exact
#print axioms w1749_exact
#print axioms w1750_exact
#print axioms w1751_exact
#print axioms w1752_exact
#print axioms w1753_exact
#print axioms w1754_exact
#print axioms w1755_exact
#print axioms w1756_exact
#print axioms w1757_exact
#print axioms w1758_exact
#print axioms w1759_exact
#print axioms w1760_exact
#print axioms w1761_exact
#print axioms w1762_exact
#print axioms w1763_exact
#print axioms w1764_exact
#print axioms w1765_exact
#print axioms w1766_exact
#print axioms w1767_exact
#print axioms w1768_exact
#print axioms w1769_exact
#print axioms w1770_exact
#print axioms w1771_exact
#print axioms w1772_exact
#print axioms w1773_exact
#print axioms w1774_exact
#print axioms w1775_exact
#print axioms w1776_exact
#print axioms w1777_exact
#print axioms w1778_exact
#print axioms w1779_exact
#print axioms w1780_exact
#print axioms w1781_exact
#print axioms w1782_exact
#print axioms w1783_exact
#print axioms w1784_exact
#print axioms w1785_exact
#print axioms w1786_exact
#print axioms w1787_exact
#print axioms w1788_exact
#print axioms w1789_exact
#print axioms w1790_exact
#print axioms w1791_exact
#print axioms w1792_exact
#print axioms w1793_exact
#print axioms w1794_exact
#print axioms w1795_exact
#print axioms w1796_exact
#print axioms w1797_exact
#print axioms w1798_exact
#print axioms w1799_exact
#print axioms w1800_exact
#print axioms w1801_exact
#print axioms w1802_exact
#print axioms w1803_exact
#print axioms w1804_exact
#print axioms w1805_exact
#print axioms w1806_exact
#print axioms w1807_exact
#print axioms w1808_exact
#print axioms w1809_exact
#print axioms w1810_exact
#print axioms w1811_exact
#print axioms w1812_exact
#print axioms w1813_exact
#print axioms w1814_exact
#print axioms w1815_exact
#print axioms w1816_exact
#print axioms w1817_exact
#print axioms w1818_exact
#print axioms w1819_exact
#print axioms w1820_exact
#print axioms w1821_exact
#print axioms w1822_exact
#print axioms w1823_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1696To1823
