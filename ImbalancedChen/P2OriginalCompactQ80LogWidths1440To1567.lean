import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 1440 through 1567.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1440To1567

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1440_exact : logarithmicWidth 113315020800 113437163520 =
    ⟨1302404231389646911706,1302404231389646911773⟩ := by
  change logI (113437163520 / 113315020800 : ℚ) = _
  have hp := rationalPoint 461577 461080 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113437163520 / 113315020800 : ℚ) = 461577/461080 by norm_num,
    logI, hp]
  rfl

theorem w1441_exact : logarithmicWidth 113315020800 113559306240 =
    ⟨2603406861897554233648,2603406861897554233715⟩ := by
  change logI (113559306240 / 113315020800 : ℚ) = _
  have hp := rationalPoint 231037 230540 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113559306240 / 113315020800 : ℚ) = 231037/230540 by norm_num,
    logI, hp]
  rfl

theorem w1442_exact : logarithmicWidth 113315020800 113803591680 =
    ⟨5201219364411508084016,5201219364411508084081⟩ := by
  change logI (113803591680 / 113315020800 : ℚ) = _
  have hp := rationalPoint 115767 115270 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113803591680 / 113315020800 : ℚ) = 115767/115270 by norm_num,
    logI, hp]
  rfl

theorem w1443_exact : logarithmicWidth 113315020800 114292162560 =
    ⟨10380157103111141257546,10380157103111141257613⟩ := by
  change logI (114292162560 / 113315020800 : ℚ) = _
  have hp := rationalPoint 58132 57635 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114292162560 / 113315020800 : ℚ) = 58132/57635 by norm_num,
    logI, hp]
  rfl

theorem w1444_exact : logarithmicWidth 113394647040 113576017920 =
    ⟨1932090972789779204144,1932090972789779204211⟩ := by
  change logI (113576017920 / 113394647040 : ℚ) = _
  have hp := rationalPoint 231071 230702 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113576017920 / 113394647040 : ℚ) = 231071/230702 by norm_num,
    logI, hp]
  rfl

theorem w1445_exact : logarithmicWidth 113394647040 113757388800 =
    ⟨3861099027025261021246,3861099027025261021313⟩ := by
  change logI (113757388800 / 113394647040 : ℚ) = _
  have hp := rationalPoint 115720 115351 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113757388800 / 113394647040 : ℚ) = 115720/115351 by norm_num,
    logI, hp]
  rfl

theorem w1446_exact : logarithmicWidth 113559306240 113803591680 =
    ⟨2597812502513953850364,2597812502513953850429⟩ := by
  change logI (113803591680 / 113559306240 : ℚ) = _
  have hp := rationalPoint 231534 231037 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113803591680 / 113559306240 : ℚ) = 231534/231037 by norm_num,
    logI, hp]
  rfl

theorem w1447_exact : logarithmicWidth 113576017920 113757388800 =
    ⟨1929008054235481817096,1929008054235481817163⟩ := by
  change logI (113757388800 / 113576017920 : ℚ) = _
  have hp := rationalPoint 231440 231071 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113757388800 / 113576017920 : ℚ) = 231440/231071 by norm_num,
    logI, hp]
  rfl

theorem w1448_exact : logarithmicWidth 113666703360 113757388800 =
    ⟨964119277323938585270,964119277323938585337⟩ := by
  change logI (113757388800 / 113666703360 : ℚ) = _
  have hp := rationalPoint 462880 462511 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113757388800 / 113666703360 : ℚ) = 462880/462511 by norm_num,
    logI, hp]
  rfl

theorem w1449_exact : logarithmicWidth 113681448960 113803591680 =
    ⟨1298208459424934126828,1298208459424934126895⟩ := by
  change logI (113803591680 / 113681448960 : ℚ) = _
  have hp := rationalPoint 463068 462571 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113803591680 / 113681448960 : ℚ) = 463068/462571 by norm_num,
    logI, hp]
  rfl

theorem w1450_exact : logarithmicWidth 113757388800 113938759680 =
    ⟨1925934958456145466690,1925934958456145466757⟩ := by
  change logI (113938759680 / 113757388800 : ℚ) = _
  have hp := rationalPoint 231809 231440 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113938759680 / 113757388800 : ℚ) = 231809/231440 by norm_num,
    logI, hp]
  rfl

theorem w1451_exact : logarithmicWidth 113757388800 114120130560 =
    ⟨3848806597036683996006,3848806597036683996073⟩ := by
  change logI (114120130560 / 113757388800 : ℚ) = _
  have hp := rationalPoint 116089 115720 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114120130560 / 113757388800 : ℚ) = 116089/115720 by norm_num,
    logI, hp]
  rfl

theorem w1452_exact : logarithmicWidth 113757388800 114482872320 =
    ⟨7685398785613738154092,7685398785613738154159⟩ := by
  change logI (114482872320 / 113757388800 : ℚ) = _
  have hp := rationalPoint 58229 57860 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114482872320 / 113757388800 : ℚ) = 58229/57860 by norm_num,
    logI, hp]
  rfl

theorem w1453_exact : logarithmicWidth 113757388800 115208355840 =
    ⟨15322248330501591032584,15322248330501591032649⟩ := by
  change logI (115208355840 / 113757388800 : ℚ) = _
  have hp := rationalPoint 29299 28930 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115208355840 / 113757388800 : ℚ) = 29299/28930 by norm_num,
    logI, hp]
  rfl

theorem w1454_exact : logarithmicWidth 113803591680 113925734400 =
    ⟨1296815869849255895826,1296815869849255895891⟩ := by
  change logI (113925734400 / 113803591680 : ℚ) = _
  have hp := rationalPoint 463565 463068 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113925734400 / 113803591680 : ℚ) = 463565/463068 by norm_num,
    logI, hp]
  rfl

theorem w1455_exact : logarithmicWidth 113803591680 114047877120 =
    ⟨2592242134586278464572,2592242134586278464639⟩ := by
  change logI (114047877120 / 113803591680 : ℚ) = _
  have hp := rationalPoint 232031 231534 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114047877120 / 113803591680 : ℚ) = 232031/231534 by norm_num,
    logI, hp]
  rfl

theorem w1456_exact : logarithmicWidth 113803591680 114292162560 =
    ⟨5178937738699633173526,5178937738699633173593⟩ := by
  change logI (114292162560 / 113803591680 : ℚ) = _
  have hp := rationalPoint 116264 115767 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114292162560 / 113803591680 : ℚ) = 116264/115767 by norm_num,
    logI, hp]
  rfl

theorem w1457_exact : logarithmicWidth 113938759680 114120130560 =
    ⟨1922871638580538529314,1922871638580538529379⟩ := by
  change logI (114120130560 / 113938759680 : ℚ) = _
  have hp := rationalPoint 232178 231809 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114120130560 / 113938759680 : ℚ) = 232178/231809 by norm_num,
    logI, hp]
  rfl

theorem w1458_exact : logarithmicWidth 114029445120 114120130560 =
    ⟨961053513477051330272,961053513477051330339⟩ := by
  change logI (114120130560 / 114029445120 : ℚ) = _
  have hp := rationalPoint 464356 463987 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114120130560 / 114029445120 : ℚ) = 464356/463987 by norm_num,
    logI, hp]
  rfl

theorem w1459_exact : logarithmicWidth 114047877120 114292162560 =
    ⟨2586695604113354708952,2586695604113354709019⟩ := by
  change logI (114292162560 / 114047877120 : ℚ) = _
  have hp := rationalPoint 232528 232031 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114292162560 / 114047877120 : ℚ) = 232528/232031 by norm_num,
    logI, hp]
  rfl

theorem w1460_exact : logarithmicWidth 114120130560 114301501440 =
    ⟨1919818048035162495802,1919818048035162495869⟩ := by
  change logI (114301501440 / 114120130560 : ℚ) = _
  have hp := rationalPoint 232547 232178 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114301501440 / 114120130560 : ℚ) = 232547/232178 by norm_num,
    logI, hp]
  rfl

theorem w1461_exact : logarithmicWidth 114120130560 114482872320 =
    ⟨3836592188577054158080,3836592188577054158145⟩ := by
  change logI (114482872320 / 114120130560 : ℚ) = _
  have hp := rationalPoint 116458 116089 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114482872320 / 114120130560 : ℚ) = 116458/116089 by norm_num,
    logI, hp]
  rfl

theorem w1462_exact : logarithmicWidth 114170019840 114292162560 =
    ⟨1292655969608872596922,1292655969608872596987⟩ := by
  change logI (114292162560 / 114170019840 : ℚ) = _
  have hp := rationalPoint 465056 464559 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114292162560 / 114170019840 : ℚ) = 465056/464559 by norm_num,
    logI, hp]
  rfl

theorem w1463_exact : logarithmicWidth 114270535680 115373506560 =
    ⟨11612931173550704951348,11612931173550704951415⟩ := by
  change logI (115373506560 / 114270535680 : ℚ) = _
  have hp := rationalPoint 58682 58121 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115373506560 / 114270535680 : ℚ) = 58682/58121 by norm_num,
    logI, hp]
  rfl

theorem w1464_exact : logarithmicWidth 114292162560 114414305280 =
    ⟨1291275260548203288062,1291275260548203288129⟩ := by
  change logI (114414305280 / 114292162560 : ℚ) = _
  have hp := rationalPoint 465553 465056 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114414305280 / 114292162560 : ℚ) = 465553/465056 by norm_num,
    logI, hp]
  rfl

theorem w1465_exact : logarithmicWidth 114292162560 114536448000 =
    ⟨2581172758409240421546,2581172758409240421611⟩ := by
  change logI (114536448000 / 114292162560 : ℚ) = _
  have hp := rationalPoint 233025 232528 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114536448000 / 114292162560 : ℚ) = 233025/232528 by norm_num,
    logI, hp]
  rfl

theorem w1466_exact : logarithmicWidth 114292162560 114780733440 =
    ⟨5156846204498454230208,5156846204498454230273⟩ := by
  change logI (114780733440 / 114292162560 : ℚ) = _
  have hp := rationalPoint 116761 116264 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114780733440 / 114292162560 : ℚ) = 116761/116264 by norm_num,
    logI, hp]
  rfl

theorem w1467_exact : logarithmicWidth 114292162560 115269304320 =
    ⟨10291788544040217227414,10291788544040217227481⟩ := by
  change logI (115269304320 / 114292162560 : ℚ) = _
  have hp := rationalPoint 58629 58132 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115269304320 / 114292162560 : ℚ) = 58629/58132 by norm_num,
    logI, hp]
  rfl

theorem w1468_exact : logarithmicWidth 114292162560 116246446080 =
    ⟨20496700438921913583200,20496700438921913583265⟩ := by
  change logI (116246446080 / 114292162560 : ℚ) = _
  have hp := rationalPoint 29563 29066 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116246446080 / 114292162560 : ℚ) = 29563/29066 by norm_num,
    logI, hp]
  rfl

theorem w1469_exact : logarithmicWidth 114292162560 118200729600 =
    ⟨40651675837837710300312,40651675837837710300377⟩ := by
  change logI (118200729600 / 114292162560 : ℚ) = _
  have hp := rationalPoint 15030 14533 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118200729600 / 114292162560 : ℚ) = 15030/14533 by norm_num,
    logI, hp]
  rfl

theorem w1470_exact : logarithmicWidth 114301501440 114482872320 =
    ⟨1916774140541891662272,1916774140541891662337⟩ := by
  change logI (114482872320 / 114301501440 : ℚ) = _
  have hp := rationalPoint 232916 232547 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114482872320 / 114301501440 : ℚ) = 232916/232547 by norm_num,
    logI, hp]
  rfl

theorem w1471_exact : logarithmicWidth 114392186880 114482872320 =
    ⟨958007185225332823986,958007185225332824053⟩ := by
  change logI (114482872320 / 114392186880 : ℚ) = _
  have hp := rationalPoint 465832 465463 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114482872320 / 114392186880 : ℚ) = 465832/465463 by norm_num,
    logI, hp]
  rfl

theorem w1472_exact : logarithmicWidth 114482872320 114664243200 =
    ⟨1913739870115635239334,1913739870115635239401⟩ := by
  change logI (114664243200 / 114482872320 : ℚ) = _
  have hp := rationalPoint 233285 232916 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114664243200 / 114482872320 : ℚ) = 233285/232916 by norm_num,
    logI, hp]
  rfl

theorem w1473_exact : logarithmicWidth 114482872320 114845614080 =
    ⟨3824455061177656870994,3824455061177656871059⟩ := by
  change logI (114845614080 / 114482872320 : ℚ) = _
  have hp := rationalPoint 116827 116458 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114845614080 / 114482872320 : ℚ) = 116827/116458 by norm_num,
    logI, hp]
  rfl

theorem w1474_exact : logarithmicWidth 114482872320 115208355840 =
    ⟨7636849544887852878488,7636849544887852878555⟩ := by
  change logI (115208355840 / 114482872320 : ℚ) = _
  have hp := rationalPoint 58598 58229 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115208355840 / 114482872320 : ℚ) = 58598/58229 by norm_num,
    logI, hp]
  rfl

theorem w1475_exact : logarithmicWidth 114536448000 114780733440 =
    ⟨2575673446089213808660,2575673446089213808725⟩ := by
  change logI (114780733440 / 114536448000 : ℚ) = _
  have hp := rationalPoint 233522 233025 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114780733440 / 114536448000 : ℚ) = 233522/233025 by norm_num,
    logI, hp]
  rfl

theorem w1476_exact : logarithmicWidth 114658590720 114780733440 =
    ⟨1287150773962939163022,1287150773962939163089⟩ := by
  change logI (114780733440 / 114658590720 : ℚ) = _
  have hp := rationalPoint 467044 466547 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114780733440 / 114658590720 : ℚ) = 467044/466547 by norm_num,
    logI, hp]
  rfl

theorem w1477_exact : logarithmicWidth 114664243200 114845614080 =
    ⟨1910715191062021631654,1910715191062021631719⟩ := by
  change logI (114845614080 / 114664243200 : ℚ) = _
  have hp := rationalPoint 233654 233285 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114845614080 / 114664243200 : ℚ) = 233654/233285 by norm_num,
    logI, hp]
  rfl

theorem w1478_exact : logarithmicWidth 114754928640 114845614080 =
    ⟨954980108333065117000,954980108333065117065⟩ := by
  change logI (114845614080 / 114754928640 : ℚ) = _
  have hp := rationalPoint 467308 466939 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114845614080 / 114754928640 : ℚ) = 467308/466939 by norm_num,
    logI, hp]
  rfl

theorem w1479_exact : logarithmicWidth 114780733440 114902876160 =
    ⟨1285781794029963482174,1285781794029963482239⟩ := by
  change logI (114902876160 / 114780733440 : ℚ) = _
  have hp := rationalPoint 467541 467044 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (114902876160 / 114780733440 : ℚ) = 467541/467044 by norm_num,
    logI, hp]
  rfl

theorem w1480_exact : logarithmicWidth 114780733440 115025018880 =
    ⟨2570197517055941331918,2570197517055941331985⟩ := by
  change logI (115025018880 / 114780733440 : ℚ) = _
  have hp := rationalPoint 234019 233522 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115025018880 / 114780733440 : ℚ) = 234019/233522 by norm_num,
    logI, hp]
  rfl

theorem w1481_exact : logarithmicWidth 114780733440 115269304320 =
    ⟨5134942339541762997200,5134942339541762997267⟩ := by
  change logI (115269304320 / 114780733440 : ℚ) = _
  have hp := rationalPoint 117258 116761 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115269304320 / 114780733440 : ℚ) = 117258/116761 by norm_num,
    logI, hp]
  rfl

theorem w1482_exact : logarithmicWidth 114845614080 115026984960 =
    ⟨1907700057975104642932,1907700057975104642999⟩ := by
  change logI (115026984960 / 114845614080 : ℚ) = _
  have hp := rationalPoint 234023 233654 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115026984960 / 114845614080 : ℚ) = 234023/233654 by norm_num,
    logI, hp]
  rfl

theorem w1483_exact : logarithmicWidth 114845614080 115208355840 =
    ⟨3812394483710196007488,3812394483710196007553⟩ := by
  change logI (115208355840 / 114845614080 : ℚ) = _
  have hp := rationalPoint 117196 116827 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115208355840 / 114845614080 : ℚ) = 117196/116827 by norm_num,
    logI, hp]
  rfl

theorem w1484_exact : logarithmicWidth 115025018880 115269304320 =
    ⟨2564744822485821665276,2564744822485821665343⟩ := by
  change logI (115269304320 / 115025018880 : ℚ) = _
  have hp := rationalPoint 234516 234019 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115269304320 / 115025018880 : ℚ) = 234516/234019 by norm_num,
    logI, hp]
  rfl

theorem w1485_exact : logarithmicWidth 115026984960 115208355840 =
    ⟨1904694425735091364552,1904694425735091364617⟩ := by
  change logI (115208355840 / 115026984960 : ℚ) = _
  have hp := rationalPoint 234392 234023 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115208355840 / 115026984960 : ℚ) = 234392/234023 by norm_num,
    logI, hp]
  rfl

theorem w1486_exact : logarithmicWidth 115117670400 115208355840 =
    ⟨951972100885761848068,951972100885761848133⟩ := by
  change logI (115208355840 / 115117670400 : ℚ) = _
  have hp := rationalPoint 468784 468415 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115208355840 / 115117670400 : ℚ) = 468784/468415 by norm_num,
    logI, hp]
  rfl

theorem w1487_exact : logarithmicWidth 115147161600 115269304320 =
    ⟨1281692270796722360558,1281692270796722360623⟩ := by
  change logI (115269304320 / 115147161600 : ℚ) = _
  have hp := rationalPoint 469032 468535 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115269304320 / 115147161600 : ℚ) = 469032/468535 by norm_num,
    logI, hp]
  rfl

theorem w1488_exact : logarithmicWidth 115208355840 115389726720 =
    ⟨1901698249506091509046,1901698249506091509113⟩ := by
  change logI (115389726720 / 115208355840 : ℚ) = _
  have hp := rationalPoint 234761 234392 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115389726720 / 115208355840 : ℚ) = 234761/234392 by norm_num,
    logI, hp]
  rfl

theorem w1489_exact : logarithmicWidth 115208355840 115571097600 =
    ⟨3800409734239979461768,3800409734239979461833⟩ := by
  change logI (115571097600 / 115208355840 : ℚ) = _
  have hp := rationalPoint 117565 117196 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115571097600 / 115208355840 : ℚ) = 117565/117196 by norm_num,
    logI, hp]
  rfl

theorem w1490_exact : logarithmicWidth 115208355840 115933839360 =
    ⟨7588909834121844637640,7588909834121844637705⟩ := by
  change logI (115933839360 / 115208355840 : ℚ) = _
  have hp := rationalPoint 58967 58598 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115933839360 / 115208355840 : ℚ) = 58967/58598 by norm_num,
    logI, hp]
  rfl

theorem w1491_exact : logarithmicWidth 115208355840 116659322880 =
    ⟨15130478080144395666874,15130478080144395666939⟩ := by
  change logI (116659322880 / 115208355840 : ℚ) = _
  have hp := rationalPoint 29668 29299 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116659322880 / 115208355840 : ℚ) = 29668/29299 by norm_num,
    logI, hp]
  rfl

theorem w1492_exact : logarithmicWidth 115269304320 115391447040 =
    ⟨1280334871165311017536,1280334871165311017603⟩ := by
  change logI (115391447040 / 115269304320 : ℚ) = _
  have hp := rationalPoint 469529 469032 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115391447040 / 115269304320 : ℚ) = 469529/469032 by norm_num,
    logI, hp]
  rfl

theorem w1493_exact : logarithmicWidth 115269304320 115513589760 =
    ⟨2559315214815503112768,2559315214815503112833⟩ := by
  change logI (115513589760 / 115269304320 : ℚ) = _
  have hp := rationalPoint 235013 234516 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115513589760 / 115269304320 : ℚ) = 235013/234516 by norm_num,
    logI, hp]
  rfl

theorem w1494_exact : logarithmicWidth 115269304320 115757875200 =
    ⟨5113223762544075034672,5113223762544075034739⟩ := by
  change logI (115757875200 / 115269304320 : ℚ) = _
  have hp := rationalPoint 117755 117258 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115757875200 / 115269304320 : ℚ) = 117755/117258 by norm_num,
    logI, hp]
  rfl

theorem w1495_exact : logarithmicWidth 115269304320 116246446080 =
    ⟨10204911894881696355780,10204911894881696355847⟩ := by
  change logI (116246446080 / 115269304320 : ℚ) = _
  have hp := rationalPoint 59126 58629 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116246446080 / 115269304320 : ℚ) = 59126/58629 by norm_num,
    logI, hp]
  rfl

theorem w1496_exact : logarithmicWidth 115373506560 116476477440 =
    ⟨11502438009989063199106,11502438009989063199171⟩ := by
  change logI (116476477440 / 115373506560 : ℚ) = _
  have hp := rationalPoint 59243 58682 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116476477440 / 115373506560 : ℚ) = 59243/58682 by norm_num,
    logI, hp]
  rfl

theorem w1497_exact : logarithmicWidth 115373506560 117579448320 =
    ⟨22896465665878448999868,22896465665878448999933⟩ := by
  change logI (117579448320 / 115373506560 : ℚ) = _
  have hp := rationalPoint 29902 29341 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117579448320 / 115373506560 : ℚ) = 29902/29341 by norm_num,
    logI, hp]
  rfl

theorem w1498_exact : logarithmicWidth 115389726720 115571097600 =
    ⟨1898711484733887952718,1898711484733887952785⟩ := by
  change logI (115571097600 / 115389726720 : ℚ) = _
  have hp := rationalPoint 235130 234761 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115571097600 / 115389726720 : ℚ) = 235130/234761 by norm_num,
    logI, hp]
  rfl

theorem w1499_exact : logarithmicWidth 115513589760 115757875200 =
    ⟨2553908547728571921902,2553908547728571921969⟩ := by
  change logI (115757875200 / 115513589760 : ℚ) = _
  have hp := rationalPoint 235510 235013 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115757875200 / 115513589760 : ℚ) = 235510/235013 by norm_num,
    logI, hp]
  rfl

theorem w1500_exact : logarithmicWidth 115571097600 115752468480 =
    ⟨1895734087143728254522,1895734087143728254589⟩ := by
  change logI (115752468480 / 115571097600 : ℚ) = _
  have hp := rationalPoint 235499 235130 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115752468480 / 115571097600 : ℚ) = 235499/235130 by norm_num,
    logI, hp]
  rfl

theorem w1501_exact : logarithmicWidth 115571097600 115933839360 =
    ⟨3788500099881865175866,3788500099881865175933⟩ := by
  change logI (115933839360 / 115571097600 : ℚ) = _
  have hp := rationalPoint 117934 117565 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115933839360 / 115571097600 : ℚ) = 117934/117565 by norm_num,
    logI, hp]
  rfl

theorem w1502_exact : logarithmicWidth 115635732480 115757875200 =
    ⟨1276279868583222046386,1276279868583222046451⟩ := by
  change logI (115757875200 / 115635732480 : ℚ) = _
  have hp := rationalPoint 471020 470523 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115757875200 / 115635732480 : ℚ) = 471020/470523 by norm_num,
    logI, hp]
  rfl

theorem w1503_exact : logarithmicWidth 115752468480 115933839360 =
    ⟨1892766012738136921342,1892766012738136921407⟩ := by
  change logI (115933839360 / 115752468480 : ℚ) = _
  have hp := rationalPoint 235868 235499 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115933839360 / 115752468480 : ℚ) = 235868/235499 by norm_num,
    logI, hp]
  rfl

theorem w1504_exact : logarithmicWidth 115757875200 115880017920 =
    ⟨1274933902934496936932,1274933902934496936999⟩ := by
  change logI (115880017920 / 115757875200 : ℚ) = _
  have hp := rationalPoint 471517 471020 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (115880017920 / 115757875200 : ℚ) = 471517/471020 by norm_num,
    logI, hp]
  rfl

theorem w1505_exact : logarithmicWidth 115757875200 116002160640 =
    ⟨2548524676142408970894,2548524676142408970961⟩ := by
  change logI (116002160640 / 115757875200 : ℚ) = _
  have hp := rationalPoint 236007 235510 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116002160640 / 115757875200 : ℚ) = 236007/235510 by norm_num,
    logI, hp]
  rfl

theorem w1506_exact : logarithmicWidth 115757875200 116246446080 =
    ⟨5091688132337621321104,5091688132337621321169⟩ := by
  change logI (116246446080 / 115757875200 : ℚ) = _
  have hp := rationalPoint 118252 117755 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116246446080 / 115757875200 : ℚ) = 118252/117755 by norm_num,
    logI, hp]
  rfl

theorem w1507_exact : logarithmicWidth 115933839360 116115210240 =
    ⟨1889807217794748192672,1889807217794748192737⟩ := by
  change logI (116115210240 / 115933839360 : ℚ) = _
  have hp := rationalPoint 236237 235868 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116115210240 / 115933839360 : ℚ) = 236237/235868 by norm_num,
    logI, hp]
  rfl

theorem w1508_exact : logarithmicWidth 115933839360 116296581120 =
    ⟨3776664876658907313162,3776664876658907313229⟩ := by
  change logI (116296581120 / 115933839360 : ℚ) = _
  have hp := rationalPoint 118303 117934 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116296581120 / 115933839360 : ℚ) = 118303/117934 by norm_num,
    logI, hp]
  rfl

theorem w1509_exact : logarithmicWidth 115933839360 116659322880 =
    ⟨7541568246022551029228,7541568246022551029295⟩ := by
  change logI (116659322880 / 115933839360 : ℚ) = _
  have hp := rationalPoint 59336 58967 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116659322880 / 115933839360 : ℚ) = 59336/58967 by norm_num,
    logI, hp]
  rfl

theorem w1510_exact : logarithmicWidth 116002160640 116246446080 =
    ⟨2543163456195212350204,2543163456195212350271⟩ := by
  change logI (116246446080 / 116002160640 : ℚ) = _
  have hp := rationalPoint 236504 236007 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116246446080 / 116002160640 : ℚ) = 236504/236007 by norm_num,
    logI, hp]
  rfl

theorem w1511_exact : logarithmicWidth 116115210240 116296581120 =
    ⟨1886857658864159120488,1886857658864159120555⟩ := by
  change logI (116296581120 / 116115210240 : ℚ) = _
  have hp := rationalPoint 236606 236237 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116296581120 / 116115210240 : ℚ) = 236606/236237 by norm_num,
    logI, hp]
  rfl

theorem w1512_exact : logarithmicWidth 116124303360 116246446080 =
    ⟨1270912985745158579350,1270912985745158579417⟩ := by
  change logI (116246446080 / 116124303360 : ℚ) = _
  have hp := rationalPoint 473008 472511 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116246446080 / 116124303360 : ℚ) = 473008/472511 by norm_num,
    logI, hp]
  rfl

theorem w1513_exact : logarithmicWidth 116246446080 116368588800 =
    ⟨1269578310214915194820,1269578310214915194885⟩ := by
  change logI (116368588800 / 116246446080 : ℚ) = _
  have hp := rationalPoint 473505 473008 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116368588800 / 116246446080 : ℚ) = 473505/473008 by norm_num,
    logI, hp]
  rfl

theorem w1514_exact : logarithmicWidth 116246446080 116490731520 =
    ⟨2537824745233183400764,2537824745233183400831⟩ := by
  change logI (116490731520 / 116246446080 : ℚ) = _
  have hp := rationalPoint 237001 236504 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116490731520 / 116246446080 : ℚ) = 237001/236504 by norm_num,
    logI, hp]
  rfl

theorem w1515_exact : logarithmicWidth 116246446080 116735016960 =
    ⟨5070333147031057212624,5070333147031057212689⟩ := by
  change logI (116735016960 / 116246446080 : ℚ) = _
  have hp := rationalPoint 118749 118252 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116735016960 / 116246446080 : ℚ) = 118749/118252 by norm_num,
    logI, hp]
  rfl

theorem w1516_exact : logarithmicWidth 116246446080 117223587840 =
    ⟨10119489690220311038870,10119489690220311038937⟩ := by
  change logI (117223587840 / 116246446080 : ℚ) = _
  have hp := rationalPoint 59623 59126 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117223587840 / 116246446080 : ℚ) = 59623/59126 by norm_num,
    logI, hp]
  rfl

theorem w1517_exact : logarithmicWidth 116246446080 118200729600 =
    ⟨20154975398915796717106,20154975398915796717171⟩ := by
  change logI (118200729600 / 116246446080 : ℚ) = _
  have hp := rationalPoint 30060 29563 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118200729600 / 116246446080 : ℚ) = 30060/29563 by norm_num,
    logI, hp]
  rfl

theorem w1518_exact : logarithmicWidth 116296581120 116477952000 =
    ⟨1883917292767802722920,1883917292767802722987⟩ := by
  change logI (116477952000 / 116296581120 : ℚ) = _
  have hp := rationalPoint 236975 236606 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116477952000 / 116296581120 : ℚ) = 236975/236606 by norm_num,
    logI, hp]
  rfl

theorem w1519_exact : logarithmicWidth 116296581120 116659322880 =
    ⟨3764903369363643716060,3764903369363643716125⟩ := by
  change logI (116659322880 / 116296581120 : ℚ) = _
  have hp := rationalPoint 118672 118303 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116659322880 / 116296581120 : ℚ) = 118672/118303 by norm_num,
    logI, hp]
  rfl

theorem w1520_exact : logarithmicWidth 116476477440 117579448320 =
    ⟨11394027655889385800752,11394027655889385800819⟩ := by
  change logI (117579448320 / 116476477440 : ℚ) = _
  have hp := rationalPoint 59804 59243 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117579448320 / 116476477440 : ℚ) = 59804/59243 by norm_num,
    logI, hp]
  rfl

theorem w1521_exact : logarithmicWidth 116477952000 116659322880 =
    ⟨1880986076595840993132,1880986076595840993199⟩ := by
  change logI (116659322880 / 116477952000 : ℚ) = _
  have hp := rationalPoint 237344 236975 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116659322880 / 116477952000 : ℚ) = 237344/236975 by norm_num,
    logI, hp]
  rfl

theorem w1522_exact : logarithmicWidth 116490731520 116735016960 =
    ⟨2532508401797873811852,2532508401797873811919⟩ := by
  change logI (116735016960 / 116490731520 : ℚ) = _
  have hp := rationalPoint 237498 237001 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116735016960 / 116490731520 : ℚ) = 237498/237001 by norm_num,
    logI, hp]
  rfl

theorem w1523_exact : logarithmicWidth 116612874240 116735016960 =
    ⟨1265591050446650972208,1265591050446650972273⟩ := by
  change logI (116735016960 / 116612874240 : ℚ) = _
  have hp := rationalPoint 474996 474499 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116735016960 / 116612874240 : ℚ) = 474996/474499 by norm_num,
    logI, hp]
  rfl

theorem w1524_exact : logarithmicWidth 116659322880 116840693760 =
    ⟨1878063967705077547430,1878063967705077547495⟩ := by
  change logI (116840693760 / 116659322880 : ℚ) = _
  have hp := rationalPoint 237713 237344 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116840693760 / 116659322880 : ℚ) = 237713/237344 by norm_num,
    logI, hp]
  rfl

theorem w1525_exact : logarithmicWidth 116659322880 117022064640 =
    ⟨3753214891421967246860,3753214891421967246925⟩ := by
  change logI (117022064640 / 116659322880 : ℚ) = _
  have hp := rationalPoint 119041 118672 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117022064640 / 116659322880 : ℚ) = 119041/118672 by norm_num,
    logI, hp]
  rfl

theorem w1526_exact : logarithmicWidth 116659322880 117384806400 =
    ⟨7494813656181492278934,7494813656181492278999⟩ := by
  change logI (117384806400 / 116659322880 : ℚ) = _
  have hp := rationalPoint 59705 59336 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117384806400 / 116659322880 : ℚ) = 59705/59336 by norm_num,
    logI, hp]
  rfl

theorem w1527_exact : logarithmicWidth 116659322880 118110289920 =
    ⟨14943448870541441833686,14943448870541441833753⟩ := by
  change logI (118110289920 / 116659322880 : ℚ) = _
  have hp := rationalPoint 30037 29668 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118110289920 / 116659322880 : ℚ) = 30037/29668 by norm_num,
    logI, hp]
  rfl

theorem w1528_exact : logarithmicWidth 116735016960 116857159680 =
    ⟨1264267523574098357624,1264267523574098357691⟩ := by
  change logI (116857159680 / 116735016960 : ℚ) = _
  have hp := rationalPoint 475493 474996 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116857159680 / 116735016960 : ℚ) = 475493/474996 by norm_num,
    logI, hp]
  rfl

theorem w1529_exact : logarithmicWidth 116735016960 116979302400 =
    ⟨2527214285613691421854,2527214285613691421919⟩ := by
  change logI (116979302400 / 116735016960 : ℚ) = _
  have hp := rationalPoint 237995 237498 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (116979302400 / 116735016960 : ℚ) = 237995/237498 by norm_num,
    logI, hp]
  rfl

theorem w1530_exact : logarithmicWidth 116735016960 117223587840 =
    ⟨5049156543189253826244,5049156543189253826311⟩ := by
  change logI (117223587840 / 116735016960 : ℚ) = _
  have hp := rationalPoint 119246 118749 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117223587840 / 116735016960 : ℚ) = 119246/118749 by norm_num,
    logI, hp]
  rfl

theorem w1531_exact : logarithmicWidth 116840693760 117022064640 =
    ⟨1875150923716889699426,1875150923716889699491⟩ := by
  change logI (117022064640 / 116840693760 : ℚ) = _
  have hp := rationalPoint 238082 237713 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117022064640 / 116840693760 : ℚ) = 238082/237713 by norm_num,
    logI, hp]
  rfl

theorem w1532_exact : logarithmicWidth 116979302400 117223587840 =
    ⟨2521942257575562404386,2521942257575562404453⟩ := by
  change logI (117223587840 / 116979302400 : ℚ) = _
  have hp := rationalPoint 238492 237995 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117223587840 / 116979302400 : ℚ) = 238492/237995 by norm_num,
    logI, hp]
  rfl

theorem w1533_exact : logarithmicWidth 117022064640 117203435520 =
    ⟨1872246902515179749618,1872246902515179749683⟩ := by
  change logI (117203435520 / 117022064640 : ℚ) = _
  have hp := rationalPoint 238451 238082 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117203435520 / 117022064640 : ℚ) = 238451/238082 by norm_num,
    logI, hp]
  rfl

theorem w1534_exact : logarithmicWidth 117022064640 117384806400 =
    ⟨3741598764759525032074,3741598764759525032139⟩ := by
  change logI (117384806400 / 117022064640 : ℚ) = _
  have hp := rationalPoint 119410 119041 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117384806400 / 117022064640 : ℚ) = 119410/119041 by norm_num,
    logI, hp]
  rfl

theorem w1535_exact : logarithmicWidth 117101445120 117223587840 =
    ⟨1260313500390107293566,1260313500390107293633⟩ := by
  change logI (117223587840 / 117101445120 : ℚ) = _
  have hp := rationalPoint 476984 476487 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117223587840 / 117101445120 : ℚ) = 476984/476487 by norm_num,
    logI, hp]
  rfl

theorem w1536_exact : logarithmicWidth 117203435520 117384806400 =
    ⟨1869351862244345282448,1869351862244345282513⟩ := by
  change logI (117384806400 / 117203435520 : ℚ) = _
  have hp := rationalPoint 238820 238451 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117384806400 / 117203435520 : ℚ) = 238820/238451 by norm_num,
    logI, hp]
  rfl

theorem w1537_exact : logarithmicWidth 117223587840 117345730560 =
    ⟨1259000983067887194918,1259000983067887194983⟩ := by
  change logI (117345730560 / 117223587840 : ℚ) = _
  have hp := rationalPoint 477481 476984 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117345730560 / 117223587840 : ℚ) = 477481/476984 by norm_num,
    logI, hp]
  rfl

theorem w1538_exact : logarithmicWidth 117223587840 117467873280 =
    ⟨2516692179736747560890,2516692179736747560957⟩ := by
  change logI (117467873280 / 117223587840 : ℚ) = _
  have hp := rationalPoint 238989 238492 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117467873280 / 117223587840 : ℚ) = 238989/238492 by norm_num,
    logI, hp]
  rfl

theorem w1539_exact : logarithmicWidth 117223587840 117712158720 =
    ⟨5028156095033558039560,5028156095033558039625⟩ := by
  change logI (117712158720 / 117223587840 : ℚ) = _
  have hp := rationalPoint 119743 119246 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117712158720 / 117223587840 : ℚ) = 119743/119246 by norm_num,
    logI, hp]
  rfl

theorem w1540_exact : logarithmicWidth 117223587840 118200729600 =
    ⟨10035485708695485678232,10035485708695485678299⟩ := by
  change logI (118200729600 / 117223587840 : ℚ) = _
  have hp := rationalPoint 60120 59623 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118200729600 / 117223587840 : ℚ) = 60120/59623 by norm_num,
    logI, hp]
  rfl

theorem w1541_exact : logarithmicWidth 117384806400 117566177280 =
    ⟨1866465761307268265330,1866465761307268265397⟩ := by
  change logI (117566177280 / 117384806400 : ℚ) = _
  have hp := rationalPoint 239189 238820 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117566177280 / 117384806400 : ℚ) = 239189/238820 by norm_num,
    logI, hp]
  rfl

theorem w1542_exact : logarithmicWidth 117384806400 117747548160 =
    ⟨3730054319670591012198,3730054319670591012265⟩ := by
  change logI (117747548160 / 117384806400 : ℚ) = _
  have hp := rationalPoint 119779 119410 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117747548160 / 117384806400 : ℚ) = 119779/119410 by norm_num,
    logI, hp]
  rfl

theorem w1543_exact : logarithmicWidth 117384806400 118110289920 =
    ⟨7448635214359949554746,7448635214359949554813⟩ := by
  change logI (118110289920 / 117384806400 : ℚ) = _
  have hp := rationalPoint 60074 59705 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118110289920 / 117384806400 : ℚ) = 60074/59705 by norm_num,
    logI, hp]
  rfl

theorem w1544_exact : logarithmicWidth 117467873280 117712158720 =
    ⟨2511463915296810478662,2511463915296810478727⟩ := by
  change logI (117712158720 / 117467873280 : ℚ) = _
  have hp := rationalPoint 239486 238989 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117712158720 / 117467873280 : ℚ) = 239486/238989 by norm_num,
    logI, hp]
  rfl

theorem w1545_exact : logarithmicWidth 117566177280 117747548160 =
    ⟨1863588558363322746864,1863588558363322746931⟩ := by
  change logI (117747548160 / 117566177280 : ℚ) = _
  have hp := rationalPoint 239558 239189 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117747548160 / 117566177280 : ℚ) = 239558/239189 by norm_num,
    logI, hp]
  rfl

theorem w1546_exact : logarithmicWidth 117579448320 118682419200 =
    ⟨11287641768889708287516,11287641768889708287581⟩ := by
  change logI (118682419200 / 117579448320 : ℚ) = _
  have hp := rationalPoint 60365 59804 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118682419200 / 117579448320 : ℚ) = 60365/59804 by norm_num,
    logI, hp]
  rfl

theorem w1547_exact : logarithmicWidth 117579448320 119785390080 =
    ⟨22470865934375679831660,22470865934375679831727⟩ := by
  change logI (119785390080 / 117579448320 : ℚ) = _
  have hp := rationalPoint 30463 29902 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119785390080 / 117579448320 : ℚ) = 30463/29902 by norm_num,
    logI, hp]
  rfl

theorem w1548_exact : logarithmicWidth 117579448320 121991331840 =
    ⟨44531665937949555891654,44531665937949555891719⟩ := by
  change logI (121991331840 / 117579448320 : ℚ) = _
  have hp := rationalPoint 15512 14951 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121991331840 / 117579448320 : ℚ) = 15512/14951 by norm_num,
    logI, hp]
  rfl

theorem w1549_exact : logarithmicWidth 117590016000 117712158720 =
    ⟨1255079782618175804918,1255079782618175804983⟩ := by
  change logI (117712158720 / 117590016000 : ℚ) = _
  have hp := rationalPoint 478972 478475 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117712158720 / 117590016000 : ℚ) = 478972/478475 by norm_num,
    logI, hp]
  rfl

theorem w1550_exact : logarithmicWidth 117712158720 117834301440 =
    ⟨1253778138043623917606,1253778138043623917671⟩ := by
  change logI (117834301440 / 117712158720 : ℚ) = _
  have hp := rationalPoint 479469 478972 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117834301440 / 117712158720 : ℚ) = 479469/478972 by norm_num,
    logI, hp]
  rfl

theorem w1551_exact : logarithmicWidth 117712158720 117956444160 =
    ⟨2506257328589735350444,2506257328589735350511⟩ := by
  change logI (117956444160 / 117712158720 : ℚ) = _
  have hp := rationalPoint 239983 239486 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117956444160 / 117712158720 : ℚ) = 239983/239486 by norm_num,
    logI, hp]
  rfl

theorem w1552_exact : logarithmicWidth 117712158720 118200729600 =
    ⟨5007329613661927638670,5007329613661927638737⟩ := by
  change logI (118200729600 / 117712158720 : ℚ) = _
  have hp := rationalPoint 120240 119743 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118200729600 / 117712158720 : ℚ) = 120240/119743 by norm_num,
    logI, hp]
  rfl

theorem w1553_exact : logarithmicWidth 117747548160 117928919040 =
    ⟨1860720212326400953792,1860720212326400953859⟩ := by
  change logI (117928919040 / 117747548160 : ℚ) = _
  have hp := rationalPoint 239927 239558 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (117928919040 / 117747548160 : ℚ) = 239927/239558 by norm_num,
    logI, hp]
  rfl

theorem w1554_exact : logarithmicWidth 117747548160 118110289920 =
    ⟨3718580894689358542544,3718580894689358542609⟩ := by
  change logI (118110289920 / 117747548160 : ℚ) = _
  have hp := rationalPoint 120148 119779 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118110289920 / 117747548160 : ℚ) = 120148/119779 by norm_num,
    logI, hp]
  rfl

theorem w1555_exact : logarithmicWidth 117928919040 118110289920 =
    ⟨1857860682362957588748,1857860682362957588815⟩ := by
  change logI (118110289920 / 117928919040 : ℚ) = _
  have hp := rationalPoint 240296 239927 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118110289920 / 117928919040 : ℚ) = 240296/239927 by norm_num,
    logI, hp]
  rfl

theorem w1556_exact : logarithmicWidth 117956444160 118200729600 =
    ⟨2501072285072192288222,2501072285072192288287⟩ := by
  change logI (118200729600 / 117956444160 : ℚ) = _
  have hp := rationalPoint 240480 239983 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118200729600 / 117956444160 : ℚ) = 240480/239983 by norm_num,
    logI, hp]
  rfl

theorem w1557_exact : logarithmicWidth 118078586880 118200729600 =
    ⟨1249889353320610330698,1249889353320610330763⟩ := by
  change logI (118200729600 / 118078586880 : ℚ) = _
  have hp := rationalPoint 480960 480463 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118200729600 / 118078586880 : ℚ) = 480960/480463 by norm_num,
    logI, hp]
  rfl

theorem w1558_exact : logarithmicWidth 118110289920 118291660800 =
    ⟨1855009927890072133382,1855009927890072133447⟩ := by
  change logI (118291660800 / 118110289920 : ℚ) = _
  have hp := rationalPoint 240665 240296 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118291660800 / 118110289920 : ℚ) = 240665/240296 by norm_num,
    logI, hp]
  rfl

theorem w1559_exact : logarithmicWidth 118110289920 118473031680 =
    ⟨3707177836463601097066,3707177836463601097131⟩ := by
  change logI (118473031680 / 118110289920 : ℚ) = _
  have hp := rationalPoint 120517 120148 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118473031680 / 118110289920 : ℚ) = 120517/120148 by norm_num,
    logI, hp]
  rfl

theorem w1560_exact : logarithmicWidth 118110289920 118835773440 =
    ⟨7403022336094251494862,7403022336094251494927⟩ := by
  change logI (118835773440 / 118110289920 : ℚ) = _
  have hp := rationalPoint 60443 60074 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118835773440 / 118110289920 : ℚ) = 60443/60074 by norm_num,
    logI, hp]
  rfl

theorem w1561_exact : logarithmicWidth 118110289920 119561256960 =
    ⟨14760987030701877811708,14760987030701877811773⟩ := by
  change logI (119561256960 / 118110289920 : ℚ) = _
  have hp := rationalPoint 30406 30037 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119561256960 / 118110289920 : ℚ) = 30406/30037 by norm_num,
    logI, hp]
  rfl

theorem w1562_exact : logarithmicWidth 118200729600 118322872320 =
    ⟨1248598446948223784918,1248598446948223784983⟩ := by
  change logI (118322872320 / 118200729600 : ℚ) = _
  have hp := rationalPoint 481457 480960 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118322872320 / 118200729600 : ℚ) = 481457/480960 by norm_num,
    logI, hp]
  rfl

theorem w1563_exact : logarithmicWidth 118200729600 118445015040 =
    ⟨2495908651311947999650,2495908651311947999715⟩ := by
  change logI (118445015040 / 118200729600 : ℚ) = _
  have hp := rationalPoint 240977 240480 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118445015040 / 118200729600 : ℚ) = 240977/240480 by norm_num,
    logI, hp]
  rfl

theorem w1564_exact : logarithmicWidth 118200729600 118689300480 =
    ⟨4986674946288367730220,4986674946288367730287⟩ := by
  change logI (118689300480 / 118200729600 : ℚ) = _
  have hp := rationalPoint 120737 120240 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (118689300480 / 118200729600 : ℚ) = 120737/120240 by norm_num,
    logI, hp]
  rfl

theorem w1565_exact : logarithmicWidth 118200729600 119177871360 =
    ⟨9952864921789481123734,9952864921789481123801⟩ := by
  change logI (119177871360 / 118200729600 : ℚ) = _
  have hp := rationalPoint 60617 60120 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (119177871360 / 118200729600 : ℚ) = 60617/60120 by norm_num,
    logI, hp]
  rfl

theorem w1566_exact : logarithmicWidth 118200729600 120155013120 =
    ⟨19824458366914156678208,19824458366914156678273⟩ := by
  change logI (120155013120 / 118200729600 : ℚ) = _
  have hp := rationalPoint 30557 30060 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (120155013120 / 118200729600 : ℚ) = 30557/30060 by norm_num,
    logI, hp]
  rfl

theorem w1567_exact : logarithmicWidth 118200729600 122109296640 =
    ⟨39329065188969307408718,39329065188969307408783⟩ := by
  change logI (122109296640 / 118200729600 : ℚ) = _
  have hp := rationalPoint 15527 15030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (122109296640 / 118200729600 : ℚ) = 15527/15030 by norm_num,
    logI, hp]
  rfl

#print axioms w1440_exact
#print axioms w1441_exact
#print axioms w1442_exact
#print axioms w1443_exact
#print axioms w1444_exact
#print axioms w1445_exact
#print axioms w1446_exact
#print axioms w1447_exact
#print axioms w1448_exact
#print axioms w1449_exact
#print axioms w1450_exact
#print axioms w1451_exact
#print axioms w1452_exact
#print axioms w1453_exact
#print axioms w1454_exact
#print axioms w1455_exact
#print axioms w1456_exact
#print axioms w1457_exact
#print axioms w1458_exact
#print axioms w1459_exact
#print axioms w1460_exact
#print axioms w1461_exact
#print axioms w1462_exact
#print axioms w1463_exact
#print axioms w1464_exact
#print axioms w1465_exact
#print axioms w1466_exact
#print axioms w1467_exact
#print axioms w1468_exact
#print axioms w1469_exact
#print axioms w1470_exact
#print axioms w1471_exact
#print axioms w1472_exact
#print axioms w1473_exact
#print axioms w1474_exact
#print axioms w1475_exact
#print axioms w1476_exact
#print axioms w1477_exact
#print axioms w1478_exact
#print axioms w1479_exact
#print axioms w1480_exact
#print axioms w1481_exact
#print axioms w1482_exact
#print axioms w1483_exact
#print axioms w1484_exact
#print axioms w1485_exact
#print axioms w1486_exact
#print axioms w1487_exact
#print axioms w1488_exact
#print axioms w1489_exact
#print axioms w1490_exact
#print axioms w1491_exact
#print axioms w1492_exact
#print axioms w1493_exact
#print axioms w1494_exact
#print axioms w1495_exact
#print axioms w1496_exact
#print axioms w1497_exact
#print axioms w1498_exact
#print axioms w1499_exact
#print axioms w1500_exact
#print axioms w1501_exact
#print axioms w1502_exact
#print axioms w1503_exact
#print axioms w1504_exact
#print axioms w1505_exact
#print axioms w1506_exact
#print axioms w1507_exact
#print axioms w1508_exact
#print axioms w1509_exact
#print axioms w1510_exact
#print axioms w1511_exact
#print axioms w1512_exact
#print axioms w1513_exact
#print axioms w1514_exact
#print axioms w1515_exact
#print axioms w1516_exact
#print axioms w1517_exact
#print axioms w1518_exact
#print axioms w1519_exact
#print axioms w1520_exact
#print axioms w1521_exact
#print axioms w1522_exact
#print axioms w1523_exact
#print axioms w1524_exact
#print axioms w1525_exact
#print axioms w1526_exact
#print axioms w1527_exact
#print axioms w1528_exact
#print axioms w1529_exact
#print axioms w1530_exact
#print axioms w1531_exact
#print axioms w1532_exact
#print axioms w1533_exact
#print axioms w1534_exact
#print axioms w1535_exact
#print axioms w1536_exact
#print axioms w1537_exact
#print axioms w1538_exact
#print axioms w1539_exact
#print axioms w1540_exact
#print axioms w1541_exact
#print axioms w1542_exact
#print axioms w1543_exact
#print axioms w1544_exact
#print axioms w1545_exact
#print axioms w1546_exact
#print axioms w1547_exact
#print axioms w1548_exact
#print axioms w1549_exact
#print axioms w1550_exact
#print axioms w1551_exact
#print axioms w1552_exact
#print axioms w1553_exact
#print axioms w1554_exact
#print axioms w1555_exact
#print axioms w1556_exact
#print axioms w1557_exact
#print axioms w1558_exact
#print axioms w1559_exact
#print axioms w1560_exact
#print axioms w1561_exact
#print axioms w1562_exact
#print axioms w1563_exact
#print axioms w1564_exact
#print axioms w1565_exact
#print axioms w1566_exact
#print axioms w1567_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1440To1567
