import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 288 through 415.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths0288To0415

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w0288_exact : logarithmicWidth 66600960000 66782330880 =
    ⟨3287729271785159110384,3287729271785159110451⟩ := by
  change logI (66782330880 / 66600960000 : ℚ) = _
  have hp := rationalPoint 135869 135500 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66782330880 / 66600960000 : ℚ) = 135869/135500 by norm_num,
    logI, hp]
  rfl

theorem w0289_exact : logarithmicWidth 66600960000 66963701760 =
    ⟨6566541657267256120076,6566541657267256120141⟩ := by
  change logI (66963701760 / 66600960000 : ℚ) = _
  have hp := rationalPoint 68119 67750 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66963701760 / 66600960000 : ℚ) = 68119/67750 by norm_num,
    logI, hp]
  rfl

theorem w0290_exact : logarithmicWidth 66600960000 67326443520 =
    ⟨13097608328773203187406,13097608328773203187473⟩ := by
  change logI (67326443520 / 66600960000 : ℚ) = _
  have hp := rationalPoint 34244 33875 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67326443520 / 66600960000 : ℚ) = 34244/33875 by norm_num,
    logI, hp]
  rfl

theorem w0291_exact : logarithmicWidth 66656501760 66900787200 =
    ⟨4422421380454430613812,4422421380454430613879⟩ := by
  change logI (66900787200 / 66656501760 : ℚ) = _
  have hp := rationalPoint 136110 135613 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66900787200 / 66656501760 : ℚ) = 136110/135613 by norm_num,
    logI, hp]
  rfl

theorem w0292_exact : logarithmicWidth 66782330880 66963701760 =
    ⟨3278812385482097009684,3278812385482097009749⟩ := by
  change logI (66963701760 / 66782330880 : ℚ) = _
  have hp := rationalPoint 136238 135869 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (66963701760 / 66782330880 : ℚ) = 136238/135869 by norm_num,
    logI, hp]
  rfl

theorem w0293_exact : logarithmicWidth 66842787840 69048729600 =
    ⟨39252696349017080544878,39252696349017080544943⟩ := by
  change logI (69048729600 / 66842787840 : ℚ) = _
  have hp := rationalPoint 17560 16999 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69048729600 / 66842787840 : ℚ) = 17560/16999 by norm_num,
    logI, hp]
  rfl

theorem w0294_exact : logarithmicWidth 66900787200 67145072640 =
    ⟨4406302485765313031418,4406302485765313031485⟩ := by
  change logI (67145072640 / 66900787200 : ℚ) = _
  have hp := rationalPoint 136607 136110 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67145072640 / 66900787200 : ℚ) = 136607/136110 by norm_num,
    logI, hp]
  rfl

theorem w0295_exact : logarithmicWidth 66900787200 67389358080 =
    ⟨8796603150940396984452,8796603150940396984519⟩ := by
  change logI (67389358080 / 66900787200 : ℚ) = _
  have hp := rationalPoint 68552 68055 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67389358080 / 66900787200 : ℚ) = 68552/68055 by norm_num,
    logI, hp]
  rfl

theorem w0296_exact : logarithmicWidth 66963701760 67145072640 =
    ⟨3269943736633711455404,3269943736633711455471⟩ := by
  change logI (67145072640 / 66963701760 : ℚ) = _
  have hp := rationalPoint 136607 136238 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67145072640 / 66963701760 : ℚ) = 136607/136238 by norm_num,
    logI, hp]
  rfl

theorem w0297_exact : logarithmicWidth 66963701760 67326443520 =
    ⟨6531066671505947067328,6531066671505947067395⟩ := by
  change logI (67326443520 / 66963701760 : ℚ) = _
  have hp := rationalPoint 68488 68119 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67326443520 / 66963701760 : ℚ) = 68488/68119 by norm_num,
    logI, hp]
  rfl

theorem w0298_exact : logarithmicWidth 67145072640 67326443520 =
    ⟨3261122934872235611918,3261122934872235611983⟩ := by
  change logI (67326443520 / 67145072640 : ℚ) = _
  have hp := rationalPoint 136976 136607 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67326443520 / 67145072640 : ℚ) = 136976/136607 by norm_num,
    logI, hp]
  rfl

theorem w0299_exact : logarithmicWidth 67145072640 67389358080 =
    ⟨4390300665175083953030,4390300665175083953095⟩ := by
  change logI (67389358080 / 67145072640 : ℚ) = _
  have hp := rationalPoint 137104 136607 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67389358080 / 67145072640 : ℚ) = 137104/136607 by norm_num,
    logI, hp]
  rfl

theorem w0300_exact : logarithmicWidth 67326443520 67507814400 =
    ⟨3252349594030708056628,3252349594030708056695⟩ := by
  change logI (67507814400 / 67326443520 : ℚ) = _
  have hp := rationalPoint 137345 136976 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67507814400 / 67326443520 : ℚ) = 137345/136976 by norm_num,
    logI, hp]
  rfl

theorem w0301_exact : logarithmicWidth 67326443520 67689185280 =
    ⟨6495972926117325552276,6495972926117325552341⟩ := by
  change logI (67689185280 / 67326443520 : ℚ) = _
  have hp := rationalPoint 68857 68488 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67689185280 / 67326443520 : ℚ) = 68857/68488 by norm_num,
    logI, hp]
  rfl

theorem w0302_exact : logarithmicWidth 67326443520 68051927040 =
    ⟨12957227234414915680282,12957227234414915680347⟩ := by
  change logI (68051927040 / 67326443520 : ℚ) = _
  have hp := rationalPoint 34613 34244 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68051927040 / 67326443520 : ℚ) = 34613/34244 by norm_num,
    logI, hp]
  rfl

theorem w0303_exact : logarithmicWidth 67389358080 67633643520 =
    ⟨4374414647805911207354,4374414647805911207421⟩ := by
  change logI (67633643520 / 67389358080 : ℚ) = _
  have hp := rationalPoint 137601 137104 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67633643520 / 67389358080 : ℚ) = 137601/137104 by norm_num,
    logI, hp]
  rfl

theorem w0304_exact : logarithmicWidth 67389358080 67877928960 =
    ⟨8733057828913970153582,8733057828913970153649⟩ := by
  change logI (67877928960 / 67389358080 : ℚ) = _
  have hp := rationalPoint 69049 68552 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67877928960 / 67389358080 : ℚ) = 69049/68552 by norm_num,
    logI, hp]
  rfl

theorem w0305_exact : logarithmicWidth 67389358080 68366499840 =
    ⟨17403481838644284049928,17403481838644284049995⟩ := by
  change logI (68366499840 / 67389358080 : ℚ) = _
  have hp := rationalPoint 34773 34276 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68366499840 / 67389358080 : ℚ) = 34773/34276 by norm_num,
    logI, hp]
  rfl

theorem w0306_exact : logarithmicWidth 67389358080 69343641600 =
    ⟨34559977600122507796600,34559977600122507796665⟩ := by
  change logI (69343641600 / 67389358080 : ℚ) = _
  have hp := rationalPoint 17635 17138 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69343641600 / 67389358080 : ℚ) = 17635/17138 by norm_num,
    logI, hp]
  rfl

theorem w0307_exact : logarithmicWidth 67389358080 71297925120 =
    ⟨68159374114998892083894,68159374114998892083961⟩ := by
  change logI (71297925120 / 67389358080 : ℚ) = _
  have hp := rationalPoint 9066 8569 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71297925120 / 67389358080 : ℚ) = 9066/8569 by norm_num,
    logI, hp]
  rfl

theorem w0308_exact : logarithmicWidth 67507814400 67689185280 =
    ⟨3243623332086617495646,3243623332086617495713⟩ := by
  change logI (67689185280 / 67507814400 : ℚ) = _
  have hp := rationalPoint 137714 137345 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67689185280 / 67507814400 : ℚ) = 137714/137345 by norm_num,
    logI, hp]
  rfl

theorem w0309_exact : logarithmicWidth 67633643520 67877928960 =
    ⟨4358643181108058946222,4358643181108058946289⟩ := by
  change logI (67877928960 / 67633643520 : ℚ) = _
  have hp := rationalPoint 138098 137601 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67877928960 / 67633643520 : ℚ) = 138098/137601 by norm_num,
    logI, hp]
  rfl

theorem w0310_exact : logarithmicWidth 67689185280 67870556160 =
    ⟨3234943771106452283568,3234943771106452283633⟩ := by
  change logI (67870556160 / 67689185280 : ℚ) = _
  have hp := rationalPoint 138083 137714 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (67870556160 / 67689185280 : ℚ) = 138083/137714 by norm_num,
    logI, hp]
  rfl

theorem w0311_exact : logarithmicWidth 67689185280 68051927040 =
    ⟨6461254308297590127996,6461254308297590128061⟩ := by
  change logI (68051927040 / 67689185280 : ℚ) = _
  have hp := rationalPoint 69226 68857 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68051927040 / 67689185280 : ℚ) = 69226/68857 by norm_num,
    logI, hp]
  rfl

theorem w0312_exact : logarithmicWidth 67870556160 68051927040 =
    ⟨3226310537191137844426,3226310537191137844493⟩ := by
  change logI (68051927040 / 67870556160 : ℚ) = _
  have hp := rationalPoint 138452 138083 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68051927040 / 67870556160 : ℚ) = 138452/138083 by norm_num,
    logI, hp]
  rfl

theorem w0313_exact : logarithmicWidth 67877928960 68122214400 =
    ⟨4342985030530673563022,4342985030530673563089⟩ := by
  change logI (68122214400 / 67877928960 : ℚ) = _
  have hp := rationalPoint 138595 138098 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68122214400 / 67877928960 : ℚ) = 138595/138098 by norm_num,
    logI, hp]
  rfl

theorem w0314_exact : logarithmicWidth 67877928960 68366499840 =
    ⟨8670424009730313896344,8670424009730313896409⟩ := by
  change logI (68366499840 / 67877928960 : ℚ) = _
  have hp := rationalPoint 69546 69049 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68366499840 / 67877928960 : ℚ) = 69546/69049 by norm_num,
    logI, hp]
  rfl

theorem w0315_exact : logarithmicWidth 68051927040 68233297920 =
    ⟨3217723260422345450868,3217723260422345450933⟩ := by
  change logI (68233297920 / 68051927040 : ℚ) = _
  have hp := rationalPoint 138821 138452 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68233297920 / 68051927040 : ℚ) = 138821/138452 by norm_num,
    logI, hp]
  rfl

theorem w0316_exact : logarithmicWidth 68051927040 68414668800 =
    ⟨6426904835232001620744,6426904835232001620811⟩ := by
  change logI (68414668800 / 68051927040 : ℚ) = _
  have hp := rationalPoint 69595 69226 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68414668800 / 68051927040 : ℚ) = 69595/69226 by norm_num,
    logI, hp]
  rfl

theorem w0317_exact : logarithmicWidth 68051927040 68777410560 =
    ⟨12819823485889869317808,12819823485889869317875⟩ := by
  change logI (68777410560 / 68051927040 : ℚ) = _
  have hp := rationalPoint 34982 34613 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68777410560 / 68051927040 : ℚ) = 34982/34613 by norm_num,
    logI, hp]
  rfl

theorem w0318_exact : logarithmicWidth 68122214400 68366499840 =
    ⟨4327438979199640333318,4327438979199640333383⟩ := by
  change logI (68366499840 / 68122214400 : ℚ) = _
  have hp := rationalPoint 139092 138595 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68366499840 / 68122214400 : ℚ) = 139092/138595 by norm_num,
    logI, hp]
  rfl

theorem w0319_exact : logarithmicWidth 68233297920 68414668800 =
    ⟨3209181574809656169874,3209181574809656169939⟩ := by
  change logI (68414668800 / 68233297920 : ℚ) = _
  have hp := rationalPoint 139190 138821 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68414668800 / 68233297920 : ℚ) = 139190/138821 by norm_num,
    logI, hp]
  rfl

theorem w0320_exact : logarithmicWidth 68366499840 68610785280 =
    ⟨4312003827602334236970,4312003827602334237037⟩ := by
  change logI (68610785280 / 68366499840 : ℚ) = _
  have hp := rationalPoint 139589 139092 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68610785280 / 68366499840 : ℚ) = 139589/139092 by norm_num,
    logI, hp]
  rfl

theorem w0321_exact : logarithmicWidth 68366499840 68855070720 =
    ⟨8608682220881427677874,8608682220881427677941⟩ := by
  change logI (68855070720 / 68366499840 : ℚ) = _
  have hp := rationalPoint 70043 69546 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68855070720 / 68366499840 : ℚ) = 70043/69546 by norm_num,
    logI, hp]
  rfl

theorem w0322_exact : logarithmicWidth 68366499840 69343641600 =
    ⟨17156495761478223746668,17156495761478223746733⟩ := by
  change logI (69343641600 / 68366499840 : ℚ) = _
  have hp := rationalPoint 35270 34773 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69343641600 / 68366499840 : ℚ) = 35270/34773 by norm_num,
    logI, hp]
  rfl

theorem w0323_exact : logarithmicWidth 68414668800 68596039680 =
    ⟨3200685118238564126360,3200685118238564126425⟩ := by
  change logI (68596039680 / 68414668800 : ℚ) = _
  have hp := rationalPoint 139559 139190 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68596039680 / 68414668800 : ℚ) = 139559/139190 by norm_num,
    logI, hp]
  rfl

theorem w0324_exact : logarithmicWidth 68414668800 68777410560 =
    ⟨6392918650657867697056,6392918650657867697121⟩ := by
  change logI (68777410560 / 68414668800 : ℚ) = _
  have hp := rationalPoint 69964 69595 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68777410560 / 68414668800 : ℚ) = 69964/69595 by norm_num,
    logI, hp]
  rfl

theorem w0325_exact : logarithmicWidth 68596039680 68777410560 =
    ⟨3192233532419303570694,3192233532419303570761⟩ := by
  change logI (68777410560 / 68596039680 : ℚ) = _
  have hp := rationalPoint 139928 139559 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68777410560 / 68596039680 : ℚ) = 139928/139559 by norm_num,
    logI, hp]
  rfl

theorem w0326_exact : logarithmicWidth 68610785280 68855070720 =
    ⟨4296678393279093440902,4296678393279093440969⟩ := by
  change logI (68855070720 / 68610785280 : ℚ) = _
  have hp := rationalPoint 140086 139589 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68855070720 / 68610785280 : ℚ) = 140086/139589 by norm_num,
    logI, hp]
  rfl

theorem w0327_exact : logarithmicWidth 68777410560 68958781440 =
    ⟨3183826462836484563138,3183826462836484563205⟩ := by
  change logI (68958781440 / 68777410560 : ℚ) = _
  have hp := rationalPoint 140297 139928 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (68958781440 / 68777410560 : ℚ) = 140297/139928 by norm_num,
    logI, hp]
  rfl

theorem w0328_exact : logarithmicWidth 68777410560 69140152320 =
    ⟨6359290021536006970376,6359290021536006970441⟩ := by
  change logI (69140152320 / 68777410560 : ℚ) = _
  have hp := rationalPoint 70333 69964 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69140152320 / 68777410560 : ℚ) = 70333/69964 by norm_num,
    logI, hp]
  rfl

theorem w0329_exact : logarithmicWidth 68777410560 69502894080 =
    ⟨12685303356362726024316,12685303356362726024381⟩ := by
  change logI (69502894080 / 68777410560 : ℚ) = _
  have hp := rationalPoint 35351 34982 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69502894080 / 68777410560 : ℚ) = 35351/34982 by norm_num,
    logI, hp]
  rfl

theorem w0330_exact : logarithmicWidth 68855070720 69099356160 =
    ⟨4281461510521248781076,4281461510521248781141⟩ := by
  change logI (69099356160 / 68855070720 : ℚ) = _
  have hp := rationalPoint 140583 140086 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69099356160 / 68855070720 : ℚ) = 140583/140086 by norm_num,
    logI, hp]
  rfl

theorem w0331_exact : logarithmicWidth 68855070720 69343641600 =
    ⟨8547813540596796068788,8547813540596796068855⟩ := by
  change logI (69343641600 / 68855070720 : ℚ) = _
  have hp := rationalPoint 70540 70043 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69343641600 / 68855070720 : ℚ) = 70540/70043 by norm_num,
    logI, hp]
  rfl

theorem w0332_exact : logarithmicWidth 68958781440 69140152320 =
    ⟨3175463558699522407232,3175463558699522407299⟩ := by
  change logI (69140152320 / 68958781440 : ℚ) = _
  have hp := rationalPoint 140666 140297 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69140152320 / 68958781440 : ℚ) = 140666/140297 by norm_num,
    logI, hp]
  rfl

theorem w0333_exact : logarithmicWidth 69048729600 73460613120 =
    ⟨74877123936117164499154,74877123936117164499219⟩ := by
  change logI (73460613120 / 69048729600 : ℚ) = _
  have hp := rationalPoint 9341 8780 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73460613120 / 69048729600 : ℚ) = 9341/8780 by norm_num,
    logI, hp]
  rfl

theorem w0334_exact : logarithmicWidth 69048729600 77872496640 =
    ⟨145385841335221750753352,145385841335221750753419⟩ := by
  change logI (77872496640 / 69048729600 : ℚ) = _
  have hp := rationalPoint 4951 4390 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (77872496640 / 69048729600 : ℚ) = 4951/4390 by norm_num,
    logI, hp]
  rfl

theorem w0335_exact : logarithmicWidth 69048729600 86696263680 =
    ⟨275149469378656318344484,275149469378656318344551⟩ := by
  change logI (86696263680 / 69048729600 : ℚ) = _
  have hp := rationalPoint 2756 2195 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (86696263680 / 69048729600 : ℚ) = 2756/2195 by norm_num,
    logI, hp]
  rfl

theorem w0336_exact : logarithmicWidth 69099356160 69343641600 =
    ⟨4266352030075547287710,4266352030075547287777⟩ := by
  change logI (69343641600 / 69099356160 : ℚ) = _
  have hp := rationalPoint 141080 140583 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69343641600 / 69099356160 : ℚ) = 141080/140583 by norm_num,
    logI, hp]
  rfl

theorem w0337_exact : logarithmicWidth 69140152320 69321523200 =
    ⟨3167144472893846275876,3167144472893846275943⟩ := by
  change logI (69321523200 / 69140152320 : ℚ) = _
  have hp := rationalPoint 141035 140666 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69321523200 / 69140152320 : ℚ) = 141035/140666 by norm_num,
    logI, hp]
  rfl

theorem w0338_exact : logarithmicWidth 69140152320 69502894080 =
    ⟨6326013334826719053932,6326013334826719053999⟩ := by
  change logI (69502894080 / 69140152320 : ℚ) = _
  have hp := rationalPoint 70702 70333 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69502894080 / 69140152320 : ℚ) = 70702/70333 by norm_num,
    logI, hp]
  rfl

theorem w0339_exact : logarithmicWidth 69321523200 69502894080 =
    ⟨3158868861932872778054,3158868861932872778121⟩ := by
  change logI (69502894080 / 69321523200 : ℚ) = _
  have hp := rationalPoint 141404 141035 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69502894080 / 69321523200 : ℚ) = 141404/141035 by norm_num,
    logI, hp]
  rfl

theorem w0340_exact : logarithmicWidth 69343641600 69587927040 =
    ⟨4251348818854812354028,4251348818854812354093⟩ := by
  change logI (69587927040 / 69343641600 : ℚ) = _
  have hp := rationalPoint 141577 141080 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69587927040 / 69343641600 : ℚ) = 141577/141080 by norm_num,
    logI, hp]
  rfl

theorem w0341_exact : logarithmicWidth 69343641600 69832212480 =
    ⟨8487799578509499915500,8487799578509499915567⟩ := by
  change logI (69832212480 / 69343641600 : ℚ) = _
  have hp := rationalPoint 71037 70540 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69832212480 / 69343641600 : ℚ) = 71037/70540 by norm_num,
    logI, hp]
  rfl

theorem w0342_exact : logarithmicWidth 69343641600 70320783360 =
    ⟨16916422035640622012832,16916422035640622012897⟩ := by
  change logI (70320783360 / 69343641600 : ℚ) = _
  have hp := rationalPoint 35767 35270 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70320783360 / 69343641600 : ℚ) = 35767/35270 by norm_num,
    logI, hp]
  rfl

theorem w0343_exact : logarithmicWidth 69343641600 71297925120 =
    ⟨33599396514876384287284,33599396514876384287349⟩ := by
  change logI (71297925120 / 69343641600 : ℚ) = _
  have hp := rationalPoint 18132 17635 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71297925120 / 69343641600 : ℚ) = 18132/17635 by norm_num,
    logI, hp]
  rfl

theorem w0344_exact : logarithmicWidth 69502894080 69684264960 =
    ⟨3150636385910730511306,3150636385910730511371⟩ := by
  change logI (69684264960 / 69502894080 : ℚ) = _
  have hp := rationalPoint 141773 141404 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69684264960 / 69502894080 : ℚ) = 141773/141404 by norm_num,
    logI, hp]
  rfl

theorem w0345_exact : logarithmicWidth 69502894080 69865635840 =
    ⟨6293083094366452446612,6293083094366452446677⟩ := by
  change logI (69865635840 / 69502894080 : ℚ) = _
  have hp := rationalPoint 71071 70702 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69865635840 / 69502894080 : ℚ) = 71071/70702 by norm_num,
    logI, hp]
  rfl

theorem w0346_exact : logarithmicWidth 69502894080 70228377600 =
    ⟨12553577012207972352180,12553577012207972352247⟩ := by
  change logI (70228377600 / 69502894080 : ℚ) = _
  have hp := rationalPoint 35720 35351 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70228377600 / 69502894080 : ℚ) = 35720/35351 by norm_num,
    logI, hp]
  rfl

theorem w0347_exact : logarithmicWidth 69587927040 69832212480 =
    ⟨4236450759654687561468,4236450759654687561533⟩ := by
  change logI (69832212480 / 69587927040 : ℚ) = _
  have hp := rationalPoint 142074 141577 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69832212480 / 69587927040 : ℚ) = 142074/141577 by norm_num,
    logI, hp]
  rfl

theorem w0348_exact : logarithmicWidth 69684264960 69865635840 =
    ⟨3142446708455721935302,3142446708455721935367⟩ := by
  change logI (69865635840 / 69684264960 : ℚ) = _
  have hp := rationalPoint 142142 141773 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (69865635840 / 69684264960 : ℚ) = 142142/141773 by norm_num,
    logI, hp]
  rfl

theorem w0349_exact : logarithmicWidth 69832212480 70076497920 =
    ⟨4221656750876315448346,4221656750876315448413⟩ := by
  change logI (70076497920 / 69832212480 : ℚ) = _
  have hp := rationalPoint 142571 142074 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70076497920 / 69832212480 : ℚ) = 142571/142074 by norm_num,
    logI, hp]
  rfl

theorem w0350_exact : logarithmicWidth 69832212480 70320783360 =
    ⟨8428622457131122097326,8428622457131122097391⟩ := by
  change logI (70320783360 / 69832212480 : ℚ) = _
  have hp := rationalPoint 71534 71037 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70320783360 / 69832212480 : ℚ) = 71534/71037 by norm_num,
    logI, hp]
  rfl

theorem w0351_exact : logarithmicWidth 69865635840 70047006720 =
    ⟨3134299496684509185194,3134299496684509185259⟩ := by
  change logI (70047006720 / 69865635840 : ℚ) = _
  have hp := rationalPoint 142511 142142 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70047006720 / 69865635840 : ℚ) = 142511/142142 by norm_num,
    logI, hp]
  rfl

theorem w0352_exact : logarithmicWidth 69865635840 70228377600 =
    ⟨6260493917841519905560,6260493917841519905627⟩ := by
  change logI (70228377600 / 69865635840 : ℚ) = _
  have hp := rationalPoint 71440 71071 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70228377600 / 69865635840 : ℚ) = 71440/71071 by norm_num,
    logI, hp]
  rfl

theorem w0353_exact : logarithmicWidth 70047006720 70228377600 =
    ⟨3126194421157010720364,3126194421157010720429⟩ := by
  change logI (70228377600 / 70047006720 : ℚ) = _
  have hp := rationalPoint 142880 142511 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70228377600 / 70047006720 : ℚ) = 142880/142511 by norm_num,
    logI, hp]
  rfl

theorem w0354_exact : logarithmicWidth 70076497920 70320783360 =
    ⟨4206965706254806648978,4206965706254806649043⟩ := by
  change logI (70320783360 / 70076497920 : ℚ) = _
  have hp := rationalPoint 143068 142571 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70320783360 / 70076497920 : ℚ) = 143068/142571 by norm_num,
    logI, hp]
  rfl

theorem w0355_exact : logarithmicWidth 70228377600 70409748480 =
    ⟨3118131155831995974466,3118131155831995974533⟩ := by
  change logI (70409748480 / 70228377600 : ℚ) = _
  have hp := rationalPoint 143249 142880 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70409748480 / 70228377600 : ℚ) = 143249/142880 by norm_num,
    logI, hp]
  rfl

theorem w0356_exact : logarithmicWidth 70228377600 70591119360 =
    ⟨6228240533855361411386,6228240533855361411453⟩ := by
  change logI (70591119360 / 70228377600 : ℚ) = _
  have hp := rationalPoint 71809 71440 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70591119360 / 70228377600 : ℚ) = 71809/71440 by norm_num,
    logI, hp]
  rfl

theorem w0357_exact : logarithmicWidth 70228377600 70953861120 =
    ⟨12424558312941359754514,12424558312941359754579⟩ := by
  change logI (70953861120 / 70228377600 : ℚ) = _
  have hp := rationalPoint 36089 35720 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70953861120 / 70228377600 : ℚ) = 36089/35720 by norm_num,
    logI, hp]
  rfl

theorem w0358_exact : logarithmicWidth 70320783360 70565068800 =
    ⟨4192376554593358841208,4192376554593358841275⟩ := by
  change logI (70565068800 / 70320783360 : ℚ) = _
  have hp := rationalPoint 143565 143068 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70565068800 / 70320783360 : ℚ) = 143565/143068 by norm_num,
    logI, hp]
  rfl

theorem w0359_exact : logarithmicWidth 70320783360 70809354240 =
    ⟨8370264794096247667672,8370264794096247667739⟩ := by
  change logI (70809354240 / 70320783360 : ℚ) = _
  have hp := rationalPoint 72031 71534 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70809354240 / 70320783360 : ℚ) = 72031/71534 by norm_num,
    logI, hp]
  rfl

theorem w0360_exact : logarithmicWidth 70320783360 71297925120 =
    ⟨16682974479235762274450,16682974479235762274515⟩ := by
  change logI (71297925120 / 70320783360 : ℚ) = _
  have hp := rationalPoint 36264 35767 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71297925120 / 70320783360 : ℚ) = 36264/35767 by norm_num,
    logI, hp]
  rfl

theorem w0361_exact : logarithmicWidth 70409748480 70591119360 =
    ⟨3110109378023365436916,3110109378023365436983⟩ := by
  change logI (70591119360 / 70409748480 : ℚ) = _
  have hp := rationalPoint 143618 143249 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70591119360 / 70409748480 : ℚ) = 143618/143249 by norm_num,
    logI, hp]
  rfl

theorem w0362_exact : logarithmicWidth 70565068800 70809354240 =
    ⟨4177888239502888826460,4177888239502888826527⟩ := by
  change logI (70809354240 / 70565068800 : ℚ) = _
  have hp := rationalPoint 144062 143565 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70809354240 / 70565068800 : ℚ) = 144062/143565 by norm_num,
    logI, hp]
  rfl

theorem w0363_exact : logarithmicWidth 70591119360 70772490240 =
    ⟨3102128768357103853906,3102128768357103853973⟩ := by
  change logI (70772490240 / 70591119360 : ℚ) = _
  have hp := rationalPoint 143987 143618 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70772490240 / 70591119360 : ℚ) = 143987/143618 by norm_num,
    logI, hp]
  rfl

theorem w0364_exact : logarithmicWidth 70591119360 70953861120 =
    ⟨6196317779085998343120,6196317779085998343187⟩ := by
  change logI (70953861120 / 70591119360 : ℚ) = _
  have hp := rationalPoint 72178 71809 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70953861120 / 70591119360 : ℚ) = 72178/71809 by norm_num,
    logI, hp]
  rfl

theorem w0365_exact : logarithmicWidth 70772490240 70953861120 =
    ⟨3094189010728894489212,3094189010728894489277⟩ := by
  change logI (70953861120 / 70772490240 : ℚ) = _
  have hp := rationalPoint 144356 143987 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (70953861120 / 70772490240 : ℚ) = 144356/143987 by norm_num,
    logI, hp]
  rfl

theorem w0366_exact : logarithmicWidth 70809354240 71053639680 =
    ⟨4163499719147044832020,4163499719147044832085⟩ := by
  change logI (71053639680 / 70809354240 : ℚ) = _
  have hp := rationalPoint 144559 144062 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71053639680 / 70809354240 : ℚ) = 144559/144062 by norm_num,
    logI, hp]
  rfl

theorem w0367_exact : logarithmicWidth 70809354240 71297925120 =
    ⟨8312709685139514606774,8312709685139514606839⟩ := by
  change logI (71297925120 / 70809354240 : ℚ) = _
  have hp := rationalPoint 72528 72031 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71297925120 / 70809354240 : ℚ) = 72528/72031 by norm_num,
    logI, hp]
  rfl

theorem w0368_exact : logarithmicWidth 70953861120 71135232000 =
    ⟨3086289792262382631312,3086289792262382631379⟩ := by
  change logI (71135232000 / 70953861120 : ℚ) = _
  have hp := rationalPoint 144725 144356 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71135232000 / 70953861120 : ℚ) = 144725/144356 by norm_num,
    logI, hp]
  rfl

theorem w0369_exact : logarithmicWidth 70953861120 71316602880 =
    ⟨6164720595530459405308,6164720595530459405373⟩ := by
  change logI (71316602880 / 70953861120 : ℚ) = _
  have hp := rationalPoint 72547 72178 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71316602880 / 70953861120 : ℚ) = 72547/72178 by norm_num,
    logI, hp]
  rfl

theorem w0370_exact : logarithmicWidth 70953861120 71679344640 =
    ⟨12298164623363548927558,12298164623363548927623⟩ := by
  change logI (71679344640 / 70953861120 : ℚ) = _
  have hp := rationalPoint 36458 36089 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71679344640 / 70953861120 : ℚ) = 36458/36089 by norm_num,
    logI, hp]
  rfl

theorem w0371_exact : logarithmicWidth 71053639680 71297925120 =
    ⟨4149209965992469774748,4149209965992469774813⟩ := by
  change logI (71297925120 / 71053639680 : ℚ) = _
  have hp := rationalPoint 145056 144559 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71297925120 / 71053639680 : ℚ) = 145056/144559 by norm_num,
    logI, hp]
  rfl

theorem w0372_exact : logarithmicWidth 71135232000 71316602880 =
    ⟨3078430803268076773992,3078430803268076774057⟩ := by
  change logI (71316602880 / 71135232000 : ℚ) = _
  have hp := rationalPoint 145094 144725 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71316602880 / 71135232000 : ℚ) = 145094/144725 by norm_num,
    logI, hp]
  rfl

theorem w0373_exact : logarithmicWidth 71297925120 71542210560 =
    ⟨4135017966564189762358,4135017966564189762425⟩ := by
  change logI (71542210560 / 71297925120 : ℚ) = _
  have hp := rationalPoint 145553 145056 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71542210560 / 71297925120 : ℚ) = 145553/145056 by norm_num,
    logI, hp]
  rfl

theorem w0374_exact : logarithmicWidth 71297925120 71786496000 =
    ⟨8255940687770195299320,8255940687770195299387⟩ := by
  change logI (71786496000 / 71297925120 : ℚ) = _
  have hp := rationalPoint 73025 72528 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71786496000 / 71297925120 : ℚ) = 73025/72528 by norm_num,
    logI, hp]
  rfl

theorem w0375_exact : logarithmicWidth 71297925120 72275066880 =
    ⟨16455882493381384482300,16455882493381384482365⟩ := by
  change logI (72275066880 / 71297925120 : ℚ) = _
  have hp := rationalPoint 36761 36264 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72275066880 / 71297925120 : ℚ) = 36761/36264 by norm_num,
    logI, hp]
  rfl

theorem w0376_exact : logarithmicWidth 71297925120 73252208640 =
    ⟨32690772509172162202306,32690772509172162202371⟩ := by
  change logI (73252208640 / 71297925120 : ℚ) = _
  have hp := rationalPoint 18629 18132 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73252208640 / 71297925120 : ℚ) = 18629/18132 by norm_num,
    logI, hp]
  rfl

theorem w0377_exact : logarithmicWidth 71297925120 75206492160 =
    ⟨64520773382278367397824,64520773382278367397891⟩ := by
  change logI (75206492160 / 71297925120 : ℚ) = _
  have hp := rationalPoint 9563 9066 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75206492160 / 71297925120 : ℚ) = 9563/9066 by norm_num,
    logI, hp]
  rfl

theorem w0378_exact : logarithmicWidth 71297925120 79115059200 =
    ⟨125771821261425227794026,125771821261425227794091⟩ := by
  change logI (79115059200 / 71297925120 : ℚ) = _
  have hp := rationalPoint 5030 4533 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (79115059200 / 71297925120 : ℚ) = 5030/4533 by norm_num,
    logI, hp]
  rfl

theorem w0379_exact : logarithmicWidth 71316602880 71497973760 =
    ⟨3070611737202876132794,3070611737202876132859⟩ := by
  change logI (71497973760 / 71316602880 : ℚ) = _
  have hp := rationalPoint 145463 145094 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71497973760 / 71316602880 : ℚ) = 145463/145094 by norm_num,
    logI, hp]
  rfl

theorem w0380_exact : logarithmicWidth 71316602880 71679344640 =
    ⟨6133444027833089522244,6133444027833089522311⟩ := by
  change logI (71679344640 / 71316602880 : ℚ) = _
  have hp := rationalPoint 72916 72547 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71679344640 / 71316602880 : ℚ) = 72916/72547 by norm_num,
    logI, hp]
  rfl

theorem w0381_exact : logarithmicWidth 71497973760 71679344640 =
    ⟨3062832290630213389448,3062832290630213389513⟩ := by
  change logI (71679344640 / 71497973760 : ℚ) = _
  have hp := rationalPoint 145832 145463 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71679344640 / 71497973760 : ℚ) = 145832/145463 by norm_num,
    logI, hp]
  rfl

theorem w0382_exact : logarithmicWidth 71542210560 71786496000 =
    ⟨4120922721206005536960,4120922721206005537025⟩ := by
  change logI (71786496000 / 71542210560 : ℚ) = _
  have hp := rationalPoint 146050 145553 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71786496000 / 71542210560 : ℚ) = 146050/145553 by norm_num,
    logI, hp]
  rfl

theorem w0383_exact : logarithmicWidth 71679344640 71860715520 =
    ⟨3055092163180801780968,3055092163180801781033⟩ := by
  change logI (71860715520 / 71679344640 : ℚ) = _
  have hp := rationalPoint 146201 145832 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (71860715520 / 71679344640 : ℚ) = 146201/145832 by norm_num,
    logI, hp]
  rfl

theorem w0384_exact : logarithmicWidth 71679344640 72042086400 =
    ⟨6102483220694777650596,6102483220694777650661⟩ := by
  change logI (72042086400 / 71679344640 : ℚ) = _
  have hp := rationalPoint 73285 72916 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72042086400 / 71679344640 : ℚ) = 73285/72916 by norm_num,
    logI, hp]
  rfl

theorem w0385_exact : logarithmicWidth 71679344640 72404828160 =
    ⟨12174316637055036209694,12174316637055036209761⟩ := by
  change logI (72404828160 / 71679344640 : ℚ) = _
  have hp := rationalPoint 36827 36458 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72404828160 / 71679344640 : ℚ) = 36827/36458 by norm_num,
    logI, hp]
  rfl

theorem w0386_exact : logarithmicWidth 71786496000 72030781440 =
    ⟨4106923243845767889192,4106923243845767889259⟩ := by
  change logI (72030781440 / 71786496000 : ℚ) = _
  have hp := rationalPoint 146547 146050 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72030781440 / 71786496000 : ℚ) = 146547/146050 by norm_num,
    logI, hp]
  rfl

theorem w0387_exact : logarithmicWidth 71786496000 72275066880 =
    ⟨8199941805611189182974,8199941805611189183041⟩ := by
  change logI (72275066880 / 71786496000 : ℚ) = _
  have hp := rationalPoint 73522 73025 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72275066880 / 71786496000 : ℚ) = 73522/73025 by norm_num,
    logI, hp]
  rfl

theorem w0388_exact : logarithmicWidth 71860715520 72042086400 =
    ⟨3047391057513975869626,3047391057513975869691⟩ := by
  change logI (72042086400 / 71860715520 : ℚ) = _
  have hp := rationalPoint 146570 146201 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72042086400 / 71860715520 : ℚ) = 146570/146201 by norm_num,
    logI, hp]
  rfl

theorem w0389_exact : logarithmicWidth 72030781440 72275066880 =
    ⟨4093018561765421293778,4093018561765421293845⟩ := by
  change logI (72275066880 / 72030781440 : ℚ) = _
  have hp := rationalPoint 147044 146547 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72275066880 / 72030781440 : ℚ) = 147044/146547 by norm_num,
    logI, hp]
  rfl

theorem w0390_exact : logarithmicWidth 72042086400 72223457280 =
    ⟨3039728679279615544454,3039728679279615544519⟩ := by
  change logI (72223457280 / 72042086400 : ℚ) = _
  have hp := rationalPoint 146939 146570 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72223457280 / 72042086400 : ℚ) = 146939/146570 by norm_num,
    logI, hp]
  rfl

theorem w0391_exact : logarithmicWidth 72042086400 72404828160 =
    ⟨6071833416360258559096,6071833416360258559161⟩ := by
  change logI (72404828160 / 72042086400 : ℚ) = _
  have hp := rationalPoint 73654 73285 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72404828160 / 72042086400 : ℚ) = 73654/73285 by norm_num,
    logI, hp]
  rfl

theorem w0392_exact : logarithmicWidth 72223457280 72404828160 =
    ⟨3032104737080643014638,3032104737080643014705⟩ := by
  change logI (72404828160 / 72223457280 : ℚ) = _
  have hp := rationalPoint 147308 146939 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72404828160 / 72223457280 : ℚ) = 147308/146939 by norm_num,
    logI, hp]
  rfl

theorem w0393_exact : logarithmicWidth 72275066880 72519352320 =
    ⟨4079207715375703141780,4079207715375703141847⟩ := by
  change logI (72519352320 / 72275066880 : ℚ) = _
  have hp := rationalPoint 147541 147044 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72519352320 / 72275066880 : ℚ) = 147541/147044 by norm_num,
    logI, hp]
  rfl

theorem w0394_exact : logarithmicWidth 72275066880 72763637760 =
    ⟨8144697473371092116672,8144697473371092116737⟩ := by
  change logI (72763637760 / 72275066880 : ℚ) = _
  have hp := rationalPoint 74019 73522 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72763637760 / 72275066880 : ℚ) = 74019/73522 by norm_num,
    logI, hp]
  rfl

theorem w0395_exact : logarithmicWidth 72275066880 73252208640 =
    ⟨16234890015790777720002,16234890015790777720067⟩ := by
  change logI (73252208640 / 72275066880 : ℚ) = _
  have hp := rationalPoint 37258 36761 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73252208640 / 72275066880 : ℚ) = 37258/36761 by norm_num,
    logI, hp]
  rfl

theorem w0396_exact : logarithmicWidth 72404828160 72586199040 =
    ⟨3024518942436082760112,3024518942436082760177⟩ := by
  change logI (72586199040 / 72404828160 : ℚ) = _
  have hp := rationalPoint 147677 147308 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72586199040 / 72404828160 : ℚ) = 147677/147308 by norm_num,
    logI, hp]
  rfl

theorem w0397_exact : logarithmicWidth 72404828160 72767569920 =
    ⟨6041489952180757365038,6041489952180757365105⟩ := by
  change logI (72767569920 / 72404828160 : ℚ) = _
  have hp := rationalPoint 74023 73654 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72767569920 / 72404828160 : ℚ) = 74023/73654 by norm_num,
    logI, hp]
  rfl

theorem w0398_exact : logarithmicWidth 72404828160 73130311680 =
    ⟨12052938210430111632796,12052938210430111632863⟩ := by
  change logI (73130311680 / 72404828160 : ℚ) = _
  have hp := rationalPoint 37196 36827 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73130311680 / 72404828160 : ℚ) = 37196/36827 by norm_num,
    logI, hp]
  rfl

theorem w0399_exact : logarithmicWidth 72519352320 72763637760 =
    ⟨4065489757995388974886,4065489757995388974953⟩ := by
  change logI (72763637760 / 72519352320 : ℚ) = _
  have hp := rationalPoint 148038 147541 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72763637760 / 72519352320 : ℚ) = 148038/147541 by norm_num,
    logI, hp]
  rfl

theorem w0400_exact : logarithmicWidth 72586199040 72767569920 =
    ⟨3016971009744674604922,3016971009744674604989⟩ := by
  change logI (72767569920 / 72586199040 : ℚ) = _
  have hp := rationalPoint 148046 147677 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72767569920 / 72586199040 : ℚ) = 148046/147677 by norm_num,
    logI, hp]
  rfl

theorem w0401_exact : logarithmicWidth 72763637760 73007923200 =
    ⟨4051863755634977065640,4051863755634977065707⟩ := by
  change logI (73007923200 / 72763637760 : ℚ) = _
  have hp := rationalPoint 148535 148038 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73007923200 / 72763637760 : ℚ) = 148535/148038 by norm_num,
    logI, hp]
  rfl

theorem w0402_exact : logarithmicWidth 72763637760 73252208640 =
    ⟨8090192542419685603322,8090192542419685603389⟩ := by
  change logI (73252208640 / 72763637760 : ℚ) = _
  have hp := rationalPoint 74516 74019 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73252208640 / 72763637760 : ℚ) = 74516/74019 by norm_num,
    logI, hp]
  rfl

theorem w0403_exact : logarithmicWidth 72767569920 72948940800 =
    ⟨3009460656249030274946,3009460656249030275013⟩ := by
  change logI (72948940800 / 72767569920 : ℚ) = _
  have hp := rationalPoint 148415 148046 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (72948940800 / 72767569920 : ℚ) = 148415/148046 by norm_num,
    logI, hp]
  rfl

theorem w0404_exact : logarithmicWidth 72767569920 73130311680 =
    ⟨6011448258249354267752,6011448258249354267817⟩ := by
  change logI (73130311680 / 72767569920 : ℚ) = _
  have hp := rationalPoint 74392 74023 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73130311680 / 72767569920 : ℚ) = 74392/74023 by norm_num,
    logI, hp]
  rfl

theorem w0405_exact : logarithmicWidth 72948940800 73130311680 =
    ⟨3001987602000323992802,3001987602000323992869⟩ := by
  change logI (73130311680 / 72948940800 : ℚ) = _
  have hp := rationalPoint 148784 148415 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73130311680 / 72948940800 : ℚ) = 148784/148415 by norm_num,
    logI, hp]
  rfl

theorem w0406_exact : logarithmicWidth 73007923200 73252208640 =
    ⟨4038328786784708537678,4038328786784708537743⟩ := by
  change logI (73252208640 / 73007923200 : ℚ) = _
  have hp := rationalPoint 149032 148535 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73252208640 / 73007923200 : ℚ) = 149032/148535 by norm_num,
    logI, hp]
  rfl

theorem w0407_exact : logarithmicWidth 73130311680 73311682560 =
    ⟨2994551569823507850234,2994551569823507850299⟩ := by
  change logI (73311682560 / 73130311680 : ℚ) = _
  have hp := rationalPoint 149153 148784 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73311682560 / 73130311680 : ℚ) = 149153/148784 by norm_num,
    logI, hp]
  rfl

theorem w0408_exact : logarithmicWidth 73130311680 73493053440 =
    ⟨5981703855106550731312,5981703855106550731377⟩ := by
  change logI (73493053440 / 73130311680 : ℚ) = _
  have hp := rationalPoint 74761 74392 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73493053440 / 73130311680 : ℚ) = 74761/74392 by norm_num,
    logI, hp]
  rfl

theorem w0409_exact : logarithmicWidth 73130311680 73855795200 =
    ⟨11933956206620168311980,11933956206620168312045⟩ := by
  change logI (73855795200 / 73130311680 : ℚ) = _
  have hp := rationalPoint 37565 37196 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73855795200 / 73130311680 : ℚ) = 37565/37196 by norm_num,
    logI, hp]
  rfl

theorem w0410_exact : logarithmicWidth 73252208640 73496494080 =
    ⟨4024883942206821985042,4024883942206821985107⟩ := by
  change logI (73496494080 / 73252208640 : ℚ) = _
  have hp := rationalPoint 149529 149032 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73496494080 / 73252208640 : ℚ) = 149529/149032 by norm_num,
    logI, hp]
  rfl

theorem w0411_exact : logarithmicWidth 73252208640 73740779520 =
    ⟨8036412266938766216700,8036412266938766216767⟩ := by
  change logI (73740779520 / 73252208640 : ℚ) = _
  have hp := rationalPoint 75013 74516 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73740779520 / 73252208640 : ℚ) = 75013/74516 by norm_num,
    logI, hp]
  rfl

theorem w0412_exact : logarithmicWidth 73252208640 74229350400 =
    ⟨16019754557560485272516,16019754557560485272581⟩ := by
  change logI (74229350400 / 73252208640 : ℚ) = _
  have hp := rationalPoint 37755 37258 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (74229350400 / 73252208640 : ℚ) = 37755/37258 by norm_num,
    logI, hp]
  rfl

theorem w0413_exact : logarithmicWidth 73252208640 75206492160 =
    ⟨31830000873106205195516,31830000873106205195583⟩ := by
  change logI (75206492160 / 73252208640 : ℚ) = _
  have hp := rationalPoint 19126 18629 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75206492160 / 73252208640 : ℚ) = 19126/18629 by norm_num,
    logI, hp]
  rfl

theorem w0414_exact : logarithmicWidth 73311682560 73493053440 =
    ⟨2987152285283042881072,2987152285283042881139⟩ := by
  change logI (73493053440 / 73311682560 : ℚ) = _
  have hp := rationalPoint 149522 149153 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (73493053440 / 73311682560 : ℚ) = 149522/149153 by norm_num,
    logI, hp]
  rfl

theorem w0415_exact : logarithmicWidth 73460613120 75666554880 =
    ⟨35768324763376011838118,35768324763376011838183⟩ := by
  change logI (75666554880 / 73460613120 : ℚ) = _
  have hp := rationalPoint 19243 18682 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (75666554880 / 73460613120 : ℚ) = 19243/18682 by norm_num,
    logI, hp]
  rfl

#print axioms w0288_exact
#print axioms w0289_exact
#print axioms w0290_exact
#print axioms w0291_exact
#print axioms w0292_exact
#print axioms w0293_exact
#print axioms w0294_exact
#print axioms w0295_exact
#print axioms w0296_exact
#print axioms w0297_exact
#print axioms w0298_exact
#print axioms w0299_exact
#print axioms w0300_exact
#print axioms w0301_exact
#print axioms w0302_exact
#print axioms w0303_exact
#print axioms w0304_exact
#print axioms w0305_exact
#print axioms w0306_exact
#print axioms w0307_exact
#print axioms w0308_exact
#print axioms w0309_exact
#print axioms w0310_exact
#print axioms w0311_exact
#print axioms w0312_exact
#print axioms w0313_exact
#print axioms w0314_exact
#print axioms w0315_exact
#print axioms w0316_exact
#print axioms w0317_exact
#print axioms w0318_exact
#print axioms w0319_exact
#print axioms w0320_exact
#print axioms w0321_exact
#print axioms w0322_exact
#print axioms w0323_exact
#print axioms w0324_exact
#print axioms w0325_exact
#print axioms w0326_exact
#print axioms w0327_exact
#print axioms w0328_exact
#print axioms w0329_exact
#print axioms w0330_exact
#print axioms w0331_exact
#print axioms w0332_exact
#print axioms w0333_exact
#print axioms w0334_exact
#print axioms w0335_exact
#print axioms w0336_exact
#print axioms w0337_exact
#print axioms w0338_exact
#print axioms w0339_exact
#print axioms w0340_exact
#print axioms w0341_exact
#print axioms w0342_exact
#print axioms w0343_exact
#print axioms w0344_exact
#print axioms w0345_exact
#print axioms w0346_exact
#print axioms w0347_exact
#print axioms w0348_exact
#print axioms w0349_exact
#print axioms w0350_exact
#print axioms w0351_exact
#print axioms w0352_exact
#print axioms w0353_exact
#print axioms w0354_exact
#print axioms w0355_exact
#print axioms w0356_exact
#print axioms w0357_exact
#print axioms w0358_exact
#print axioms w0359_exact
#print axioms w0360_exact
#print axioms w0361_exact
#print axioms w0362_exact
#print axioms w0363_exact
#print axioms w0364_exact
#print axioms w0365_exact
#print axioms w0366_exact
#print axioms w0367_exact
#print axioms w0368_exact
#print axioms w0369_exact
#print axioms w0370_exact
#print axioms w0371_exact
#print axioms w0372_exact
#print axioms w0373_exact
#print axioms w0374_exact
#print axioms w0375_exact
#print axioms w0376_exact
#print axioms w0377_exact
#print axioms w0378_exact
#print axioms w0379_exact
#print axioms w0380_exact
#print axioms w0381_exact
#print axioms w0382_exact
#print axioms w0383_exact
#print axioms w0384_exact
#print axioms w0385_exact
#print axioms w0386_exact
#print axioms w0387_exact
#print axioms w0388_exact
#print axioms w0389_exact
#print axioms w0390_exact
#print axioms w0391_exact
#print axioms w0392_exact
#print axioms w0393_exact
#print axioms w0394_exact
#print axioms w0395_exact
#print axioms w0396_exact
#print axioms w0397_exact
#print axioms w0398_exact
#print axioms w0399_exact
#print axioms w0400_exact
#print axioms w0401_exact
#print axioms w0402_exact
#print axioms w0403_exact
#print axioms w0404_exact
#print axioms w0405_exact
#print axioms w0406_exact
#print axioms w0407_exact
#print axioms w0408_exact
#print axioms w0409_exact
#print axioms w0410_exact
#print axioms w0411_exact
#print axioms w0412_exact
#print axioms w0413_exact
#print axioms w0414_exact
#print axioms w0415_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths0288To0415
