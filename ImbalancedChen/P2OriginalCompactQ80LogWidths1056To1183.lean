import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 1056 through 1183.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1056To1183

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1056_exact : logarithmicWidth 101061427200 101152112640 =
    ⟨1084318857338404403116,1084318857338404403183⟩ := by
  change logI (101152112640 / 101061427200 : ℚ) = _
  have hp := rationalPoint 411589 411220 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101152112640 / 101061427200 : ℚ) = 411589/411220 by norm_num,
    logI, hp]
  rfl

theorem w1057_exact : logarithmicWidth 101061427200 101242798080 =
    ⟨2167666030700222269768,2167666030700222269835⟩ := by
  change logI (101242798080 / 101061427200 : ℚ) = _
  have hp := rationalPoint 205979 205610 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101242798080 / 101061427200 : ℚ) = 205979/205610 by norm_num,
    logI, hp]
  rfl

theorem w1058_exact : logarithmicWidth 101061427200 101424168960 =
    ⟨4331452280581923347050,4331452280581923347117⟩ := by
  change logI (101424168960 / 101061427200 : ℚ) = _
  have hp := rationalPoint 103174 102805 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101424168960 / 101061427200 : ℚ) = 103174/102805 by norm_num,
    logI, hp]
  rfl

theorem w1059_exact : logarithmicWidth 101100748800 101345034240 =
    ⟨2917552686678242237984,2917552686678242238051⟩ := by
  change logI (101345034240 / 101100748800 : ℚ) = _
  have hp := rationalPoint 206187 205690 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101345034240 / 101100748800 : ℚ) = 206187/205690 by norm_num,
    logI, hp]
  rfl

theorem w1060_exact : logarithmicWidth 101100748800 101589319680 =
    ⟨5828081266128103569552,5828081266128103569617⟩ := by
  change logI (101589319680 / 101100748800 : ℚ) = _
  have hp := rationalPoint 103342 102845 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101589319680 / 101100748800 : ℚ) = 103342/102845 by norm_num,
    logI, hp]
  rfl

theorem w1061_exact : logarithmicWidth 101152112640 101242798080 =
    ⟨1083347173361817866646,1083347173361817866713⟩ := by
  change logI (101242798080 / 101152112640 : ℚ) = _
  have hp := rationalPoint 411958 411589 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101242798080 / 101152112640 : ℚ) = 411958/411589 by norm_num,
    logI, hp]
  rfl

theorem w1062_exact : logarithmicWidth 101242798080 101333483520 =
    ⟨1082377229324496407712,1082377229324496407779⟩ := by
  change logI (101333483520 / 101242798080 : ℚ) = _
  have hp := rationalPoint 412327 411958 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101333483520 / 101242798080 : ℚ) = 412327/411958 by norm_num,
    logI, hp]
  rfl

theorem w1063_exact : logarithmicWidth 101242798080 101424168960 =
    ⟨2163786249881701077276,2163786249881701077343⟩ := by
  change logI (101424168960 / 101242798080 : ℚ) = _
  have hp := rationalPoint 206348 205979 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101424168960 / 101242798080 : ℚ) = 206348/205979 by norm_num,
    logI, hp]
  rfl

theorem w1064_exact : logarithmicWidth 101333483520 101424168960 =
    ⟨1081409020557204669558,1081409020557204669625⟩ := by
  change logI (101424168960 / 101333483520 : ℚ) = _
  have hp := rationalPoint 412696 412327 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101424168960 / 101333483520 : ℚ) = 412696/412327 by norm_num,
    logI, hp]
  rfl

theorem w1065_exact : logarithmicWidth 101345034240 101589319680 =
    ⟨2910528579449861331562,2910528579449861331629⟩ := by
  change logI (101589319680 / 101345034240 : ℚ) = _
  have hp := rationalPoint 206684 206187 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101589319680 / 101345034240 : ℚ) = 206684/206187 by norm_num,
    logI, hp]
  rfl

theorem w1066_exact : logarithmicWidth 101424168960 101514854400 =
    ⟨1080442542407399276968,1080442542407399277035⟩ := by
  change logI (101514854400 / 101424168960 : ℚ) = _
  have hp := rationalPoint 413065 412696 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101514854400 / 101424168960 : ℚ) = 413065/412696 by norm_num,
    logI, hp]
  rfl

theorem w1067_exact : logarithmicWidth 101424168960 101605539840 =
    ⟨2159920332646553589932,2159920332646553589997⟩ := by
  change logI (101605539840 / 101424168960 : ℚ) = _
  have hp := rationalPoint 206717 206348 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101605539840 / 101424168960 : ℚ) = 206717/206348 by norm_num,
    logI, hp]
  rfl

theorem w1068_exact : logarithmicWidth 101424168960 101786910720 =
    ⟨4315988537465925728292,4315988537465925728359⟩ := by
  change logI (101786910720 / 101424168960 : ℚ) = _
  have hp := rationalPoint 103543 103174 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101786910720 / 101424168960 : ℚ) = 103543/103174 by norm_num,
    logI, hp]
  rfl

theorem w1069_exact : logarithmicWidth 101424168960 102149652480 =
    ⟨8616623353542538098330,8616623353542538098395⟩ := by
  change logI (102149652480 / 101424168960 : ℚ) = _
  have hp := rationalPoint 51956 51587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102149652480 / 101424168960 : ℚ) = 51956/51587 by norm_num,
    logI, hp]
  rfl

theorem w1070_exact : logarithmicWidth 101514854400 101605539840 =
    ⟨1079477790239154312960,1079477790239154313025⟩ := by
  change logI (101605539840 / 101514854400 : ℚ) = _
  have hp := rationalPoint 413434 413065 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101605539840 / 101514854400 : ℚ) = 413434/413065 by norm_num,
    logI, hp]
  rfl

theorem w1071_exact : logarithmicWidth 101589319680 101833605120 =
    ⟨2903538212560373509326,2903538212560373509391⟩ := by
  change logI (101833605120 / 101589319680 : ℚ) = _
  have hp := rationalPoint 207181 206684 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101833605120 / 101589319680 : ℚ) = 207181/206684 by norm_num,
    logI, hp]
  rfl

theorem w1072_exact : logarithmicWidth 101589319680 102077890560 =
    ⟨5800119556044658536060,5800119556044658536125⟩ := by
  change logI (102077890560 / 101589319680 : ℚ) = _
  have hp := rationalPoint 103839 103342 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102077890560 / 101589319680 : ℚ) = 103839/103342 by norm_num,
    logI, hp]
  rfl

theorem w1073_exact : logarithmicWidth 101589319680 102566461440 =
    ⟨11572544428296298775620,11572544428296298775685⟩ := by
  change logI (102566461440 / 101589319680 : ℚ) = _
  have hp := rationalPoint 52168 51671 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102566461440 / 101589319680 : ℚ) = 52168/51671 by norm_num,
    logI, hp]
  rfl

theorem w1074_exact : logarithmicWidth 101605539840 101696225280 =
    ⟨1078514759433087194388,1078514759433087194455⟩ := by
  change logI (101696225280 / 101605539840 : ℚ) = _
  have hp := rationalPoint 413803 413434 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101696225280 / 101605539840 : ℚ) = 413803/413434 by norm_num,
    logI, hp]
  rfl

theorem w1075_exact : logarithmicWidth 101605539840 101786910720 =
    ⟨2156068204819372138356,2156068204819372138423⟩ := by
  change logI (101786910720 / 101605539840 : ℚ) = _
  have hp := rationalPoint 207086 206717 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101786910720 / 101605539840 : ℚ) = 207086/206717 by norm_num,
    logI, hp]
  rfl

theorem w1076_exact : logarithmicWidth 101696225280 101786910720 =
    ⟨1077553445386284943962,1077553445386284944029⟩ := by
  change logI (101786910720 / 101696225280 : ℚ) = _
  have hp := rationalPoint 414172 413803 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101786910720 / 101696225280 : ℚ) = 414172/413803 by norm_num,
    logI, hp]
  rfl

theorem w1077_exact : logarithmicWidth 101786910720 101877596160 =
    ⟨1076593843512230856216,1076593843512230856281⟩ := by
  change logI (101877596160 / 101786910720 : ℚ) = _
  have hp := rationalPoint 414541 414172 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101877596160 / 101786910720 : ℚ) = 414541/414172 by norm_num,
    logI, hp]
  rfl

theorem w1078_exact : logarithmicWidth 101786910720 101968281600 =
    ⟨2152229792752962411170,2152229792752962411235⟩ := by
  change logI (101968281600 / 101786910720 : ℚ) = _
  have hp := rationalPoint 207455 207086 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101968281600 / 101786910720 : ℚ) = 207455/207086 by norm_num,
    logI, hp]
  rfl

theorem w1079_exact : logarithmicWidth 101786910720 102149652480 =
    ⟨4300634816076612370034,4300634816076612370101⟩ := by
  change logI (102149652480 / 101786910720 : ℚ) = _
  have hp := rationalPoint 103912 103543 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102149652480 / 101786910720 : ℚ) = 103912/103543 by norm_num,
    logI, hp]
  rfl

theorem w1080_exact : logarithmicWidth 101833605120 102077890560 =
    ⟨2896581343484285026726,2896581343484285026793⟩ := by
  change logI (102077890560 / 101833605120 : ℚ) = _
  have hp := rationalPoint 207678 207181 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102077890560 / 101833605120 : ℚ) = 207678/207181 by norm_num,
    logI, hp]
  rfl

theorem w1081_exact : logarithmicWidth 101877596160 101968281600 =
    ⟨1075635949240731554948,1075635949240731555015⟩ := by
  change logI (101968281600 / 101877596160 : ℚ) = _
  have hp := rationalPoint 414910 414541 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (101968281600 / 101877596160 : ℚ) = 414910/414541 by norm_num,
    logI, hp]
  rfl

theorem w1082_exact : logarithmicWidth 101968281600 102058967040 =
    ⟨1074679758017844439742,1074679758017844439809⟩ := by
  change logI (102058967040 / 101968281600 : ℚ) = _
  have hp := rationalPoint 415279 414910 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102058967040 / 101968281600 : ℚ) = 415279/414910 by norm_num,
    logI, hp]
  rfl

theorem w1083_exact : logarithmicWidth 101968281600 102149652480 =
    ⟨2148405023323649958860,2148405023323649958927⟩ := by
  change logI (102149652480 / 101968281600 : ℚ) = _
  have hp := rationalPoint 207824 207455 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102149652480 / 101968281600 : ℚ) = 207824/207455 by norm_num,
    logI, hp]
  rfl

theorem w1084_exact : logarithmicWidth 102058967040 102149652480 =
    ⟨1073725265305805519112,1073725265305805519179⟩ := by
  change logI (102149652480 / 102058967040 : ℚ) = _
  have hp := rationalPoint 415648 415279 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102149652480 / 102058967040 : ℚ) = 415648/415279 by norm_num,
    logI, hp]
  rfl

theorem w1085_exact : logarithmicWidth 102077890560 102322176000 =
    ⟨2889657732014911116738,2889657732014911116803⟩ := by
  change logI (102322176000 / 102077890560 : ℚ) = _
  have hp := rationalPoint 208175 207678 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102322176000 / 102077890560 : ℚ) = 208175/207678 by norm_num,
    logI, hp]
  rfl

theorem w1086_exact : logarithmicWidth 102077890560 102566461440 =
    ⟨5772424872251640239558,5772424872251640239623⟩ := by
  change logI (102566461440 / 102077890560 : ℚ) = _
  have hp := rationalPoint 104336 103839 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102566461440 / 102077890560 : ℚ) = 104336/103839 by norm_num,
    logI, hp]
  rfl

theorem w1087_exact : logarithmicWidth 102137856000 104343797760 =
    ⟨25832042404270436586014,25832042404270436586079⟩ := by
  change logI (104343797760 / 102137856000 : ℚ) = _
  have hp := rationalPoint 26536 25975 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104343797760 / 102137856000 : ℚ) = 26536/25975 by norm_num,
    logI, hp]
  rfl

theorem w1088_exact : logarithmicWidth 102149652480 102240337920 =
    ⟨1072772466582957627888,1072772466582957627955⟩ := by
  change logI (102240337920 / 102149652480 : ℚ) = _
  have hp := rationalPoint 416017 415648 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102240337920 / 102149652480 : ℚ) = 416017/415648 by norm_num,
    logI, hp]
  rfl

theorem w1089_exact : logarithmicWidth 102149652480 102331023360 =
    ⟨2144593823926636654340,2144593823926636654405⟩ := by
  change logI (102331023360 / 102149652480 : ℚ) = _
  have hp := rationalPoint 208193 207824 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102331023360 / 102149652480 : ℚ) = 208193/207824 by norm_num,
    logI, hp]
  rfl

theorem w1090_exact : logarithmicWidth 102149652480 102512394240 =
    ⟨4285389946398043145318,4285389946398043145383⟩ := by
  change logI (102512394240 / 102149652480 : ℚ) = _
  have hp := rationalPoint 104281 103912 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102512394240 / 102149652480 : ℚ) = 104281/103912 by norm_num,
    logI, hp]
  rfl

theorem w1091_exact : logarithmicWidth 102149652480 102875136000 =
    ⟨8555642721343640691290,8555642721343640691357⟩ := by
  change logI (102875136000 / 102149652480 : ℚ) = _
  have hp := rationalPoint 52325 51956 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102875136000 / 102149652480 : ℚ) = 52325/51956 by norm_num,
    logI, hp]
  rfl

theorem w1092_exact : logarithmicWidth 102240337920 102331023360 =
    ⟨1071821357343679026444,1071821357343679026509⟩ := by
  change logI (102331023360 / 102240337920 : ℚ) = _
  have hp := rationalPoint 416386 416017 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102331023360 / 102240337920 : ℚ) = 416386/416017 by norm_num,
    logI, hp]
  rfl

theorem w1093_exact : logarithmicWidth 102322176000 102566461440 =
    ⟨2882767140236729122818,2882767140236729122883⟩ := by
  change logI (102566461440 / 102322176000 : ℚ) = _
  have hp := rationalPoint 208672 208175 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102566461440 / 102322176000 : ℚ) = 208672/208175 by norm_num,
    logI, hp]
  rfl

theorem w1094_exact : logarithmicWidth 102331023360 102421708800 =
    ⟨1070871933098312379416,1070871933098312379483⟩ := by
  change logI (102421708800 / 102331023360 : ℚ) = _
  have hp := rationalPoint 416755 416386 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102421708800 / 102331023360 : ℚ) = 416755/416386 by norm_num,
    logI, hp]
  rfl

theorem w1095_exact : logarithmicWidth 102331023360 102512394240 =
    ⟨2140796122471406490972,2140796122471406491037⟩ := by
  change logI (102512394240 / 102331023360 : ℚ) = _
  have hp := rationalPoint 208562 208193 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102512394240 / 102331023360 : ℚ) = 208562/208193 by norm_num,
    logI, hp]
  rfl

theorem w1096_exact : logarithmicWidth 102421708800 102512394240 =
    ⟨1069924189373094111552,1069924189373094111619⟩ := by
  change logI (102512394240 / 102421708800 : ℚ) = _
  have hp := rationalPoint 417124 416755 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102512394240 / 102421708800 : ℚ) = 417124/416755 by norm_num,
    logI, hp]
  rfl

theorem w1097_exact : logarithmicWidth 102512394240 102603079680 =
    ⟨1068978121710084138352,1068978121710084138419⟩ := by
  change logI (102603079680 / 102512394240 : ℚ) = _
  have hp := rationalPoint 417493 417124 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102603079680 / 102512394240 : ℚ) = 417493/417124 by norm_num,
    logI, hp]
  rfl

theorem w1098_exact : logarithmicWidth 102512394240 102693765120 =
    ⟨2137011847377180107562,2137011847377180107629⟩ := by
  change logI (102693765120 / 102512394240 : ℚ) = _
  have hp := rationalPoint 208931 208562 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102693765120 / 102512394240 : ℚ) = 208931/208562 by norm_num,
    logI, hp]
  rfl

theorem w1099_exact : logarithmicWidth 102512394240 102875136000 =
    ⟨4270252774945597545970,4270252774945597546037⟩ := by
  change logI (102875136000 / 102512394240 : ℚ) = _
  have hp := rationalPoint 104650 104281 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102875136000 / 102512394240 : ℚ) = 104650/104281 by norm_num,
    logI, hp]
  rfl

theorem w1100_exact : logarithmicWidth 102566461440 102810746880 =
    ⟨2875909332498126247216,2875909332498126247281⟩ := by
  change logI (102810746880 / 102566461440 : ℚ) = _
  have hp := rationalPoint 209169 208672 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102810746880 / 102566461440 : ℚ) = 209169/208672 by norm_num,
    logI, hp]
  rfl

theorem w1101_exact : logarithmicWidth 102566461440 103055032320 =
    ⟨5744993407882661606152,5744993407882661606219⟩ := by
  change logI (103055032320 / 102566461440 : ℚ) = _
  have hp := rationalPoint 104833 104336 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103055032320 / 102566461440 : ℚ) = 104833/104336 by norm_num,
    logI, hp]
  rfl

theorem w1102_exact : logarithmicWidth 102566461440 103543603200 =
    ⟨11462814835975443324932,11462814835975443324999⟩ := by
  change logI (103543603200 / 102566461440 : ℚ) = _
  have hp := rationalPoint 52665 52168 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103543603200 / 102566461440 : ℚ) = 52665/52168 by norm_num,
    logI, hp]
  rfl

theorem w1103_exact : logarithmicWidth 102566461440 104520744960 =
    ⟨22817961437193081260382,22817961437193081260449⟩ := by
  change logI (104520744960 / 102566461440 : ℚ) = _
  have hp := rationalPoint 26581 26084 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104520744960 / 102566461440 : ℚ) = 26581/26084 by norm_num,
    logI, hp]
  rfl

theorem w1104_exact : logarithmicWidth 102566461440 106475028480 =
    ⟨45213209756612541603956,45213209756612541604023⟩ := by
  change logI (106475028480 / 102566461440 : ℚ) = _
  have hp := rationalPoint 13539 13042 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106475028480 / 102566461440 : ℚ) = 13539/13042 by norm_num,
    logI, hp]
  rfl

theorem w1105_exact : logarithmicWidth 102566461440 110383595520 =
    ⟨88796252759429230474348,88796252759429230474415⟩ := by
  change logI (110383595520 / 102566461440 : ℚ) = _
  have hp := rationalPoint 7018 6521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 102566461440 : ℚ) = 7018/6521 by norm_num,
    logI, hp]
  rfl

theorem w1106_exact : logarithmicWidth 102603079680 102693765120 =
    ⟨1068033725667095969206,1068033725667095969271⟩ := by
  change logI (102693765120 / 102603079680 : ℚ) = _
  have hp := rationalPoint 417862 417493 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102693765120 / 102603079680 : ℚ) = 417862/417493 by norm_num,
    logI, hp]
  rfl

theorem w1107_exact : logarithmicWidth 102693765120 102784450560 =
    ⟨1067090996817627180676,1067090996817627180743⟩ := by
  change logI (102784450560 / 102693765120 : ℚ) = _
  have hp := rationalPoint 418231 417862 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102784450560 / 102693765120 : ℚ) = 418231/417862 by norm_num,
    logI, hp]
  rfl

theorem w1108_exact : logarithmicWidth 102693765120 102875136000 =
    ⟨2133240927568417438402,2133240927568417438469⟩ := by
  change logI (102875136000 / 102693765120 : ℚ) = _
  have hp := rationalPoint 209300 208931 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102875136000 / 102693765120 : ℚ) = 209300/208931 by norm_num,
    logI, hp]
  rfl

theorem w1109_exact : logarithmicWidth 102784450560 102875136000 =
    ⟨1066149930750790257720,1066149930750790257785⟩ := by
  change logI (102875136000 / 102784450560 : ℚ) = _
  have hp := rationalPoint 418600 418231 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102875136000 / 102784450560 : ℚ) = 418600/418231 by norm_num,
    logI, hp]
  rfl

theorem w1110_exact : logarithmicWidth 102810746880 103055032320 =
    ⟨2869084075384535358932,2869084075384535358999⟩ := by
  change logI (103055032320 / 102810746880 : ℚ) = _
  have hp := rationalPoint 209666 209169 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103055032320 / 102810746880 : ℚ) = 209666/209169 by norm_num,
    logI, hp]
  rfl

theorem w1111_exact : logarithmicWidth 102875136000 102965821440 =
    ⟨1065210523071243800488,1065210523071243800555⟩ := by
  change logI (102965821440 / 102875136000 : ℚ) = _
  have hp := rationalPoint 418969 418600 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (102965821440 / 102875136000 : ℚ) = 418969/418600 by norm_num,
    logI, hp]
  rfl

theorem w1112_exact : logarithmicWidth 102875136000 103056506880 =
    ⟨2129483292470367895016,2129483292470367895083⟩ := by
  change logI (103056506880 / 102875136000 : ℚ) = _
  have hp := rationalPoint 209669 209300 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103056506880 / 102875136000 : ℚ) = 209669/209300 by norm_num,
    logI, hp]
  rfl

theorem w1113_exact : logarithmicWidth 102875136000 103237877760 =
    ⟨4255222164475035389570,4255222164475035389635⟩ := by
  change logI (103237877760 / 102875136000 : ℚ) = _
  have hp := rationalPoint 105019 104650 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103237877760 / 102875136000 : ℚ) = 105019/104650 by norm_num,
    logI, hp]
  rfl

theorem w1114_exact : logarithmicWidth 102875136000 103600619520 =
    ⟨8495519158172715756576,8495519158172715756641⟩ := by
  change logI (103600619520 / 102875136000 : ℚ) = _
  have hp := rationalPoint 52694 52325 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103600619520 / 102875136000 : ℚ) = 52694/52325 by norm_num,
    logI, hp]
  rfl

theorem w1115_exact : logarithmicWidth 102965821440 103056506880 =
    ⟨1064272769399124094526,1064272769399124094591⟩ := by
  change logI (103056506880 / 102965821440 : ℚ) = _
  have hp := rationalPoint 419338 418969 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103056506880 / 102965821440 : ℚ) = 419338/418969 by norm_num,
    logI, hp]
  rfl

theorem w1116_exact : logarithmicWidth 103055032320 103299317760 =
    ⟨2862291137691952429828,2862291137691952429895⟩ := by
  change logI (103299317760 / 103055032320 : ℚ) = _
  have hp := rationalPoint 210163 209666 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103299317760 / 103055032320 : ℚ) = 210163/209666 by norm_num,
    logI, hp]
  rfl

theorem w1117_exact : logarithmicWidth 103055032320 103543603200 =
    ⟨5717821428092781718772,5717821428092781718837⟩ := by
  change logI (103543603200 / 103055032320 : ℚ) = _
  have hp := rationalPoint 105330 104833 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103543603200 / 103055032320 : ℚ) = 105330/104833 by norm_num,
    logI, hp]
  rfl

theorem w1118_exact : logarithmicWidth 103056506880 103147192320 =
    ⟨1063336665369977042102,1063336665369977042169⟩ := by
  change logI (103147192320 / 103056506880 : ℚ) = _
  have hp := rationalPoint 419707 419338 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103147192320 / 103056506880 : ℚ) = 419707/419338 by norm_num,
    logI, hp]
  rfl

theorem w1119_exact : logarithmicWidth 103056506880 103237877760 =
    ⟨2125738872004667494548,2125738872004667494615⟩ := by
  change logI (103237877760 / 103056506880 : ℚ) = _
  have hp := rationalPoint 210038 209669 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103237877760 / 103056506880 : ℚ) = 210038/209669 by norm_num,
    logI, hp]
  rfl

theorem w1120_exact : logarithmicWidth 103147192320 103237877760 =
    ⟨1062402206634690452440,1062402206634690452505⟩ := by
  change logI (103237877760 / 103147192320 : ℚ) = _
  have hp := rationalPoint 420076 419707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103237877760 / 103147192320 : ℚ) = 420076/419707 by norm_num,
    logI, hp]
  rfl

theorem w1121_exact : logarithmicWidth 103237877760 103328563200 =
    ⟨1061469388859426688662,1061469388859426688729⟩ := by
  change logI (103328563200 / 103237877760 : ℚ) = _
  have hp := rationalPoint 420445 420076 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103328563200 / 103237877760 : ℚ) = 420445/420076 by norm_num,
    logI, hp]
  rfl

theorem w1122_exact : logarithmicWidth 103237877760 103419248640 =
    ⟨2122007596584982357918,2122007596584982357985⟩ := by
  change logI (103419248640 / 103237877760 : ℚ) = _
  have hp := rationalPoint 210407 210038 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103419248640 / 103237877760 : ℚ) = 210407/210038 by norm_num,
    logI, hp]
  rfl

theorem w1123_exact : logarithmicWidth 103237877760 103600619520 =
    ⟨4240296993697680367002,4240296993697680367067⟩ := by
  change logI (103600619520 / 103237877760 : ℚ) = _
  have hp := rationalPoint 105388 105019 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103600619520 / 103237877760 : ℚ) = 105388/105019 by norm_num,
    logI, hp]
  rfl

theorem w1124_exact : logarithmicWidth 103299317760 103543603200 =
    ⟨2855530290400829288940,2855530290400829289005⟩ := by
  change logI (103543603200 / 103299317760 : ℚ) = _
  have hp := rationalPoint 210660 210163 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103543603200 / 103299317760 : ℚ) = 210660/210163 by norm_num,
    logI, hp]
  rfl

theorem w1125_exact : logarithmicWidth 103328563200 103419248640 =
    ⟨1060538207725555669250,1060538207725555669317⟩ := by
  change logI (103419248640 / 103328563200 : ℚ) = _
  have hp := rationalPoint 420814 420445 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103419248640 / 103328563200 : ℚ) = 420814/420445 by norm_num,
    logI, hp]
  rfl

theorem w1126_exact : logarithmicWidth 103419248640 103509934080 =
    ⟨1059608658929588221846,1059608658929588221913⟩ := by
  change logI (103509934080 / 103419248640 : ℚ) = _
  have hp := rationalPoint 421183 420814 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103509934080 / 103419248640 : ℚ) = 421183/420814 by norm_num,
    logI, hp]
  rfl

theorem w1127_exact : logarithmicWidth 103419248640 103600619520 =
    ⟨2118289397112698009080,2118289397112698009145⟩ := by
  change logI (103600619520 / 103419248640 : ℚ) = _
  have hp := rationalPoint 210776 210407 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103600619520 / 103419248640 : ℚ) = 210776/210407 by norm_num,
    logI, hp]
  rfl

theorem w1128_exact : logarithmicWidth 103421460480 103543603200 =
    ⟨1426922036052241166838,1426922036052241166905⟩ := by
  change logI (103543603200 / 103421460480 : ℚ) = _
  have hp := rationalPoint 421320 420823 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103543603200 / 103421460480 : ℚ) = 421320/420823 by norm_num,
    logI, hp]
  rfl

theorem w1129_exact : logarithmicWidth 103509934080 103600619520 =
    ⟨1058680738183109787228,1058680738183109787295⟩ := by
  change logI (103600619520 / 103509934080 : ℚ) = _
  have hp := rationalPoint 421552 421183 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103600619520 / 103509934080 : ℚ) = 421552/421183 by norm_num,
    logI, hp]
  rfl

theorem w1130_exact : logarithmicWidth 103543603200 103787888640 =
    ⟨2848801306650335503984,2848801306650335504051⟩ := by
  change logI (103787888640 / 103543603200 : ℚ) = _
  have hp := rationalPoint 211157 210660 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103787888640 / 103543603200 : ℚ) = 211157/210660 by norm_num,
    logI, hp]
  rfl

theorem w1131_exact : logarithmicWidth 103543603200 104032174080 =
    ⟨5690905268363318819436,5690905268363318819501⟩ := by
  change logI (104032174080 / 103543603200 : ℚ) = _
  have hp := rationalPoint 105827 105330 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104032174080 / 103543603200 : ℚ) = 105827/105330 by norm_num,
    logI, hp]
  rfl

theorem w1132_exact : logarithmicWidth 103543603200 104520744960 =
    ⟨11355146601217637935450,11355146601217637935515⟩ := by
  change logI (104520744960 / 103543603200 : ℚ) = _
  have hp := rationalPoint 53162 52665 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104520744960 / 103543603200 : ℚ) = 53162/52665 by norm_num,
    logI, hp]
  rfl

theorem w1133_exact : logarithmicWidth 103600619520 103691304960 =
    ⟨1057754441212714471326,1057754441212714471393⟩ := by
  change logI (103691304960 / 103600619520 : ℚ) = _
  have hp := rationalPoint 421921 421552 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103691304960 / 103600619520 : ℚ) = 421921/421552 by norm_num,
    logI, hp]
  rfl

theorem w1134_exact : logarithmicWidth 103600619520 103781990400 =
    ⟨2114584204972653914488,2114584204972653914555⟩ := by
  change logI (103781990400 / 103600619520 : ℚ) = _
  have hp := rationalPoint 211145 210776 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103781990400 / 103600619520 : ℚ) = 211145/210776 by norm_num,
    logI, hp]
  rfl

theorem w1135_exact : logarithmicWidth 103600619520 103963361280 =
    ⟨4225476157001576624412,4225476157001576624477⟩ := by
  change logI (103963361280 / 103600619520 : ℚ) = _
  have hp := rationalPoint 105757 105388 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103963361280 / 103600619520 : ℚ) = 105757/105388 by norm_num,
    logI, hp]
  rfl

theorem w1136_exact : logarithmicWidth 103600619520 104326103040 =
    ⟨8436234721180049371846,8436234721180049371911⟩ := by
  change logI (104326103040 / 103600619520 : ℚ) = _
  have hp := rationalPoint 53063 52694 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104326103040 / 103600619520 : ℚ) = 53063/52694 by norm_num,
    logI, hp]
  rfl

theorem w1137_exact : logarithmicWidth 103691304960 103781990400 =
    ⟨1056829763759939443156,1056829763759939443223⟩ := by
  change logI (103781990400 / 103691304960 : ℚ) = _
  have hp := rationalPoint 422290 421921 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103781990400 / 103691304960 : ℚ) = 422290/421921 by norm_num,
    logI, hp]
  rfl

theorem w1138_exact : logarithmicWidth 103781990400 103872675840 =
    ⟨1055906701581199676514,1055906701581199676581⟩ := by
  change logI (103872675840 / 103781990400 : ℚ) = _
  have hp := rationalPoint 422659 422290 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103872675840 / 103781990400 : ℚ) = 422659/422290 by norm_num,
    logI, hp]
  rfl

theorem w1139_exact : logarithmicWidth 103781990400 103963361280 =
    ⟨2110891952028922709920,2110891952028922709985⟩ := by
  change logI (103963361280 / 103781990400 : ℚ) = _
  have hp := rationalPoint 211514 211145 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103963361280 / 103781990400 : ℚ) = 211514/211145 by norm_num,
    logI, hp]
  rfl

theorem w1140_exact : logarithmicWidth 103787888640 104032174080 =
    ⟨2842103961712983315448,2842103961712983315515⟩ := by
  change logI (104032174080 / 103787888640 : ℚ) = _
  have hp := rationalPoint 211654 211157 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104032174080 / 103787888640 : ℚ) = 211654/211157 by norm_num,
    logI, hp]
  rfl

theorem w1141_exact : logarithmicWidth 103872675840 103963361280 =
    ⟨1054985250447723033400,1054985250447723033465⟩ := by
  change logI (103963361280 / 103872675840 : ℚ) = _
  have hp := rationalPoint 423028 422659 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (103963361280 / 103872675840 : ℚ) = 423028/422659 by norm_num,
    logI, hp]
  rfl

theorem w1142_exact : logarithmicWidth 103910031360 104032174080 =
    ⟨1420216781444545466630,1420216781444545466697⟩ := by
  change logI (104032174080 / 103910031360 : ℚ) = _
  have hp := rationalPoint 423308 422811 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104032174080 / 103910031360 : ℚ) = 423308/422811 by norm_num,
    logI, hp]
  rfl

theorem w1143_exact : logarithmicWidth 103963361280 104054046720 =
    ⟨1054065406145485687014,1054065406145485687079⟩ := by
  change logI (104054046720 / 103963361280 : ℚ) = _
  have hp := rationalPoint 423397 423028 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104054046720 / 103963361280 : ℚ) = 423397/423028 by norm_num,
    logI, hp]
  rfl

theorem w1144_exact : logarithmicWidth 103963361280 104144732160 =
    ⟨2107212570620633569322,2107212570620633569387⟩ := by
  change logI (104144732160 / 103963361280 : ℚ) = _
  have hp := rationalPoint 211883 211514 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104144732160 / 103963361280 : ℚ) = 211883/211514 by norm_num,
    logI, hp]
  rfl

theorem w1145_exact : logarithmicWidth 103963361280 104326103040 =
    ⟨4210758564178472747428,4210758564178472747493⟩ := by
  change logI (104326103040 / 103963361280 : ℚ) = _
  have hp := rationalPoint 106126 105757 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104326103040 / 103963361280 : ℚ) = 106126/105757 by norm_num,
    logI, hp]
  rfl

theorem w1146_exact : logarithmicWidth 104032174080 104276459520 =
    ⟨2835438032969609662736,2835438032969609662801⟩ := by
  change logI (104276459520 / 104032174080 : ℚ) = _
  have hp := rationalPoint 212151 211654 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104276459520 / 104032174080 : ℚ) = 212151/211654 by norm_num,
    logI, hp]
  rfl

theorem w1147_exact : logarithmicWidth 104032174080 104520744960 =
    ⟨5664241332854319116004,5664241332854319116071⟩ := by
  change logI (104520744960 / 104032174080 : ℚ) = _
  have hp := rationalPoint 106324 105827 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104520744960 / 104032174080 : ℚ) = 106324/105827 by norm_num,
    logI, hp]
  rfl

theorem w1148_exact : logarithmicWidth 104054046720 104144732160 =
    ⟨1053147164475147882306,1053147164475147882371⟩ := by
  change logI (104144732160 / 104054046720 : ℚ) = _
  have hp := rationalPoint 423766 423397 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104144732160 / 104054046720 : ℚ) = 423766/423397 by norm_num,
    logI, hp]
  rfl

theorem w1149_exact : logarithmicWidth 104144732160 104235417600 =
    ⟨1052230521251990032010,1052230521251990032077⟩ := by
  change logI (104235417600 / 104144732160 : ℚ) = _
  have hp := rationalPoint 424135 423766 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104235417600 / 104144732160 : ℚ) = 424135/423766 by norm_num,
    logI, hp]
  rfl

theorem w1150_exact : logarithmicWidth 104144732160 104326103040 =
    ⟨2103545993557839178104,2103545993557839178169⟩ := by
  change logI (104326103040 / 104144732160 : ℚ) = _
  have hp := rationalPoint 212252 211883 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104326103040 / 104144732160 : ℚ) = 212252/211883 by norm_num,
    logI, hp]
  rfl

theorem w1151_exact : logarithmicWidth 104235417600 104326103040 =
    ⟨1051315472305849146086,1051315472305849146153⟩ := by
  change logI (104326103040 / 104235417600 : ℚ) = _
  have hp := rationalPoint 424504 424135 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104326103040 / 104235417600 : ℚ) = 424504/424135 by norm_num,
    logI, hp]
  rfl

theorem w1152_exact : logarithmicWidth 104276459520 104520744960 =
    ⟨2828803299884709453268,2828803299884709453335⟩ := by
  change logI (104520744960 / 104276459520 : ℚ) = _
  have hp := rationalPoint 212648 212151 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104520744960 / 104276459520 : ℚ) = 212648/212151 by norm_num,
    logI, hp]
  rfl

theorem w1153_exact : logarithmicWidth 104326103040 104416788480 =
    ⟨1050402013481055592606,1050402013481055592671⟩ := by
  change logI (104416788480 / 104326103040 : ℚ) = _
  have hp := rationalPoint 424873 424504 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104416788480 / 104326103040 : ℚ) = 424873/424504 by norm_num,
    logI, hp]
  rfl

theorem w1154_exact : logarithmicWidth 104326103040 104507473920 =
    ⟨2099892154117425780604,2099892154117425780669⟩ := by
  change logI (104507473920 / 104326103040 : ℚ) = _
  have hp := rationalPoint 212621 212252 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104507473920 / 104326103040 : ℚ) = 212621/212252 by norm_num,
    logI, hp]
  rfl

theorem w1155_exact : logarithmicWidth 104326103040 104688844800 =
    ⟨4196143140156491559628,4196143140156491559695⟩ := by
  change logI (104688844800 / 104326103040 : ℚ) = _
  have hp := rationalPoint 106495 106126 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104688844800 / 104326103040 : ℚ) = 106495/106126 by norm_num,
    logI, hp]
  rfl

theorem w1156_exact : logarithmicWidth 104326103040 105051586560 =
    ⟨8377771964894839624746,8377771964894839624813⟩ := by
  change logI (105051586560 / 104326103040 : ℚ) = _
  have hp := rationalPoint 53432 53063 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105051586560 / 104326103040 : ℚ) = 53432/53063 by norm_num,
    logI, hp]
  rfl

theorem w1157_exact : logarithmicWidth 104343797760 106549739520 =
    ⟨25291597371344226713670,25291597371344226713737⟩ := by
  change logI (106549739520 / 104343797760 : ℚ) = _
  have hp := rationalPoint 27097 26536 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106549739520 / 104343797760 : ℚ) = 27097/26536 by norm_num,
    logI, hp]
  rfl

theorem w1158_exact : logarithmicWidth 104343797760 108755681280 =
    ⟨50064900904650364242294,50064900904650364242361⟩ := by
  change logI (108755681280 / 104343797760 : ℚ) = _
  have hp := rationalPoint 13829 13268 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108755681280 / 104343797760 : ℚ) = 13829/13268 by norm_num,
    logI, hp]
  rfl

theorem w1159_exact : logarithmicWidth 104343797760 113167564800 =
    ⟨98138663530712765274386,98138663530712765274453⟩ := by
  change logI (113167564800 / 104343797760 : ℚ) = _
  have hp := rationalPoint 7195 6634 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113167564800 / 104343797760 : ℚ) = 7195/6634 by norm_num,
    logI, hp]
  rfl

theorem w1160_exact : logarithmicWidth 104343797760 121991331840 =
    ⟨188905294060585210637388,188905294060585210637453⟩ := by
  change logI (121991331840 / 104343797760 : ℚ) = _
  have hp := rationalPoint 3878 3317 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (121991331840 / 104343797760 : ℚ) = 3878/3317 by norm_num,
    logI, hp]
  rfl

theorem w1161_exact : logarithmicWidth 104398602240 104520744960 =
    ⟨1413574249477203369140,1413574249477203369205⟩ := by
  change logI (104520744960 / 104398602240 : ℚ) = _
  have hp := rationalPoint 425296 424799 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104520744960 / 104398602240 : ℚ) = 425296/424799 by norm_num,
    logI, hp]
  rfl

theorem w1162_exact : logarithmicWidth 104416788480 104507473920 =
    ⟨1049490140636370187994,1049490140636370188061⟩ := by
  change logI (104507473920 / 104416788480 : ℚ) = _
  have hp := rationalPoint 425242 424873 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104507473920 / 104416788480 : ℚ) = 425242/424873 by norm_num,
    logI, hp]
  rfl

theorem w1163_exact : logarithmicWidth 104507473920 104598159360 =
    ⟨1048579849644921614714,1048579849644921614781⟩ := by
  change logI (104598159360 / 104507473920 : ℚ) = _
  have hp := rationalPoint 425611 425242 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104598159360 / 104507473920 : ℚ) = 425611/425242 by norm_num,
    logI, hp]
  rfl

theorem w1164_exact : logarithmicWidth 104507473920 104688844800 =
    ⟨2096250986039065779020,2096250986039065779085⟩ := by
  change logI (104688844800 / 104507473920 : ℚ) = _
  have hp := rationalPoint 212990 212621 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104688844800 / 104507473920 : ℚ) = 212990/212621 by norm_num,
    logI, hp]
  rfl

theorem w1165_exact : logarithmicWidth 104520744960 104765030400 =
    ⟨2822199543982114334840,2822199543982114334907⟩ := by
  change logI (104765030400 / 104520744960 : ℚ) = _
  have hp := rationalPoint 213145 212648 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104765030400 / 104520744960 : ℚ) = 213145/212648 by norm_num,
    logI, hp]
  rfl

theorem w1166_exact : logarithmicWidth 104520744960 105009315840 =
    ⟨5637826092803125673228,5637826092803125673295⟩ := by
  change logI (105009315840 / 104520744960 : ℚ) = _
  have hp := rationalPoint 106821 106324 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105009315840 / 104520744960 : ℚ) = 106821/106324 by norm_num,
    logI, hp]
  rfl

theorem w1167_exact : logarithmicWidth 104520744960 105497886720 =
    ⟨11249482177770675113436,11249482177770675113503⟩ := by
  change logI (105497886720 / 104520744960 : ℚ) = _
  have hp := rationalPoint 53659 53162 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105497886720 / 104520744960 : ℚ) = 53659/53162 by norm_num,
    logI, hp]
  rfl

theorem w1168_exact : logarithmicWidth 104520744960 106475028480 =
    ⟨22395248319419460343568,22395248319419460343633⟩ := by
  change logI (106475028480 / 104520744960 : ℚ) = _
  have hp := rationalPoint 27078 26581 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106475028480 / 104520744960 : ℚ) = 27078/26581 by norm_num,
    logI, hp]
  rfl

theorem w1169_exact : logarithmicWidth 104598159360 104688844800 =
    ⟨1047671136394144164302,1047671136394144164367⟩ := by
  change logI (104688844800 / 104598159360 : ℚ) = _
  have hp := rationalPoint 425980 425611 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104688844800 / 104598159360 : ℚ) = 425980/425611 by norm_num,
    logI, hp]
  rfl

theorem w1170_exact : logarithmicWidth 104688844800 104779530240 =
    ⟨1046763996785715803888,1046763996785715803955⟩ := by
  change logI (104779530240 / 104688844800 : ℚ) = _
  have hp := rationalPoint 426349 425980 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104779530240 / 104688844800 : ℚ) = 426349/425980 by norm_num,
    logI, hp]
  rfl

theorem w1171_exact : logarithmicWidth 104688844800 104870215680 =
    ⟨2092622423521212368066,2092622423521212368131⟩ := by
  change logI (104870215680 / 104688844800 : ℚ) = _
  have hp := rationalPoint 213359 212990 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104870215680 / 104688844800 : ℚ) = 213359/212990 by norm_num,
    logI, hp]
  rfl

theorem w1172_exact : logarithmicWidth 104688844800 105051586560 =
    ⟨4181628824738348065114,4181628824738348065181⟩ := by
  change logI (105051586560 / 104688844800 : ℚ) = _
  have hp := rationalPoint 106864 106495 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105051586560 / 104688844800 : ℚ) = 106864/106495 by norm_num,
    logI, hp]
  rfl

theorem w1173_exact : logarithmicWidth 104765030400 105009315840 =
    ⟨2815626548821011338384,2815626548821011338449⟩ := by
  change logI (105009315840 / 104765030400 : ℚ) = _
  have hp := rationalPoint 213642 213145 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105009315840 / 104765030400 : ℚ) = 213642/213145 by norm_num,
    logI, hp]
  rfl

theorem w1174_exact : logarithmicWidth 104779530240 104870215680 =
    ⟨1045858426735496564174,1045858426735496564239⟩ := by
  change logI (104870215680 / 104779530240 : ℚ) = _
  have hp := rationalPoint 426718 426349 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104870215680 / 104779530240 : ℚ) = 426718/426349 by norm_num,
    logI, hp]
  rfl

theorem w1175_exact : logarithmicWidth 104870215680 104960901120 =
    ⟨1044954422173467246928,1044954422173467246993⟩ := by
  change logI (104960901120 / 104870215680 : ℚ) = _
  have hp := rationalPoint 427087 426718 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (104960901120 / 104870215680 : ℚ) = 427087/426718 by norm_num,
    logI, hp]
  rfl

theorem w1176_exact : logarithmicWidth 104870215680 105051586560 =
    ⟨2089006401217135697044,2089006401217135697109⟩ := by
  change logI (105051586560 / 104870215680 : ℚ) = _
  have hp := rationalPoint 213728 213359 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105051586560 / 104870215680 : ℚ) = 213728/213359 by norm_num,
    logI, hp]
  rfl

theorem w1177_exact : logarithmicWidth 104887173120 105009315840 =
    ⟨1406993564162159643056,1406993564162159643121⟩ := by
  change logI (105009315840 / 104887173120 : ℚ) = _
  have hp := rationalPoint 427284 426787 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105009315840 / 104887173120 : ℚ) = 427284/426787 by norm_num,
    logI, hp]
  rfl

theorem w1178_exact : logarithmicWidth 104960901120 105051586560 =
    ⟨1044051979043668450112,1044051979043668450177⟩ := by
  change logI (105051586560 / 104960901120 : ℚ) = _
  have hp := rationalPoint 427456 427087 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105051586560 / 104960901120 : ℚ) = 427456/427087 by norm_num,
    logI, hp]
  rfl

theorem w1179_exact : logarithmicWidth 105009315840 105253601280 =
    ⟨2809084099972295862920,2809084099972295862985⟩ := by
  change logI (105253601280 / 105009315840 : ℚ) = _
  have hp := rationalPoint 214139 213642 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105253601280 / 105009315840 : ℚ) = 214139/213642 by norm_num,
    logI, hp]
  rfl

theorem w1180_exact : logarithmicWidth 105009315840 105497886720 =
    ⟨5611656084967549440202,5611656084967549440269⟩ := by
  change logI (105497886720 / 105009315840 : ℚ) = _
  have hp := rationalPoint 107318 106821 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105497886720 / 105009315840 : ℚ) = 107318/106821 by norm_num,
    logI, hp]
  rfl

theorem w1181_exact : logarithmicWidth 105051586560 105142272000 =
    ⟨1043151093304139908666,1043151093304139908733⟩ := by
  change logI (105142272000 / 105051586560 : ℚ) = _
  have hp := rationalPoint 427825 427456 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105142272000 / 105051586560 : ℚ) = 427825/427456 by norm_num,
    logI, hp]
  rfl

theorem w1182_exact : logarithmicWidth 105051586560 105232957440 =
    ⟨2085402854231000057754,2085402854231000057821⟩ := by
  change logI (105232957440 / 105051586560 : ℚ) = _
  have hp := rationalPoint 214097 213728 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105232957440 / 105051586560 : ℚ) = 214097/213728 by norm_num,
    logI, hp]
  rfl

theorem w1183_exact : logarithmicWidth 105051586560 105414328320 =
    ⟨4167214572344981661574,4167214572344981661641⟩ := by
  change logI (105414328320 / 105051586560 : ℚ) = _
  have hp := rationalPoint 107233 106864 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105414328320 / 105051586560 : ℚ) = 107233/106864 by norm_num,
    logI, hp]
  rfl

#print axioms w1056_exact
#print axioms w1057_exact
#print axioms w1058_exact
#print axioms w1059_exact
#print axioms w1060_exact
#print axioms w1061_exact
#print axioms w1062_exact
#print axioms w1063_exact
#print axioms w1064_exact
#print axioms w1065_exact
#print axioms w1066_exact
#print axioms w1067_exact
#print axioms w1068_exact
#print axioms w1069_exact
#print axioms w1070_exact
#print axioms w1071_exact
#print axioms w1072_exact
#print axioms w1073_exact
#print axioms w1074_exact
#print axioms w1075_exact
#print axioms w1076_exact
#print axioms w1077_exact
#print axioms w1078_exact
#print axioms w1079_exact
#print axioms w1080_exact
#print axioms w1081_exact
#print axioms w1082_exact
#print axioms w1083_exact
#print axioms w1084_exact
#print axioms w1085_exact
#print axioms w1086_exact
#print axioms w1087_exact
#print axioms w1088_exact
#print axioms w1089_exact
#print axioms w1090_exact
#print axioms w1091_exact
#print axioms w1092_exact
#print axioms w1093_exact
#print axioms w1094_exact
#print axioms w1095_exact
#print axioms w1096_exact
#print axioms w1097_exact
#print axioms w1098_exact
#print axioms w1099_exact
#print axioms w1100_exact
#print axioms w1101_exact
#print axioms w1102_exact
#print axioms w1103_exact
#print axioms w1104_exact
#print axioms w1105_exact
#print axioms w1106_exact
#print axioms w1107_exact
#print axioms w1108_exact
#print axioms w1109_exact
#print axioms w1110_exact
#print axioms w1111_exact
#print axioms w1112_exact
#print axioms w1113_exact
#print axioms w1114_exact
#print axioms w1115_exact
#print axioms w1116_exact
#print axioms w1117_exact
#print axioms w1118_exact
#print axioms w1119_exact
#print axioms w1120_exact
#print axioms w1121_exact
#print axioms w1122_exact
#print axioms w1123_exact
#print axioms w1124_exact
#print axioms w1125_exact
#print axioms w1126_exact
#print axioms w1127_exact
#print axioms w1128_exact
#print axioms w1129_exact
#print axioms w1130_exact
#print axioms w1131_exact
#print axioms w1132_exact
#print axioms w1133_exact
#print axioms w1134_exact
#print axioms w1135_exact
#print axioms w1136_exact
#print axioms w1137_exact
#print axioms w1138_exact
#print axioms w1139_exact
#print axioms w1140_exact
#print axioms w1141_exact
#print axioms w1142_exact
#print axioms w1143_exact
#print axioms w1144_exact
#print axioms w1145_exact
#print axioms w1146_exact
#print axioms w1147_exact
#print axioms w1148_exact
#print axioms w1149_exact
#print axioms w1150_exact
#print axioms w1151_exact
#print axioms w1152_exact
#print axioms w1153_exact
#print axioms w1154_exact
#print axioms w1155_exact
#print axioms w1156_exact
#print axioms w1157_exact
#print axioms w1158_exact
#print axioms w1159_exact
#print axioms w1160_exact
#print axioms w1161_exact
#print axioms w1162_exact
#print axioms w1163_exact
#print axioms w1164_exact
#print axioms w1165_exact
#print axioms w1166_exact
#print axioms w1167_exact
#print axioms w1168_exact
#print axioms w1169_exact
#print axioms w1170_exact
#print axioms w1171_exact
#print axioms w1172_exact
#print axioms w1173_exact
#print axioms w1174_exact
#print axioms w1175_exact
#print axioms w1176_exact
#print axioms w1177_exact
#print axioms w1178_exact
#print axioms w1179_exact
#print axioms w1180_exact
#print axioms w1181_exact
#print axioms w1182_exact
#print axioms w1183_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1056To1183
