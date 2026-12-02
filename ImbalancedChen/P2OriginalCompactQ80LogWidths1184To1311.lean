import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum

/-!
Exact source log32 certificate for immutable F031 width IDs 1184 through 1311.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths1184To1311

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w1184_exact : logarithmicWidth 105051586560 105777070080 =
    ⟨8320113924109454090880,8320113924109454090947⟩ := by
  change logI (105777070080 / 105051586560 : ℚ) = _
  have hp := rationalPoint 53801 53432 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105777070080 / 105051586560 : ℚ) = 53801/53432 by norm_num,
    logI, hp]
  rfl

theorem w1185_exact : logarithmicWidth 105142272000 105232957440 =
    ⟨1042251760926860149082,1042251760926860149149⟩ := by
  change logI (105232957440 / 105142272000 : ℚ) = _
  have hp := rationalPoint 428194 427825 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105232957440 / 105142272000 : ℚ) = 428194/427825 by norm_num,
    logI, hp]
  rfl

theorem w1186_exact : logarithmicWidth 105232957440 105323642880 =
    ⟨1041353977897686455858,1041353977897686455923⟩ := by
  change logI (105323642880 / 105232957440 : ℚ) = _
  have hp := rationalPoint 428563 428194 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105323642880 / 105232957440 : ℚ) = 428563/428194 by norm_num,
    logI, hp]
  rfl

theorem w1187_exact : logarithmicWidth 105232957440 105414328320 =
    ⟨2081811718113981603818,2081811718113981603883⟩ := by
  change logI (105414328320 / 105232957440 : ℚ) = _
  have hp := rationalPoint 214466 214097 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105414328320 / 105232957440 : ℚ) = 214466/214097 by norm_num,
    logI, hp]
  rfl

theorem w1188_exact : logarithmicWidth 105253601280 105497886720 =
    ⟨2802571984995253577276,2802571984995253577341⟩ := by
  change logI (105497886720 / 105253601280 : ℚ) = _
  have hp := rationalPoint 214636 214139 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105497886720 / 105253601280 : ℚ) = 214636/214139 by norm_num,
    logI, hp]
  rfl

theorem w1189_exact : logarithmicWidth 105323642880 105414328320 =
    ⟨1040457740216295147956,1040457740216295148021⟩ := by
  change logI (105414328320 / 105323642880 : ℚ) = _
  have hp := rationalPoint 428932 428563 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105414328320 / 105323642880 : ℚ) = 428932/428563 by norm_num,
    logI, hp]
  rfl

theorem w1190_exact : logarithmicWidth 105375744000 105497886720 =
    ⟨1400473865747907746978,1400473865747907747043⟩ := by
  change logI (105497886720 / 105375744000 : ℚ) = _
  have hp := rationalPoint 429272 428775 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105497886720 / 105375744000 : ℚ) = 429272/428775 by norm_num,
    logI, hp]
  rfl

theorem w1191_exact : logarithmicWidth 105414328320 105505013760 =
    ⟨1039563043896122163404,1039563043896122163471⟩ := by
  change logI (105505013760 / 105414328320 : ℚ) = _
  have hp := rationalPoint 429301 428932 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105505013760 / 105414328320 : ℚ) = 429301/428932 by norm_num,
    logI, hp]
  rfl

theorem w1192_exact : logarithmicWidth 105414328320 105595699200 =
    ⟨2078232928860426113594,2078232928860426113659⟩ := by
  change logI (105595699200 / 105414328320 : ℚ) = _
  have hp := rationalPoint 214835 214466 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105595699200 / 105414328320 : ℚ) = 214835/214466 by norm_num,
    logI, hp]
  rfl

theorem w1193_exact : logarithmicWidth 105414328320 105777070080 =
    ⟨4152899351764472429298,4152899351764472429365⟩ := by
  change logI (105777070080 / 105414328320 : ℚ) = _
  have hp := rationalPoint 107602 107233 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105777070080 / 105414328320 : ℚ) = 107602/107233 by norm_num,
    logI, hp]
  rfl

theorem w1194_exact : logarithmicWidth 105497886720 105742172160 =
    ⟨2796089993414565913176,2796089993414565913241⟩ := by
  change logI (105742172160 / 105497886720 : ℚ) = _
  have hp := rationalPoint 215133 214636 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105742172160 / 105497886720 : ℚ) = 215133/214636 by norm_num,
    logI, hp]
  rfl

theorem w1195_exact : logarithmicWidth 105497886720 105986457600 =
    ⟨5585727910112199836102,5585727910112199836167⟩ := by
  change logI (105986457600 / 105497886720 : ℚ) = _
  have hp := rationalPoint 107815 107318 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105986457600 / 105497886720 : ℚ) = 107815/107318 by norm_num,
    logI, hp]
  rfl

theorem w1196_exact : logarithmicWidth 105497886720 106475028480 =
    ⟨11145766141648785230126,11145766141648785230191⟩ := by
  change logI (106475028480 / 105497886720 : ℚ) = _
  have hp := rationalPoint 54156 53659 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106475028480 / 105497886720 : ℚ) = 54156/53659 by norm_num,
    logI, hp]
  rfl

theorem w1197_exact : logarithmicWidth 105505013760 105595699200 =
    ⟨1038669884964303950188,1038669884964303950255⟩ := by
  change logI (105595699200 / 105505013760 : ℚ) = _
  have hp := rationalPoint 429670 429301 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105595699200 / 105505013760 : ℚ) = 429670/429301 by norm_num,
    logI, hp]
  rfl

theorem w1198_exact : logarithmicWidth 105595699200 105686384640 =
    ⟨1037778259461618661584,1037778259461618661649⟩ := by
  change logI (105686384640 / 105595699200 : ℚ) = _
  have hp := rationalPoint 430039 429670 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105686384640 / 105595699200 : ℚ) = 430039/429670 by norm_num,
    logI, hp]
  rfl

theorem w1199_exact : logarithmicWidth 105595699200 105777070080 =
    ⟨2074666422904046315700,2074666422904046315767⟩ := by
  change logI (105777070080 / 105595699200 : ℚ) = _
  have hp := rationalPoint 215204 214835 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105777070080 / 105595699200 : ℚ) = 215204/214835 by norm_num,
    logI, hp]
  rfl

theorem w1200_exact : logarithmicWidth 105686384640 105777070080 =
    ⟨1036888163442427654110,1036888163442427654175⟩ := by
  change logI (105777070080 / 105686384640 : ℚ) = _
  have hp := rationalPoint 430408 430039 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105777070080 / 105686384640 : ℚ) = 430408/430039 by norm_num,
    logI, hp]
  rfl

theorem w1201_exact : logarithmicWidth 105742172160 105986457600 =
    ⟨2789637916697633922922,2789637916697633922987⟩ := by
  change logI (105986457600 / 105742172160 : ℚ) = _
  have hp := rationalPoint 215630 215133 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105986457600 / 105742172160 : ℚ) = 215630/215133 by norm_num,
    logI, hp]
  rfl

theorem w1202_exact : logarithmicWidth 105777070080 105867755520 =
    ⟨1035999592974617286278,1035999592974617286343⟩ := by
  change logI (105867755520 / 105777070080 : ℚ) = _
  have hp := rationalPoint 430777 430408 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105867755520 / 105777070080 : ℚ) = 430777/430408 by norm_num,
    logI, hp]
  rfl

theorem w1203_exact : logarithmicWidth 105777070080 105958440960 =
    ⟨2071112137114158302644,2071112137114158302711⟩ := by
  change logI (105958440960 / 105777070080 : ℚ) = _
  have hp := rationalPoint 215573 215204 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105958440960 / 105777070080 : ℚ) = 215573/215204 by norm_num,
    logI, hp]
  rfl

theorem w1204_exact : logarithmicWidth 105777070080 106139811840 =
    ⟨4138682145906114867332,4138682145906114867399⟩ := by
  change logI (106139811840 / 105777070080 : ℚ) = _
  have hp := rationalPoint 107971 107602 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106139811840 / 105777070080 : ℚ) = 107971/107602 by norm_num,
    logI, hp]
  rfl

theorem w1205_exact : logarithmicWidth 105777070080 106502553600 =
    ⟨8263244097465640771548,8263244097465640771615⟩ := by
  change logI (106502553600 / 105777070080 : ℚ) = _
  have hp := rationalPoint 54170 53801 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106502553600 / 105777070080 : ℚ) = 54170/53801 by norm_num,
    logI, hp]
  rfl

theorem w1206_exact : logarithmicWidth 105864314880 105986457600 =
    ⟨1394014310345041809966,1394014310345041810033⟩ := by
  change logI (105986457600 / 105864314880 : ℚ) = _
  have hp := rationalPoint 431260 430763 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105986457600 / 105864314880 : ℚ) = 431260/430763 by norm_num,
    logI, hp]
  rfl

theorem w1207_exact : logarithmicWidth 105867755520 105958440960 =
    ⟨1035112544139541016360,1035112544139541016425⟩ := by
  change logI (105958440960 / 105867755520 : ℚ) = _
  have hp := rationalPoint 431146 430777 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (105958440960 / 105867755520 : ℚ) = 431146/430777 by norm_num,
    logI, hp]
  rfl

theorem w1208_exact : logarithmicWidth 105958440960 106049126400 =
    ⟨1034227013031961797344,1034227013031961797409⟩ := by
  change logI (106049126400 / 105958440960 : ℚ) = _
  have hp := rationalPoint 431515 431146 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106049126400 / 105958440960 : ℚ) = 431515/431146 by norm_num,
    logI, hp]
  rfl

theorem w1209_exact : logarithmicWidth 105958440960 106139811840 =
    ⟨2067570008791956564684,2067570008791956564751⟩ := by
  change logI (106139811840 / 105958440960 : ℚ) = _
  have hp := rationalPoint 215942 215573 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106139811840 / 105958440960 : ℚ) = 215942/215573 by norm_num,
    logI, hp]
  rfl

theorem w1210_exact : logarithmicWidth 105986457600 106230743040 =
    ⟨2783215548232215370964,2783215548232215371031⟩ := by
  change logI (106230743040 / 105986457600 : ℚ) = _
  have hp := rationalPoint 216127 215630 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106230743040 / 105986457600 : ℚ) = 216127/215630 by norm_num,
    logI, hp]
  rfl

theorem w1211_exact : logarithmicWidth 105986457600 106475028480 =
    ⟨5560038231536585394020,5560038231536585394085⟩ := by
  change logI (106475028480 / 105986457600 : ℚ) = _
  have hp := rationalPoint 108312 107815 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106475028480 / 105986457600 : ℚ) = 108312/107815 by norm_num,
    logI, hp]
  rfl

theorem w1212_exact : logarithmicWidth 106049126400 106139811840 =
    ⟨1033342995759994767338,1033342995759994767405⟩ := by
  change logI (106139811840 / 106049126400 : ℚ) = _
  have hp := rationalPoint 431884 431515 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106139811840 / 106049126400 : ℚ) = 431884/431515 by norm_num,
    logI, hp]
  rfl

theorem w1213_exact : logarithmicWidth 106139811840 106230497280 =
    ⟨1032460488445050233628,1032460488445050233693⟩ := by
  change logI (106230497280 / 106139811840 : ℚ) = _
  have hp := rationalPoint 432253 431884 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106230497280 / 106139811840 : ℚ) = 432253/431884 by norm_num,
    logI, hp]
  rfl

theorem w1214_exact : logarithmicWidth 106139811840 106321182720 =
    ⟨2064039975666827182290,2064039975666827182355⟩ := by
  change logI (106321182720 / 106139811840 : ℚ) = _
  have hp := rationalPoint 216311 215942 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106321182720 / 106139811840 : ℚ) = 216311/215942 by norm_num,
    logI, hp]
  rfl

theorem w1215_exact : logarithmicWidth 106139811840 106502553600 =
    ⟨4124561951559525904210,4124561951559525904277⟩ := by
  change logI (106502553600 / 106139811840 : ℚ) = _
  have hp := rationalPoint 108340 107971 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106502553600 / 106139811840 : ℚ) = 108340/107971 by norm_num,
    logI, hp]
  rfl

theorem w1216_exact : logarithmicWidth 106230497280 106321182720 =
    ⟨1031579487221776948656,1031579487221776948723⟩ := by
  change logI (106321182720 / 106230497280 : ℚ) = _
  have hp := rationalPoint 432622 432253 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106321182720 / 106230497280 : ℚ) = 432622/432253 by norm_num,
    logI, hp]
  rfl

theorem w1217_exact : logarithmicWidth 106230743040 106475028480 =
    ⟨2776822683304370023052,2776822683304370023117⟩ := by
  change logI (106475028480 / 106230743040 : ℚ) = _
  have hp := rationalPoint 216624 216127 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106475028480 / 106230743040 : ℚ) = 216624/216127 by norm_num,
    logI, hp]
  rfl

theorem w1218_exact : logarithmicWidth 106321182720 106411868160 =
    ⟨1030699988238005676160,1030699988238005676225⟩ := by
  change logI (106411868160 / 106321182720 : ℚ) = _
  have hp := rationalPoint 432991 432622 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106411868160 / 106321182720 : ℚ) = 432991/432622 by norm_num,
    logI, hp]
  rfl

theorem w1219_exact : logarithmicWidth 106321182720 106502553600 =
    ⟨2060521975892698721918,2060521975892698721983⟩ := by
  change logI (106502553600 / 106321182720 : ℚ) = _
  have hp := rationalPoint 216680 216311 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106502553600 / 106321182720 : ℚ) = 216680/216311 by norm_num,
    logI, hp]
  rfl

theorem w1220_exact : logarithmicWidth 106352885760 106475028480 =
    ⟨1387614069562123680506,1387614069562123680573⟩ := by
  change logI (106475028480 / 106352885760 : ℚ) = _
  have hp := rationalPoint 433248 432751 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106475028480 / 106352885760 : ℚ) = 433248/432751 by norm_num,
    logI, hp]
  rfl

theorem w1221_exact : logarithmicWidth 106411868160 106502553600 =
    ⟨1029821987654693045756,1029821987654693045821⟩ := by
  change logI (106502553600 / 106411868160 : ℚ) = _
  have hp := rationalPoint 433360 432991 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106502553600 / 106411868160 : ℚ) = 433360/432991 by norm_num,
    logI, hp]
  rfl

theorem w1222_exact : logarithmicWidth 106475028480 106719313920 =
    ⟨2770459119076708188876,2770459119076708188941⟩ := by
  change logI (106719313920 / 106475028480 : ℚ) = _
  have hp := rationalPoint 217121 216624 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106719313920 / 106475028480 : ℚ) = 217121/216624 by norm_num,
    logI, hp]
  rfl

theorem w1223_exact : logarithmicWidth 106475028480 106963599360 =
    ⟨5534583773643645853560,5534583773643645853627⟩ := by
  change logI (106963599360 / 106475028480 : ℚ) = _
  have hp := rationalPoint 108809 108312 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106963599360 / 106475028480 : ℚ) = 108809/108312 by norm_num,
    logI, hp]
  rfl

theorem w1224_exact : logarithmicWidth 106475028480 107452170240 =
    ⟨11043945094191071750028,11043945094191071750093⟩ := by
  change logI (107452170240 / 106475028480 : ℚ) = _
  have hp := rationalPoint 54653 54156 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107452170240 / 106475028480 : ℚ) = 54653/54156 by norm_num,
    logI, hp]
  rfl

theorem w1225_exact : logarithmicWidth 106475028480 108429312000 =
    ⟨21987912664576702315454,21987912664576702315521⟩ := by
  change logI (108429312000 / 106475028480 : ℚ) = _
  have hp := rationalPoint 27575 27078 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108429312000 / 106475028480 : ℚ) = 27575/27078 by norm_num,
    logI, hp]
  rfl

theorem w1226_exact : logarithmicWidth 106475028480 110383595520 =
    ⟨43583043002816688870386,43583043002816688870451⟩ := by
  change logI (110383595520 / 106475028480 : ℚ) = _
  have hp := rationalPoint 14036 13539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 106475028480 : ℚ) = 14036/13539 by norm_num,
    logI, hp]
  rfl

theorem w1227_exact : logarithmicWidth 106502553600 106593239040 =
    ⟨1028945481645865694236,1028945481645865694303⟩ := by
  change logI (106593239040 / 106502553600 : ℚ) = _
  have hp := rationalPoint 433729 433360 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106593239040 / 106502553600 : ℚ) = 433729/433360 by norm_num,
    logI, hp]
  rfl

theorem w1228_exact : logarithmicWidth 106502553600 106683924480 =
    ⟨2057015948044430386140,2057015948044430386205⟩ := by
  change logI (106683924480 / 106502553600 : ℚ) = _
  have hp := rationalPoint 217049 216680 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106683924480 / 106502553600 : ℚ) = 217049/216680 by norm_num,
    logI, hp]
  rfl

theorem w1229_exact : logarithmicWidth 106502553600 106865295360 =
    ⟨4110537779158667361156,4110537779158667361221⟩ := by
  change logI (106865295360 / 106502553600 : ℚ) = _
  have hp := rationalPoint 108709 108340 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106865295360 / 106502553600 : ℚ) = 108709/108340 by norm_num,
    logI, hp]
  rfl

theorem w1230_exact : logarithmicWidth 106502553600 107228037120 =
    ⟨8207146431709333655140,8207146431709333655207⟩ := by
  change logI (107228037120 / 106502553600 : ℚ) = _
  have hp := rationalPoint 54539 54170 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107228037120 / 106502553600 : ℚ) = 54539/54170 by norm_num,
    logI, hp]
  rfl

theorem w1231_exact : logarithmicWidth 106549739520 108755681280 =
    ⟨24773303533306137528622,24773303533306137528689⟩ := by
  change logI (108755681280 / 106549739520 : ℚ) = _
  have hp := rationalPoint 27658 27097 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108755681280 / 106549739520 : ℚ) = 27658/27097 by norm_num,
    logI, hp]
  rfl

theorem w1232_exact : logarithmicWidth 106593239040 106683924480 =
    ⟨1028070466398564691898,1028070466398564691965⟩ := by
  change logI (106683924480 / 106593239040 : ℚ) = _
  have hp := rationalPoint 434098 433729 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106683924480 / 106593239040 : ℚ) = 434098/433729 by norm_num,
    logI, hp]
  rfl

theorem w1233_exact : logarithmicWidth 106683924480 106774609920 =
    ⟨1027196938112790252162,1027196938112790252227⟩ := by
  change logI (106774609920 / 106683924480 : ℚ) = _
  have hp := rationalPoint 434467 434098 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106774609920 / 106683924480 : ℚ) = 434467/434098 by norm_num,
    logI, hp]
  rfl

theorem w1234_exact : logarithmicWidth 106683924480 106865295360 =
    ⟨2053521831114236975014,2053521831114236975079⟩ := by
  change logI (106865295360 / 106683924480 : ℚ) = _
  have hp := rationalPoint 217418 217049 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106865295360 / 106683924480 : ℚ) = 217418/217049 by norm_num,
    logI, hp]
  rfl

theorem w1235_exact : logarithmicWidth 106719313920 106963599360 =
    ⟨2764124654566937664676,2764124654566937664743⟩ := by
  change logI (106963599360 / 106719313920 : ℚ) = _
  have hp := rationalPoint 217618 217121 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106963599360 / 106719313920 : ℚ) = 217618/217121 by norm_num,
    logI, hp]
  rfl

theorem w1236_exact : logarithmicWidth 106774609920 106865295360 =
    ⟨1026324893001446722846,1026324893001446722911⟩ := by
  change logI (106865295360 / 106774609920 : ℚ) = _
  have hp := rationalPoint 434836 434467 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106865295360 / 106774609920 : ℚ) = 434836/434467 by norm_num,
    logI, hp]
  rfl

theorem w1237_exact : logarithmicWidth 106841456640 106963599360 =
    ⟨1381272330151535046724,1381272330151535046789⟩ := by
  change logI (106963599360 / 106841456640 : ℚ) = _
  have hp := rationalPoint 435236 434739 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106963599360 / 106841456640 : ℚ) = 435236/434739 by norm_num,
    logI, hp]
  rfl

theorem w1238_exact : logarithmicWidth 106865295360 106955980800 =
    ⟨1025454327290287857396,1025454327290287857461⟩ := by
  change logI (106955980800 / 106865295360 : ℚ) = _
  have hp := rationalPoint 435205 434836 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (106955980800 / 106865295360 : ℚ) = 435205/434836 by norm_num,
    logI, hp]
  rfl

theorem w1239_exact : logarithmicWidth 106865295360 107046666240 =
    ⟨2050039564508150221824,2050039564508150221889⟩ := by
  change logI (107046666240 / 106865295360 : ℚ) = _
  have hp := rationalPoint 217787 217418 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107046666240 / 106865295360 : ℚ) = 217787/217418 by norm_num,
    logI, hp]
  rfl

theorem w1240_exact : logarithmicWidth 106865295360 107228037120 =
    ⟨4096608652550666293978,4096608652550666294043⟩ := by
  change logI (107228037120 / 106865295360 : ℚ) = _
  have hp := rationalPoint 109078 108709 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107228037120 / 106865295360 : ℚ) = 109078/108709 by norm_num,
    logI, hp]
  rfl

theorem w1241_exact : logarithmicWidth 106955980800 107046666240 =
    ⟨1024585237217862364422,1024585237217862364489⟩ := by
  change logI (107046666240 / 106955980800 : ℚ) = _
  have hp := rationalPoint 435574 435205 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107046666240 / 106955980800 : ℚ) = 435574/435205 by norm_num,
    logI, hp]
  rfl

theorem w1242_exact : logarithmicWidth 106963599360 107207884800 =
    ⟨2757819090626704310764,2757819090626704310831⟩ := by
  change logI (107207884800 / 106963599360 : ℚ) = _
  have hp := rationalPoint 218115 217618 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107207884800 / 106963599360 : ℚ) = 218115/217618 by norm_num,
    logI, hp]
  rfl

theorem w1243_exact : logarithmicWidth 106963599360 107452170240 =
    ⟨5509361320547425896464,5509361320547425896531⟩ := by
  change logI (107452170240 / 106963599360 : ℚ) = _
  have hp := rationalPoint 109306 108809 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107452170240 / 106963599360 : ℚ) = 109306/108809 by norm_num,
    logI, hp]
  rfl

theorem w1244_exact : logarithmicWidth 107046666240 107137351680 =
    ⟨1023717619035459733880,1023717619035459733945⟩ := by
  change logI (107137351680 / 107046666240 : ℚ) = _
  have hp := rationalPoint 435943 435574 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107137351680 / 107046666240 : ℚ) = 435943/435574 by norm_num,
    logI, hp]
  rfl

theorem w1245_exact : logarithmicWidth 107046666240 107228037120 =
    ⟨2046569088042516072150,2046569088042516072215⟩ := by
  change logI (107228037120 / 107046666240 : ℚ) = _
  have hp := rationalPoint 218156 217787 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107228037120 / 107046666240 : ℚ) = 218156/217787 by norm_num,
    logI, hp]
  rfl

theorem w1246_exact : logarithmicWidth 107137351680 107228037120 =
    ⟨1022851469007056338262,1022851469007056338329⟩ := by
  change logI (107228037120 / 107137351680 : ℚ) = _
  have hp := rationalPoint 436312 435943 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107228037120 / 107137351680 : ℚ) = 436312/435943 by norm_num,
    logI, hp]
  rfl

theorem w1247_exact : logarithmicWidth 107207884800 107452170240 =
    ⟨2751542229920721585694,2751542229920721585761⟩ := by
  change logI (107452170240 / 107207884800 : ℚ) = _
  have hp := rationalPoint 218612 218115 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107452170240 / 107207884800 : ℚ) = 218612/218115 by norm_num,
    logI, hp]
  rfl

theorem w1248_exact : logarithmicWidth 107228037120 107318722560 =
    ⟨1021986783409261807196,1021986783409261807261⟩ := by
  change logI (107318722560 / 107228037120 : ℚ) = _
  have hp := rationalPoint 436681 436312 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107318722560 / 107228037120 : ℚ) = 436681/436312 by norm_num,
    logI, hp]
  rfl

theorem w1249_exact : logarithmicWidth 107228037120 107409408000 =
    ⟨2043110341940527480970,2043110341940527481035⟩ := by
  change logI (107409408000 / 107228037120 : ℚ) = _
  have hp := rationalPoint 218525 218156 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107409408000 / 107228037120 : ℚ) = 218525/218156 by norm_num,
    logI, hp]
  rfl

theorem w1250_exact : logarithmicWidth 107228037120 107590778880 =
    ⟨4082773608769319789402,4082773608769319789469⟩ := by
  change logI (107590778880 / 107228037120 : ℚ) = _
  have hp := rationalPoint 109447 109078 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107590778880 / 107228037120 : ℚ) = 109447/109078 by norm_num,
    logI, hp]
  rfl

theorem w1251_exact : logarithmicWidth 107228037120 107953520640 =
    ⟨8151805306582493635158,8151805306582493635225⟩ := by
  change logI (107953520640 / 107228037120 : ℚ) = _
  have hp := rationalPoint 54908 54539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107953520640 / 107228037120 : ℚ) = 54908/54539 by norm_num,
    logI, hp]
  rfl

theorem w1252_exact : logarithmicWidth 107318722560 107409408000 =
    ⟨1021123558531265673772,1021123558531265673837⟩ := by
  change logI (107409408000 / 107318722560 : ℚ) = _
  have hp := rationalPoint 437050 436681 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107409408000 / 107318722560 : ℚ) = 437050/436681 by norm_num,
    logI, hp]
  rfl

theorem w1253_exact : logarithmicWidth 107330027520 107452170240 =
    ⟨1374988293664996641252,1374988293664996641319⟩ := by
  change logI (107452170240 / 107330027520 : ℚ) = _
  have hp := rationalPoint 437224 436727 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107452170240 / 107330027520 : ℚ) = 437224/436727 by norm_num,
    logI, hp]
  rfl

theorem w1254_exact : logarithmicWidth 107409408000 107500093440 =
    ⟨1020261790674784291094,1020261790674784291159⟩ := by
  change logI (107500093440 / 107409408000 : ℚ) = _
  have hp := rationalPoint 437419 437050 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107500093440 / 107409408000 : ℚ) = 437419/437050 by norm_num,
    logI, hp]
  rfl

theorem w1255_exact : logarithmicWidth 107409408000 107590778880 =
    ⟨2039663266828792308428,2039663266828792308495⟩ := by
  change logI (107590778880 / 107409408000 : ℚ) = _
  have hp := rationalPoint 218894 218525 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107590778880 / 107409408000 : ℚ) = 218894/218525 by norm_num,
    logI, hp]
  rfl

theorem w1256_exact : logarithmicWidth 107452170240 107696455680 =
    ⟨2745293876906184443888,2745293876906184443953⟩ := by
  change logI (107696455680 / 107452170240 : ℚ) = _
  have hp := rationalPoint 219109 218612 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107696455680 / 107452170240 : ℚ) = 219109/218612 by norm_num,
    logI, hp]
  rfl

theorem w1257_exact : logarithmicWidth 107452170240 107940741120 =
    ⟨5484367714718647530484,5484367714718647530551⟩ := by
  change logI (107940741120 / 107452170240 : ℚ) = _
  have hp := rationalPoint 109803 109306 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107940741120 / 107452170240 : ℚ) = 109803/109306 by norm_num,
    logI, hp]
  rfl

theorem w1258_exact : logarithmicWidth 107452170240 108429312000 =
    ⟨10943967570385630565422,10943967570385630565487⟩ := by
  change logI (108429312000 / 107452170240 : ℚ) = _
  have hp := rationalPoint 55150 54653 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108429312000 / 107452170240 : ℚ) = 55150/54653 by norm_num,
    logI, hp]
  rfl

theorem w1259_exact : logarithmicWidth 107500093440 107590778880 =
    ⟨1019401476154008017332,1019401476154008017397⟩ := by
  change logI (107590778880 / 107500093440 : ℚ) = _
  have hp := rationalPoint 437788 437419 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107590778880 / 107500093440 : ℚ) = 437788/437419 by norm_num,
    logI, hp]
  rfl

theorem w1260_exact : logarithmicWidth 107590778880 107681464320 =
    ⟨1018542611295548667824,1018542611295548667891⟩ := by
  change logI (107681464320 / 107590778880 : ℚ) = _
  have hp := rationalPoint 438157 437788 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107681464320 / 107590778880 : ℚ) = 438157/437788 by norm_num,
    logI, hp]
  rfl

theorem w1261_exact : logarithmicWidth 107590778880 107772149760 =
    ⟨2036227803733935900366,2036227803733935900431⟩ := by
  change logI (107772149760 / 107590778880 : ℚ) = _
  have hp := rationalPoint 219263 218894 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107772149760 / 107590778880 : ℚ) = 219263/218894 by norm_num,
    logI, hp]
  rfl

theorem w1262_exact : logarithmicWidth 107590778880 107953520640 =
    ⟨4069031697813173845750,4069031697813173845817⟩ := by
  change logI (107953520640 / 107590778880 : ℚ) = _
  have hp := rationalPoint 109816 109447 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107953520640 / 107590778880 : ℚ) = 109816/109447 by norm_num,
    logI, hp]
  rfl

theorem w1263_exact : logarithmicWidth 107681464320 107772149760 =
    ⟨1017685192438387232536,1017685192438387232603⟩ := by
  change logI (107772149760 / 107681464320 : ℚ) = _
  have hp := rationalPoint 438526 438157 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107772149760 / 107681464320 : ℚ) = 438526/438157 by norm_num,
    logI, hp]
  rfl

theorem w1264_exact : logarithmicWidth 107696455680 107940741120 =
    ⟨2739073837812463086596,2739073837812463086663⟩ := by
  change logI (107940741120 / 107696455680 : ℚ) = _
  have hp := rationalPoint 219606 219109 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107940741120 / 107696455680 : ℚ) = 219606/219109 by norm_num,
    logI, hp]
  rfl

theorem w1265_exact : logarithmicWidth 107772149760 107862835200 =
    ⟨1016829215933821857406,1016829215933821857473⟩ := by
  change logI (107862835200 / 107772149760 : ℚ) = _
  have hp := rationalPoint 438895 438526 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107862835200 / 107772149760 : ℚ) = 438895/438526 by norm_num,
    logI, hp]
  rfl

theorem w1266_exact : logarithmicWidth 107772149760 107953520640 =
    ⟨2032803894079237945382,2032803894079237945447⟩ := by
  change logI (107953520640 / 107772149760 : ℚ) = _
  have hp := rationalPoint 219632 219263 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107953520640 / 107772149760 : ℚ) = 219632/219263 by norm_num,
    logI, hp]
  rfl

theorem w1267_exact : logarithmicWidth 107818598400 107940741120 =
    ⟨1368761176118448065018,1368761176118448065085⟩ := by
  change logI (107940741120 / 107818598400 : ℚ) = _
  have hp := rationalPoint 439212 438715 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107940741120 / 107818598400 : ℚ) = 439212/438715 by norm_num,
    logI, hp]
  rfl

theorem w1268_exact : logarithmicWidth 107862835200 107953520640 =
    ⟨1015974678145416087972,1015974678145416088037⟩ := by
  change logI (107953520640 / 107862835200 : ℚ) = _
  have hp := rationalPoint 439264 438895 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (107953520640 / 107862835200 : ℚ) = 439264/438895 by norm_num,
    logI, hp]
  rfl

theorem w1269_exact : logarithmicWidth 107940741120 108185026560 =
    ⟨2732881920621072137896,2732881920621072137963⟩ := by
  change logI (108185026560 / 107940741120 : ℚ) = _
  have hp := rationalPoint 220103 219606 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108185026560 / 107940741120 : ℚ) = 220103/219606 by norm_num,
    logI, hp]
  rfl

theorem w1270_exact : logarithmicWidth 107940741120 108429312000 =
    ⟨5459599855666983034934,5459599855666983034999⟩ := by
  change logI (108429312000 / 107940741120 : ℚ) = _
  have hp := rationalPoint 110300 109803 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108429312000 / 107940741120 : ℚ) = 110300/109803 by norm_num,
    logI, hp]
  rfl

theorem w1271_exact : logarithmicWidth 107953520640 108044206080 =
    ⟨1015121575448947373758,1015121575448947373825⟩ := by
  change logI (108044206080 / 107953520640 : ℚ) = _
  have hp := rationalPoint 439633 439264 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108044206080 / 107953520640 : ℚ) = 439633/439264 by norm_num,
    logI, hp]
  rfl

theorem w1272_exact : logarithmicWidth 107953520640 108134891520 =
    ⟨2029391479681303205658,2029391479681303205725⟩ := by
  change logI (108134891520 / 107953520640 : ℚ) = _
  have hp := rationalPoint 220001 219632 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108134891520 / 107953520640 : ℚ) = 220001/219632 by norm_num,
    logI, hp]
  rfl

theorem w1273_exact : logarithmicWidth 107953520640 108316262400 =
    ⟨4055381982428068929838,4055381982428068929905⟩ := by
  change logI (108316262400 / 107953520640 : ℚ) = _
  have hp := rationalPoint 110185 109816 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108316262400 / 107953520640 : ℚ) = 110185/109816 by norm_num,
    logI, hp]
  rfl

theorem w1274_exact : logarithmicWidth 107953520640 108679004160 =
    ⟨8097205520322116604592,8097205520322116604659⟩ := by
  change logI (108679004160 / 107953520640 : ℚ) = _
  have hp := rationalPoint 55277 54908 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108679004160 / 107953520640 : ℚ) = 55277/54908 by norm_num,
    logI, hp]
  rfl

theorem w1275_exact : logarithmicWidth 108044206080 108134891520 =
    ⟨1014269904232355831894,1014269904232355831959⟩ := by
  change logI (108134891520 / 108044206080 : ℚ) = _
  have hp := rationalPoint 440002 439633 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108134891520 / 108044206080 : ℚ) = 440002/439633 by norm_num,
    logI, hp]
  rfl

theorem w1276_exact : logarithmicWidth 108134891520 108225576960 =
    ⟨1013419660895693268412,1013419660895693268477⟩ := by
  change logI (108225576960 / 108134891520 : ℚ) = _
  have hp := rationalPoint 440371 440002 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108225576960 / 108134891520 : ℚ) = 440371/440002 by norm_num,
    logI, hp]
  rfl

theorem w1277_exact : logarithmicWidth 108134891520 108316262400 =
    ⟨2025990502746765724176,2025990502746765724243⟩ := by
  change logI (108316262400 / 108134891520 : ℚ) = _
  have hp := rationalPoint 220370 220001 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108316262400 / 108134891520 : ℚ) = 220370/220001 by norm_num,
    logI, hp]
  rfl

theorem w1278_exact : logarithmicWidth 108185026560 108429312000 =
    ⟨2726717935045910897034,2726717935045910897101⟩ := by
  change logI (108429312000 / 108185026560 : ℚ) = _
  have hp := rationalPoint 220600 220103 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108429312000 / 108185026560 : ℚ) = 220600/220103 by norm_num,
    logI, hp]
  rfl

theorem w1279_exact : logarithmicWidth 108225576960 108316262400 =
    ⟨1012570841851072455760,1012570841851072455827⟩ := by
  change logI (108316262400 / 108225576960 : ℚ) = _
  have hp := rationalPoint 440740 440371 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108316262400 / 108225576960 : ℚ) = 440740/440371 by norm_num,
    logI, hp]
  rfl

theorem w1280_exact : logarithmicWidth 108307169280 108429312000 =
    ⟨1362590207665992817644,1362590207665992817709⟩ := by
  change logI (108429312000 / 108307169280 : ℚ) = _
  have hp := rationalPoint 441200 440703 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108429312000 / 108307169280 : ℚ) = 441200/440703 by norm_num,
    logI, hp]
  rfl

theorem w1281_exact : logarithmicWidth 108316262400 108406947840 =
    ⟨1011723443522616665008,1011723443522616665073⟩ := by
  change logI (108406947840 / 108316262400 : ℚ) = _
  have hp := rationalPoint 441109 440740 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108406947840 / 108316262400 : ℚ) = 441109/440740 by norm_num,
    logI, hp]
  rfl

theorem w1282_exact : logarithmicWidth 108316262400 108497633280 =
    ⟨2022600905869026116236,2022600905869026116301⟩ := by
  change logI (108497633280 / 108316262400 : ℚ) = _
  have hp := rationalPoint 220739 220370 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108497633280 / 108316262400 : ℚ) = 220739/220370 by norm_num,
    logI, hp]
  rfl

theorem w1283_exact : logarithmicWidth 108316262400 108679004160 =
    ⟨4041823537894047674748,4041823537894047674815⟩ := by
  change logI (108679004160 / 108316262400 : ℚ) = _
  have hp := rationalPoint 110554 110185 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108679004160 / 108316262400 : ℚ) = 110554/110185 by norm_num,
    logI, hp]
  rfl

theorem w1284_exact : logarithmicWidth 108406947840 108497633280 =
    ⟨1010877462346409451226,1010877462346409451291⟩ := by
  change logI (108497633280 / 108406947840 : ℚ) = _
  have hp := rationalPoint 441478 441109 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108497633280 / 108406947840 : ℚ) = 441478/441109 by norm_num,
    logI, hp]
  rfl

theorem w1285_exact : logarithmicWidth 108429312000 108673597440 =
    ⟨2720581692513770396984,2720581692513770397051⟩ := by
  change logI (108673597440 / 108429312000 : ℚ) = _
  have hp := rationalPoint 221097 220600 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108673597440 / 108429312000 : ℚ) = 221097/220600 by norm_num,
    logI, hp]
  rfl

theorem w1286_exact : logarithmicWidth 108429312000 108917882880 =
    ⟨5435054698658873472612,5435054698658873472677⟩ := by
  change logI (108917882880 / 108429312000 : ℚ) = _
  have hp := rationalPoint 110797 110300 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108917882880 / 108429312000 : ℚ) = 110797/110300 by norm_num,
    logI, hp]
  rfl

theorem w1287_exact : logarithmicWidth 108429312000 109406453760 =
    ⟨10845783952128652600778,10845783952128652600843⟩ := by
  change logI (109406453760 / 108429312000 : ℚ) = _
  have hp := rationalPoint 55647 55150 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109406453760 / 108429312000 : ℚ) = 55647/55150 by norm_num,
    logI, hp]
  rfl

theorem w1288_exact : logarithmicWidth 108429312000 110383595520 =
    ⟨21595130338239986554928,21595130338239986554993⟩ := by
  change logI (110383595520 / 108429312000 : ℚ) = _
  have hp := rationalPoint 28072 27575 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110383595520 / 108429312000 : ℚ) = 28072/27575 by norm_num,
    logI, hp]
  rfl

theorem w1289_exact : logarithmicWidth 108497633280 108588318720 =
    ⟨1010032894770444690620,1010032894770444690687⟩ := by
  change logI (108588318720 / 108497633280 : ℚ) = _
  have hp := rationalPoint 441847 441478 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108588318720 / 108497633280 : ℚ) = 441847/441478 by norm_num,
    logI, hp]
  rfl

theorem w1290_exact : logarithmicWidth 108497633280 108679004160 =
    ⟨2019222632025021558508,2019222632025021558575⟩ := by
  change logI (108679004160 / 108497633280 : ℚ) = _
  have hp := rationalPoint 221108 220739 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108679004160 / 108497633280 : ℚ) = 221108/220739 by norm_num,
    logI, hp]
  rfl

theorem w1291_exact : logarithmicWidth 108588318720 108679004160 =
    ⟨1009189737254576867886,1009189737254576867951⟩ := by
  change logI (108679004160 / 108588318720 : ℚ) = _
  have hp := rationalPoint 442216 441847 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108679004160 / 108588318720 : ℚ) = 442216/441847 by norm_num,
    logI, hp]
  rfl

theorem w1292_exact : logarithmicWidth 108673597440 108917882880 =
    ⟨2714473006145103075624,2714473006145103075689⟩ := by
  change logI (108917882880 / 108673597440 : ℚ) = _
  have hp := rationalPoint 221594 221097 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108917882880 / 108673597440 : ℚ) = 221594/221097 by norm_num,
    logI, hp]
  rfl

theorem w1293_exact : logarithmicWidth 108679004160 108769689600 =
    ⟨1008347986270471612372,1008347986270471612439⟩ := by
  change logI (108769689600 / 108679004160 : ℚ) = _
  have hp := rationalPoint 442585 442216 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108769689600 / 108679004160 : ℚ) = 442585/442216 by norm_num,
    logI, hp]
  rfl

theorem w1294_exact : logarithmicWidth 108679004160 108860375040 =
    ⟨2015855624572028093934,2015855624572028093999⟩ := by
  change logI (108860375040 / 108679004160 : ℚ) = _
  have hp := rationalPoint 221477 221108 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108860375040 / 108679004160 : ℚ) = 221477/221108 by norm_num,
    logI, hp]
  rfl

theorem w1295_exact : logarithmicWidth 108679004160 109041745920 =
    ⟨4028355451816522969826,4028355451816522969893⟩ := by
  change logI (109041745920 / 108679004160 : ℚ) = _
  have hp := rationalPoint 110923 110554 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109041745920 / 108679004160 : ℚ) = 110923/110554 by norm_num,
    logI, hp]
  rfl

theorem w1296_exact : logarithmicWidth 108679004160 109404487680 =
    ⟨8043332275738130367430,8043332275738130367495⟩ := by
  change logI (109404487680 / 108679004160 : ℚ) = _
  have hp := rationalPoint 55646 55277 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109404487680 / 108679004160 : ℚ) = 55646/55277 by norm_num,
    logI, hp]
  rfl

theorem w1297_exact : logarithmicWidth 108755681280 110961623040 =
    ⟨24275826329231886506272,24275826329231886506337⟩ := by
  change logI (110961623040 / 108755681280 : ℚ) = _
  have hp := rationalPoint 28219 27658 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (110961623040 / 108755681280 : ℚ) = 28219/27658 by norm_num,
    logI, hp]
  rfl

theorem w1298_exact : logarithmicWidth 108755681280 113167564800 =
    ⟨48073762626062401032082,48073762626062401032149⟩ := by
  change logI (113167564800 / 108755681280 : ℚ) = _
  have hp := rationalPoint 14390 13829 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (113167564800 / 108755681280 : ℚ) = 14390/13829 by norm_num,
    logI, hp]
  rfl

theorem w1299_exact : logarithmicWidth 108769689600 108860375040 =
    ⟨1007507638301556481558,1007507638301556481625⟩ := by
  change logI (108860375040 / 108769689600 : ℚ) = _
  have hp := rationalPoint 442954 442585 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108860375040 / 108769689600 : ℚ) = 442954/442585 by norm_num,
    logI, hp]
  rfl

theorem w1300_exact : logarithmicWidth 108795740160 108917882880 =
    ⟨1356474632282623729196,1356474632282623729263⟩ := by
  change logI (108917882880 / 108795740160 : ℚ) = _
  have hp := rationalPoint 443188 442691 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108917882880 / 108795740160 : ℚ) = 443188/442691 by norm_num,
    logI, hp]
  rfl

theorem w1301_exact : logarithmicWidth 108860375040 108951060480 =
    ⟨1006668689842971990454,1006668689842971990521⟩ := by
  change logI (108951060480 / 108860375040 : ℚ) = _
  have hp := rationalPoint 443323 442954 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (108951060480 / 108860375040 : ℚ) = 443323/442954 by norm_num,
    logI, hp]
  rfl

theorem w1302_exact : logarithmicWidth 108860375040 109041745920 =
    ⟨2012499827244494875886,2012499827244494875953⟩ := by
  change logI (109041745920 / 108860375040 : ℚ) = _
  have hp := rationalPoint 221846 221477 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109041745920 / 108860375040 : ℚ) = 221846/221477 by norm_num,
    logI, hp]
  rfl

theorem w1303_exact : logarithmicWidth 108917882880 109040025600 =
    ⟨1354954306298025969316,1354954306298025969381⟩ := by
  change logI (109040025600 / 108917882880 : ℚ) = _
  have hp := rationalPoint 443685 443188 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109040025600 / 108917882880 : ℚ) = 443685/443188 by norm_num,
    logI, hp]
  rfl

theorem w1304_exact : logarithmicWidth 108917882880 109162168320 =
    ⟨2708391690735050941150,2708391690735050941217⟩ := by
  change logI (109162168320 / 108917882880 : ℚ) = _
  have hp := rationalPoint 222091 221594 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109162168320 / 108917882880 : ℚ) = 222091/221594 by norm_num,
    logI, hp]
  rfl

theorem w1305_exact : logarithmicWidth 108917882880 109406453760 =
    ⟨5410729253469779128162,5410729253469779128227⟩ := by
  change logI (109406453760 / 108917882880 : ℚ) = _
  have hp := rationalPoint 111294 110797 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109406453760 / 108917882880 : ℚ) = 111294/110797 by norm_num,
    logI, hp]
  rfl

theorem w1306_exact : logarithmicWidth 108951060480 109041745920 =
    ⟨1005831137401522885432,1005831137401522885497⟩ := by
  change logI (109041745920 / 108951060480 : ℚ) = _
  have hp := rationalPoint 443692 443323 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109041745920 / 108951060480 : ℚ) = 443692/443323 by norm_num,
    logI, hp]
  rfl

theorem w1307_exact : logarithmicWidth 109041745920 109132431360 =
    ⟨1004994977495629661128,1004994977495629661193⟩ := by
  change logI (109132431360 / 109041745920 : ℚ) = _
  have hp := rationalPoint 444061 443692 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109132431360 / 109041745920 : ℚ) = 444061/443692 by norm_num,
    logI, hp]
  rfl

theorem w1308_exact : logarithmicWidth 109041745920 109223116800 =
    ⟨2009155184150909980082,2009155184150909980147⟩ := by
  change logI (109223116800 / 109041745920 : ℚ) = _
  have hp := rationalPoint 222215 221846 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109223116800 / 109041745920 : ℚ) = 222215/221846 by norm_num,
    logI, hp]
  rfl

theorem w1309_exact : logarithmicWidth 109041745920 109404487680 =
    ⟨4014976823921607397602,4014976823921607397667⟩ := by
  change logI (109404487680 / 109041745920 : ℚ) = _
  have hp := rationalPoint 111292 110923 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109404487680 / 109041745920 : ℚ) = 111292/110923 by norm_num,
    logI, hp]
  rfl

theorem w1310_exact : logarithmicWidth 109132431360 109223116800 =
    ⟨1004160206655280318950,1004160206655280319017⟩ := by
  change logI (109223116800 / 109132431360 : ℚ) = _
  have hp := rationalPoint 444430 444061 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109223116800 / 109132431360 : ℚ) = 444430/444061 by norm_num,
    logI, hp]
  rfl

theorem w1311_exact : logarithmicWidth 109162168320 109406453760 =
    ⟨2702337562734728187012,2702337562734728187077⟩ := by
  change logI (109406453760 / 109162168320 : ℚ) = _
  have hp := rationalPoint 222588 222091 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (109406453760 / 109162168320 : ℚ) = 222588/222091 by norm_num,
    logI, hp]
  rfl

#print axioms w1184_exact
#print axioms w1185_exact
#print axioms w1186_exact
#print axioms w1187_exact
#print axioms w1188_exact
#print axioms w1189_exact
#print axioms w1190_exact
#print axioms w1191_exact
#print axioms w1192_exact
#print axioms w1193_exact
#print axioms w1194_exact
#print axioms w1195_exact
#print axioms w1196_exact
#print axioms w1197_exact
#print axioms w1198_exact
#print axioms w1199_exact
#print axioms w1200_exact
#print axioms w1201_exact
#print axioms w1202_exact
#print axioms w1203_exact
#print axioms w1204_exact
#print axioms w1205_exact
#print axioms w1206_exact
#print axioms w1207_exact
#print axioms w1208_exact
#print axioms w1209_exact
#print axioms w1210_exact
#print axioms w1211_exact
#print axioms w1212_exact
#print axioms w1213_exact
#print axioms w1214_exact
#print axioms w1215_exact
#print axioms w1216_exact
#print axioms w1217_exact
#print axioms w1218_exact
#print axioms w1219_exact
#print axioms w1220_exact
#print axioms w1221_exact
#print axioms w1222_exact
#print axioms w1223_exact
#print axioms w1224_exact
#print axioms w1225_exact
#print axioms w1226_exact
#print axioms w1227_exact
#print axioms w1228_exact
#print axioms w1229_exact
#print axioms w1230_exact
#print axioms w1231_exact
#print axioms w1232_exact
#print axioms w1233_exact
#print axioms w1234_exact
#print axioms w1235_exact
#print axioms w1236_exact
#print axioms w1237_exact
#print axioms w1238_exact
#print axioms w1239_exact
#print axioms w1240_exact
#print axioms w1241_exact
#print axioms w1242_exact
#print axioms w1243_exact
#print axioms w1244_exact
#print axioms w1245_exact
#print axioms w1246_exact
#print axioms w1247_exact
#print axioms w1248_exact
#print axioms w1249_exact
#print axioms w1250_exact
#print axioms w1251_exact
#print axioms w1252_exact
#print axioms w1253_exact
#print axioms w1254_exact
#print axioms w1255_exact
#print axioms w1256_exact
#print axioms w1257_exact
#print axioms w1258_exact
#print axioms w1259_exact
#print axioms w1260_exact
#print axioms w1261_exact
#print axioms w1262_exact
#print axioms w1263_exact
#print axioms w1264_exact
#print axioms w1265_exact
#print axioms w1266_exact
#print axioms w1267_exact
#print axioms w1268_exact
#print axioms w1269_exact
#print axioms w1270_exact
#print axioms w1271_exact
#print axioms w1272_exact
#print axioms w1273_exact
#print axioms w1274_exact
#print axioms w1275_exact
#print axioms w1276_exact
#print axioms w1277_exact
#print axioms w1278_exact
#print axioms w1279_exact
#print axioms w1280_exact
#print axioms w1281_exact
#print axioms w1282_exact
#print axioms w1283_exact
#print axioms w1284_exact
#print axioms w1285_exact
#print axioms w1286_exact
#print axioms w1287_exact
#print axioms w1288_exact
#print axioms w1289_exact
#print axioms w1290_exact
#print axioms w1291_exact
#print axioms w1292_exact
#print axioms w1293_exact
#print axioms w1294_exact
#print axioms w1295_exact
#print axioms w1296_exact
#print axioms w1297_exact
#print axioms w1298_exact
#print axioms w1299_exact
#print axioms w1300_exact
#print axioms w1301_exact
#print axioms w1302_exact
#print axioms w1303_exact
#print axioms w1304_exact
#print axioms w1305_exact
#print axioms w1306_exact
#print axioms w1307_exact
#print axioms w1308_exact
#print axioms w1309_exact
#print axioms w1310_exact
#print axioms w1311_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths1184To1311
