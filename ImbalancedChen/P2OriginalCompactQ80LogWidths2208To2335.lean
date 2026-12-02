import ImbalancedChen.P2OriginalCompactQ80Arithmetic
import Mathlib.Tactic.NormNum
import ImbalancedChen.P2OriginalCompactQ80FinalLeaf1932451

/-!
Exact source log32 certificate for immutable F031 width IDs 2208 through 2335.
Input-map SHA256: 4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e.
All inputs occur among the positive terminal leaves of the original 2M forest.
This is finite input arithmetic, not complete forest or compact endpoint closure.
-/
namespace ImbalancedChen.P2OriginalCompactQ80LogWidths2208To2335

open P2OriginalCompactQ80EncloserSourceOnly
open Certificates.P2HistoricQ80DefectLookup

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem rationalPoint (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    I80.point ((a : ℚ)/b) = ⟨a*scale/b,up (a*scale) b⟩ := by
  rw [P2OriginalCompactQ80ArithmeticSourceOnly.point_constructor_source,
    Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc]

theorem w2208_exact : logarithmicWidth 147129630720 148580597760 =
    ⟨11863814143681239688406,11863814143681239688473⟩ := by
  change logI (148580597760 / 147129630720 : ℚ) = _
  have hp := rationalPoint 37786 37417 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148580597760 / 147129630720 : ℚ) = 37786/37417 by norm_num,
    logI, hp]
  rfl

theorem w2209_exact : logarithmicWidth 147270696960 147514982400 =
    ⟨2003645794564607221202,2003645794564607221269⟩ := by
  change logI (147514982400 / 147270696960 : ℚ) = _
  have hp := rationalPoint 300120 299623 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147514982400 / 147270696960 : ℚ) = 300120/299623 by norm_num,
    logI, hp]
  rfl

theorem w2210_exact : logarithmicWidth 147311001600 147492372480 =
    ⟨1487526851458683900896,1487526851458683900961⟩ := by
  change logI (147492372480 / 147311001600 : ℚ) = _
  have hp := rationalPoint 300074 299705 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147492372480 / 147311001600 : ℚ) = 300074/299705 by norm_num,
    logI, hp]
  rfl

theorem w2211_exact : logarithmicWidth 147359662080 148462632960 =
    ⟨9014980793463850507530,9014980793463850507597⟩ := by
  change logI (148462632960 / 147359662080 : ℚ) = _
  have hp := rationalPoint 75512 74951 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148462632960 / 147359662080 : ℚ) = 75512/74951 by norm_num,
    logI, hp]
  rfl

theorem w2212_exact : logarithmicWidth 147492372480 147855114240 =
    ⟨2969573940748092353786,2969573940748092353851⟩ := by
  change logI (147855114240 / 147492372480 : ℚ) = _
  have hp := rationalPoint 150406 150037 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147855114240 / 147492372480 : ℚ) = 150406/150037 by norm_num,
    logI, hp]
  rfl

theorem w2213_exact : logarithmicWidth 147514982400 147759267840 =
    ⟨2000330492145522601500,2000330492145522601565⟩ := by
  change logI (147759267840 / 147514982400 : ℚ) = _
  have hp := rationalPoint 300617 300120 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (147759267840 / 147514982400 : ℚ) = 300617/300120 by norm_num,
    logI, hp]
  rfl

theorem w2214_exact : logarithmicWidth 147514982400 148003553280 =
    ⟨3997356634981760163086,3997356634981760163151⟩ := by
  change logI (148003553280 / 147514982400 : ℚ) = _
  have hp := rationalPoint 150557 150060 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148003553280 / 147514982400 : ℚ) = 150557/150060 by norm_num,
    logI, hp]
  rfl

theorem w2215_exact : logarithmicWidth 147514982400 148492124160 =
    ⟨7981539414568030561890,7981539414568030561957⟩ := by
  change logI (148492124160 / 147514982400 : ℚ) = _
  have hp := rationalPoint 75527 75030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148492124160 / 147514982400 : ℚ) = 75527/75030 by norm_num,
    logI, hp]
  rfl

theorem w2216_exact : logarithmicWidth 147514982400 149469265920 =
    ⟨15910728747324250234630,15910728747324250234697⟩ := by
  change logI (149469265920 / 147514982400 : ℚ) = _
  have hp := rationalPoint 38012 37515 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149469265920 / 147514982400 : ℚ) = 38012/37515 by norm_num,
    logI, hp]
  rfl

theorem w2217_exact : logarithmicWidth 147759267840 148003553280 =
    ⟨1997026142836237561580,1997026142836237561647⟩ := by
  change logI (148003553280 / 147759267840 : ℚ) = _
  have hp := rationalPoint 301114 300617 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148003553280 / 147759267840 : ℚ) = 301114/300617 by norm_num,
    logI, hp]
  rfl

theorem w2218_exact : logarithmicWidth 147855114240 148217856000 =
    ⟨2962297426744684409984,2962297426744684410049⟩ := by
  change logI (148217856000 / 147855114240 : ℚ) = _
  have hp := rationalPoint 150775 150406 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148217856000 / 147855114240 : ℚ) = 150775/150406 by norm_num,
    logI, hp]
  rfl

theorem w2219_exact : logarithmicWidth 147855114240 148580597760 =
    ⟨5917353912440134946050,5917353912440134946115⟩ := by
  change logI (148580597760 / 147855114240 : ℚ) = _
  have hp := rationalPoint 75572 75203 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148580597760 / 147855114240 : ℚ) = 75572/75203 by norm_num,
    logI, hp]
  rfl

theorem w2220_exact : logarithmicWidth 147911147520 148462632960 =
    ⟨4499087307695221604236,4499087307695221604303⟩ := by
  change logI (148462632960 / 147911147520 : ℚ) = _
  have hp := rationalPoint 151024 150463 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148462632960 / 147911147520 : ℚ) = 151024/150463 by norm_num,
    logI, hp]
  rfl

theorem w2221_exact : logarithmicWidth 148003553280 148247838720 =
    ⟨1993732692445863873398,1993732692445863873465⟩ := by
  change logI (148247838720 / 148003553280 : ℚ) = _
  have hp := rationalPoint 301611 301114 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148247838720 / 148003553280 : ℚ) = 301611/301114 by norm_num,
    logI, hp]
  rfl

theorem w2222_exact : logarithmicWidth 148003553280 148492124160 =
    ⟨3984182779586270398802,3984182779586270398869⟩ := by
  change logI (148492124160 / 148003553280 : ℚ) = _
  have hp := rationalPoint 151054 150557 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148492124160 / 148003553280 : ℚ) = 151054/150557 by norm_num,
    logI, hp]
  rfl

theorem w2223_exact : logarithmicWidth 148217856000 148580597760 =
    ⟨2955056485695450536062,2955056485695450536127⟩ := by
  change logI (148580597760 / 148217856000 : ℚ) = _
  have hp := rationalPoint 151144 150775 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148580597760 / 148217856000 : ℚ) = 151144/150775 by norm_num,
    logI, hp]
  rfl

theorem w2224_exact : logarithmicWidth 148247838720 148492124160 =
    ⟨1990450087140406525400,1990450087140406525465⟩ := by
  change logI (148492124160 / 148247838720 : ℚ) = _
  have hp := rationalPoint 302108 301611 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148492124160 / 148247838720 : ℚ) = 302108/301611 by norm_num,
    logI, hp]
  rfl

theorem w2225_exact : logarithmicWidth 148462632960 149565603840 =
    ⟨8948253207259230587406,8948253207259230587473⟩ := by
  change logI (149565603840 / 148462632960 : ℚ) = _
  have hp := rationalPoint 76073 75512 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149565603840 / 148462632960 : ℚ) = 76073/75512 by norm_num,
    logI, hp]
  rfl

theorem w2226_exact : logarithmicWidth 148462632960 150668574720 =
    ⟨17830759390693840769492,17830759390693840769559⟩ := by
  change logI (150668574720 / 148462632960 : ℚ) = _
  have hp := rationalPoint 38317 37756 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150668574720 / 148462632960 : ℚ) = 38317/37756 by norm_num,
    logI, hp]
  rfl

theorem w2227_exact : logarithmicWidth 148462632960 152874516480 =
    ⟨35402346274581998846030,35402346274581998846095⟩ := by
  change logI (152874516480 / 148462632960 : ℚ) = _
  have hp := rationalPoint 19439 18878 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152874516480 / 148462632960 : ℚ) = 19439/18878 by norm_num,
    logI, hp]
  rfl

theorem w2228_exact : logarithmicWidth 148462632960 157286400000 =
    ⟨69797393429040424766608,69797393429040424766673⟩ := by
  change logI (157286400000 / 148462632960 : ℚ) = _
  have hp := rationalPoint 10000 9439 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 148462632960 : ℚ) = 10000/9439 by norm_num,
    logI, hp]
  rfl

theorem w2229_exact : logarithmicWidth 148492124160 148736409600 =
    ⟨1987178273439830493546,1987178273439830493613⟩ := by
  change logI (148736409600 / 148492124160 : ℚ) = _
  have hp := rationalPoint 302605 302108 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148736409600 / 148492124160 : ℚ) = 302605/302108 by norm_num,
    logI, hp]
  rfl

theorem w2230_exact : logarithmicWidth 148492124160 148980695040 =
    ⟨3971095471654986887550,3971095471654986887615⟩ := by
  change logI (148980695040 / 148492124160 : ℚ) = _
  have hp := rationalPoint 151551 151054 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148980695040 / 148492124160 : ℚ) = 151551/151054 by norm_num,
    logI, hp]
  rfl

theorem w2231_exact : logarithmicWidth 148492124160 149469265920 =
    ⟨7929189332756219672734,7929189332756219672799⟩ := by
  change logI (149469265920 / 148492124160 : ℚ) = _
  have hp := rationalPoint 76024 75527 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149469265920 / 148492124160 : ℚ) = 76024/75527 by norm_num,
    logI, hp]
  rfl

theorem w2232_exact : logarithmicWidth 148580597760 148943339520 =
    ⟨2947850857376185739846,2947850857376185739911⟩ := by
  change logI (148943339520 / 148580597760 : ℚ) = _
  have hp := rationalPoint 151513 151144 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148943339520 / 148580597760 : ℚ) = 151513/151144 by norm_num,
    logI, hp]
  rfl

theorem w2233_exact : logarithmicWidth 148580597760 149306081280 =
    ⟨5888531141470829951880,5888531141470829951947⟩ := by
  change logI (149306081280 / 148580597760 : ℚ) = _
  have hp := rationalPoint 75941 75572 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149306081280 / 148580597760 : ℚ) = 75941/75572 by norm_num,
    logI, hp]
  rfl

theorem w2234_exact : logarithmicWidth 148580597760 150031564800 =
    ⟨11748518936482319300780,11748518936482319300845⟩ := by
  change logI (150031564800 / 148580597760 : ℚ) = _
  have hp := rationalPoint 38155 37786 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150031564800 / 148580597760 : ℚ) = 38155/37786 by norm_num,
    logI, hp]
  rfl

theorem w2235_exact : logarithmicWidth 148736409600 148980695040 =
    ⟨1983917198215156393996,1983917198215156394061⟩ := by
  change logI (148980695040 / 148736409600 : ℚ) = _
  have hp := rationalPoint 303102 302605 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (148980695040 / 148736409600 : ℚ) = 303102/302605 by norm_num,
    logI, hp]
  rfl

theorem w2236_exact : logarithmicWidth 148943339520 149306081280 =
    ⟨2940680284094644212028,2940680284094644212095⟩ := by
  change logI (149306081280 / 148943339520 : ℚ) = _
  have hp := rationalPoint 151882 151513 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149306081280 / 148943339520 : ℚ) = 151882/151513 by norm_num,
    logI, hp]
  rfl

theorem w2237_exact : logarithmicWidth 148980695040 149224980480 =
    ⟨1980666808685584686114,1980666808685584686179⟩ := by
  change logI (149224980480 / 148980695040 : ℚ) = _
  have hp := rationalPoint 303599 303102 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149224980480 / 148980695040 : ℚ) = 303599/303102 by norm_num,
    logI, hp]
  rfl

theorem w2238_exact : logarithmicWidth 148980695040 149469265920 =
    ⟨3958093861101232785184,3958093861101232785249⟩ := by
  change logI (149469265920 / 148980695040 : ℚ) = _
  have hp := rationalPoint 152048 151551 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149469265920 / 148980695040 : ℚ) = 152048/151551 by norm_num,
    logI, hp]
  rfl

theorem w2239_exact : logarithmicWidth 149014118400 149565603840 =
    ⟨4465847450829570768336,4465847450829570768401⟩ := by
  change logI (149565603840 / 149014118400 : ℚ) = _
  have hp := rationalPoint 152146 151585 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149565603840 / 149014118400 : ℚ) = 152146/151585 by norm_num,
    logI, hp]
  rfl

theorem w2240_exact : logarithmicWidth 149224980480 149469265920 =
    ⟨1977427052415648099064,1977427052415648099131⟩ := by
  change logI (149469265920 / 149224980480 : ℚ) = _
  have hp := rationalPoint 304096 303599 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149469265920 / 149224980480 : ℚ) = 304096/303599 by norm_num,
    logI, hp]
  rfl

theorem w2241_exact : logarithmicWidth 149306081280 149668823040 =
    ⟨2933544510659819354776,2933544510659819354841⟩ := by
  change logI (149668823040 / 149306081280 : ℚ) = _
  have hp := rationalPoint 152251 151882 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149668823040 / 149306081280 : ℚ) = 152251/151882 by norm_num,
    logI, hp]
  rfl

theorem w2242_exact : logarithmicWidth 149306081280 150031564800 =
    ⟨5859987795011489348894,5859987795011489348961⟩ := by
  change logI (150031564800 / 149306081280 : ℚ) = _
  have hp := rationalPoint 76310 75941 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150031564800 / 149306081280 : ℚ) = 76310/75941 by norm_num,
    logI, hp]
  rfl

theorem w2243_exact : logarithmicWidth 149469265920 149713551360 =
    ⟨1974197877312391959222,1974197877312391959287⟩ := by
  change logI (149713551360 / 149469265920 : ℚ) = _
  have hp := rationalPoint 304593 304096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149713551360 / 149469265920 : ℚ) = 304593/304096 by norm_num,
    logI, hp]
  rfl

theorem w2244_exact : logarithmicWidth 149469265920 149957836800 =
    ⟨3945177108934974059284,3945177108934974059349⟩ := by
  change logI (149957836800 / 149469265920 : ℚ) = _
  have hp := rationalPoint 152545 152048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149957836800 / 149469265920 : ℚ) = 152545/152048 by norm_num,
    logI, hp]
  rfl

theorem w2245_exact : logarithmicWidth 149469265920 150446407680 =
    ⟨7877521496017319218926,7877521496017319218991⟩ := by
  change logI (150446407680 / 149469265920 : ℚ) = _
  have hp := rationalPoint 76521 76024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150446407680 / 149469265920 : ℚ) = 76521/76024 by norm_num,
    logI, hp]
  rfl

theorem w2246_exact : logarithmicWidth 149469265920 151423549440 =
    ⟨15704044149771012243688,15704044149771012243753⟩ := by
  change logI (151423549440 / 149469265920 : ℚ) = _
  have hp := rationalPoint 38509 38012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151423549440 / 149469265920 : ℚ) = 38509/38012 by norm_num,
    logI, hp]
  rfl

theorem w2247_exact : logarithmicWidth 149469265920 153377832960 =
    ⟨31206704690099425473434,31206704690099425473499⟩ := by
  change logI (153377832960 / 149469265920 : ℚ) = _
  have hp := rationalPoint 19503 19006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153377832960 / 149469265920 : ℚ) = 19503/19006 by norm_num,
    logI, hp]
  rfl

theorem w2248_exact : logarithmicWidth 149469265920 157286400000 =
    ⟨61628082176067082799906,61628082176067082799971⟩ := by
  change logI (157286400000 / 149469265920 : ℚ) = _
  have hp := rationalPoint 10000 9503 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 149469265920 : ℚ) = 10000/9503 by norm_num,
    logI, hp]
  rfl

theorem w2249_exact : logarithmicWidth 149565603840 150668574720 =
    ⟨8882506183434610182082,8882506183434610182149⟩ := by
  change logI (150668574720 / 149565603840 : ℚ) = _
  have hp := rationalPoint 76634 76073 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150668574720 / 149565603840 : ℚ) = 76634/76073 by norm_num,
    logI, hp]
  rfl

theorem w2250_exact : logarithmicWidth 149668823040 150031564800 =
    ⟨2926443284351669994116,2926443284351669994181⟩ := by
  change logI (150031564800 / 149668823040 : ℚ) = _
  have hp := rationalPoint 152620 152251 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150031564800 / 149668823040 : ℚ) = 152620/152251 by norm_num,
    logI, hp]
  rfl

theorem w2251_exact : logarithmicWidth 149713551360 149957836800 =
    ⟨1970979231622582100056,1970979231622582100123⟩ := by
  change logI (149957836800 / 149713551360 : ℚ) = _
  have hp := rationalPoint 305090 304593 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (149957836800 / 149713551360 : ℚ) = 305090/304593 by norm_num,
    logI, hp]
  rfl

theorem w2252_exact : logarithmicWidth 149957836800 150202122240 =
    ⟨1967771063929940040184,1967771063929940040249⟩ := by
  change logI (150202122240 / 149957836800 : ℚ) = _
  have hp := rationalPoint 305587 305090 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150202122240 / 149957836800 : ℚ) = 305587/305090 by norm_num,
    logI, hp]
  rfl

theorem w2253_exact : logarithmicWidth 149957836800 150446407680 =
    ⟨3932344387082345159640,3932344387082345159707⟩ := by
  change logI (150446407680 / 149957836800 : ℚ) = _
  have hp := rationalPoint 153042 152545 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150446407680 / 149957836800 : ℚ) = 153042/152545 by norm_num,
    logI, hp]
  rfl

theorem w2254_exact : logarithmicWidth 150031564800 150394306560 =
    ⟨2919376354891285233870,2919376354891285233937⟩ := by
  change logI (150394306560 / 150031564800 : ℚ) = _
  have hp := rationalPoint 152989 152620 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150394306560 / 150031564800 : ℚ) = 152989/152620 by norm_num,
    logI, hp]
  rfl

theorem w2255_exact : logarithmicWidth 150031564800 150757048320 =
    ⟨5831719829302765787988,5831719829302765788055⟩ := by
  change logI (150757048320 / 150031564800 : ℚ) = _
  have hp := rationalPoint 76679 76310 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150757048320 / 150031564800 : ℚ) = 76679/76310 by norm_num,
    logI, hp]
  rfl

theorem w2256_exact : logarithmicWidth 150031564800 151482531840 =
    ⟨11635443107540626329220,11635443107540626329287⟩ := by
  change logI (151482531840 / 150031564800 : ℚ) = _
  have hp := rationalPoint 38524 38155 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151482531840 / 150031564800 : ℚ) = 38524/38155 by norm_num,
    logI, hp]
  rfl

theorem w2257_exact : logarithmicWidth 150117089280 150668574720 =
    ⟨4433095153348942678658,4433095153348942678723⟩ := by
  change logI (150668574720 / 150117089280 : ℚ) = _
  have hp := rationalPoint 153268 152707 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150668574720 / 150117089280 : ℚ) = 153268/152707 by norm_num,
    logI, hp]
  rfl

theorem w2258_exact : logarithmicWidth 150202122240 150446407680 =
    ⟨1964573323152405119452,1964573323152405119517⟩ := by
  change logI (150446407680 / 150202122240 : ℚ) = _
  have hp := rationalPoint 306084 305587 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150446407680 / 150202122240 : ℚ) = 306084/305587 by norm_num,
    logI, hp]
  rfl

theorem w2259_exact : logarithmicWidth 150394306560 150757048320 =
    ⟨2912343474411480554118,2912343474411480554183⟩ := by
  change logI (150757048320 / 150394306560 : ℚ) = _
  have hp := rationalPoint 153358 152989 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150757048320 / 150394306560 : ℚ) = 153358/152989 by norm_num,
    logI, hp]
  rfl

theorem w2260_exact : logarithmicWidth 150446407680 150690693120 =
    ⟨1961385958539423286798,1961385958539423286865⟩ := by
  change logI (150690693120 / 150446407680 : ℚ) = _
  have hp := rationalPoint 306581 306084 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150690693120 / 150446407680 : ℚ) = 306581/306084 by norm_num,
    logI, hp]
  rfl

theorem w2261_exact : logarithmicWidth 150446407680 150934978560 =
    ⟨3919594878208685524608,3919594878208685524673⟩ := by
  change logI (150934978560 / 150446407680 : ℚ) = _
  have hp := rationalPoint 153539 153042 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150934978560 / 150446407680 : ℚ) = 153539/153042 by norm_num,
    logI, hp]
  rfl

theorem w2262_exact : logarithmicWidth 150446407680 151423549440 =
    ⟨7826522653753693024758,7826522653753693024823⟩ := by
  change logI (151423549440 / 150446407680 : ℚ) = _
  have hp := rationalPoint 77018 76521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151423549440 / 150446407680 : ℚ) = 77018/76521 by norm_num,
    logI, hp]
  rfl

theorem w2263_exact : logarithmicWidth 150668574720 151771545600 =
    ⟨8817718265488593713256,8817718265488593713321⟩ := by
  change logI (151771545600 / 150668574720 : ℚ) = _
  have hp := rationalPoint 77195 76634 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151771545600 / 150668574720 : ℚ) = 77195/76634 by norm_num,
    logI, hp]
  rfl

theorem w2264_exact : logarithmicWidth 150668574720 152874516480 =
    ⟨17571586883888158076530,17571586883888158076597⟩ := by
  change logI (152874516480 / 150668574720 : ℚ) = _
  have hp := rationalPoint 38878 38317 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152874516480 / 150668574720 : ℚ) = 38878/38317 by norm_num,
    logI, hp]
  rfl

theorem w2265_exact : logarithmicWidth 150690693120 150934978560 =
    ⟨1958208919669262237804,1958208919669262237871⟩ := by
  change logI (150934978560 / 150690693120 : ℚ) = _
  have hp := rationalPoint 307078 306581 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (150934978560 / 150690693120 : ℚ) = 307078/306581 by norm_num,
    logI, hp]
  rfl

theorem w2266_exact : logarithmicWidth 150757048320 151119790080 =
    ⟨2905344397427817899486,2905344397427817899553⟩ := by
  change logI (151119790080 / 150757048320 : ℚ) = _
  have hp := rationalPoint 153727 153358 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151119790080 / 150757048320 : ℚ) = 153727/153358 by norm_num,
    logI, hp]
  rfl

theorem w2267_exact : logarithmicWidth 150757048320 151482531840 =
    ⟨5803723278237860541228,5803723278237860541295⟩ := by
  change logI (151482531840 / 150757048320 : ℚ) = _
  have hp := rationalPoint 77048 76679 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151482531840 / 150757048320 : ℚ) = 77048/76679 by norm_num,
    logI, hp]
  rfl

theorem w2268_exact : logarithmicWidth 150934978560 151179264000 =
    ⟨1955042156446352603578,1955042156446352603645⟩ := by
  change logI (151179264000 / 150934978560 : ℚ) = _
  have hp := rationalPoint 307575 307078 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151179264000 / 150934978560 : ℚ) = 307575/307078 by norm_num,
    logI, hp]
  rfl

theorem w2269_exact : logarithmicWidth 150934978560 151423549440 =
    ⟨3906927775545007500148,3906927775545007500213⟩ := by
  change logI (151423549440 / 150934978560 : ℚ) = _
  have hp := rationalPoint 154036 153539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151423549440 / 150934978560 : ℚ) = 154036/153539 by norm_num,
    logI, hp]
  rfl

theorem w2270_exact : logarithmicWidth 151119790080 151482531840 =
    ⟨2898378880810042641738,2898378880810042641803⟩ := by
  change logI (151482531840 / 151119790080 : ℚ) = _
  have hp := rationalPoint 154096 153727 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151482531840 / 151119790080 : ℚ) = 154096/153727 by norm_num,
    logI, hp]
  rfl

theorem w2271_exact : logarithmicWidth 151179264000 151423549440 =
    ⟨1951885619098654896564,1951885619098654896631⟩ := by
  change logI (151423549440 / 151179264000 : ℚ) = _
  have hp := rationalPoint 308072 307575 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151423549440 / 151179264000 : ℚ) = 308072/307575 by norm_num,
    logI, hp]
  rfl

theorem w2272_exact : logarithmicWidth 151220060160 151771545600 =
    ⟨4400819766122558886278,4400819766122558886343⟩ := by
  change logI (151771545600 / 151220060160 : ℚ) = _
  have hp := rationalPoint 154390 153829 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151771545600 / 151220060160 : ℚ) = 154390/153829 by norm_num,
    logI, hp]
  rfl

theorem w2273_exact : logarithmicWidth 151423549440 151667834880 =
    ⟨1948739258175051922648,1948739258175051922713⟩ := by
  change logI (151667834880 / 151423549440 : ℚ) = _
  have hp := rationalPoint 308569 308072 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151667834880 / 151423549440 : ℚ) = 308569/308072 by norm_num,
    logI, hp]
  rfl

theorem w2274_exact : logarithmicWidth 151423549440 151912120320 =
    ⟨3894342282717818295306,3894342282717818295373⟩ := by
  change logI (151912120320 / 151423549440 : ℚ) = _
  have hp := rationalPoint 154533 154036 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151912120320 / 151423549440 : ℚ) = 154533/154036 by norm_num,
    logI, hp]
  rfl

theorem w2275_exact : logarithmicWidth 151423549440 152400691200 =
    ⟨7776179896300038880708,7776179896300038880773⟩ := by
  change logI (152400691200 / 151423549440 : ℚ) = _
  have hp := rationalPoint 77515 77018 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152400691200 / 151423549440 : ℚ) = 77515/77018 by norm_num,
    logI, hp]
  rfl

theorem w2276_exact : logarithmicWidth 151423549440 153377832960 =
    ⟨15502660540328413229740,15502660540328413229807⟩ := by
  change logI (153377832960 / 151423549440 : ℚ) = _
  have hp := rationalPoint 39006 38509 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153377832960 / 151423549440 : ℚ) = 39006/38509 by norm_num,
    logI, hp]
  rfl

theorem w2277_exact : logarithmicWidth 151482531840 151845273600 =
    ⟨2891446683753930437090,2891446683753930437155⟩ := by
  change logI (151845273600 / 151482531840 : ℚ) = _
  have hp := rationalPoint 154465 154096 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151845273600 / 151482531840 : ℚ) = 154465/154096 by norm_num,
    logI, hp]
  rfl

theorem w2278_exact : logarithmicWidth 151482531840 152208015360 =
    ⟨5775994251507467569336,5775994251507467569401⟩ := by
  change logI (152208015360 / 151482531840 : ℚ) = _
  have hp := rationalPoint 77417 77048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152208015360 / 151482531840 : ℚ) = 77417/77048 by norm_num,
    logI, hp]
  rfl

theorem w2279_exact : logarithmicWidth 151482531840 152933498880 =
    ⟨11524523184305111310674,11524523184305111310739⟩ := by
  change logI (152933498880 / 151482531840 : ℚ) = _
  have hp := rationalPoint 38893 38524 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152933498880 / 151482531840 : ℚ) = 38893/38524 by norm_num,
    logI, hp]
  rfl

theorem w2280_exact : logarithmicWidth 151667834880 151912120320 =
    ⟨1945603024542766372656,1945603024542766372723⟩ := by
  change logI (151912120320 / 151667834880 : ℚ) = _
  have hp := rationalPoint 309066 308569 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (151912120320 / 151667834880 : ℚ) = 309066/308569 by norm_num,
    logI, hp]
  rfl

theorem w2281_exact : logarithmicWidth 151771545600 152874516480 =
    ⟨8753868618399564363274,8753868618399564363341⟩ := by
  change logI (152874516480 / 151771545600 : ℚ) = _
  have hp := rationalPoint 77756 77195 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152874516480 / 151771545600 : ℚ) = 77756/77195 by norm_num,
    logI, hp]
  rfl

theorem w2282_exact : logarithmicWidth 151845273600 152208015360 =
    ⟨2884547567753537132244,2884547567753537132311⟩ := by
  change logI (152208015360 / 151845273600 : ℚ) = _
  have hp := rationalPoint 154834 154465 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152208015360 / 151845273600 : ℚ) = 154834/154465 by norm_num,
    logI, hp]
  rfl

theorem w2283_exact : logarithmicWidth 151912120320 152156405760 =
    ⟨1942476869384803310072,1942476869384803310137⟩ := by
  change logI (152156405760 / 151912120320 : ℚ) = _
  have hp := rationalPoint 309563 309066 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152156405760 / 151912120320 : ℚ) = 309563/309066 by norm_num,
    logI, hp]
  rfl

theorem w2284_exact : logarithmicWidth 151912120320 152400691200 =
    ⟨3881837613582220585396,3881837613582220585461⟩ := by
  change logI (152400691200 / 151912120320 : ℚ) = _
  have hp := rationalPoint 155030 154533 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152400691200 / 151912120320 : ℚ) = 155030/154533 by norm_num,
    logI, hp]
  rfl

theorem w2285_exact : logarithmicWidth 152156405760 152400691200 =
    ⟨1939360744197417275320,1939360744197417275387⟩ := by
  change logI (152400691200 / 152156405760 : ℚ) = _
  have hp := rationalPoint 310060 309563 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152400691200 / 152156405760 : ℚ) = 310060/309563 by norm_num,
    logI, hp]
  rfl

theorem w2286_exact : logarithmicWidth 152208015360 152570757120 =
    ⟨2877681296573845003134,2877681296573845003199⟩ := by
  change logI (152570757120 / 152208015360 : ℚ) = _
  have hp := rationalPoint 155203 154834 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152570757120 / 152208015360 : ℚ) = 155203/154834 by norm_num,
    logI, hp]
  rfl

theorem w2287_exact : logarithmicWidth 152208015360 152933498880 =
    ⟨5748528932797643741332,5748528932797643741397⟩ := by
  change logI (152933498880 / 152208015360 : ℚ) = _
  have hp := rationalPoint 77786 77417 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152933498880 / 152208015360 : ℚ) = 77786/77417 by norm_num,
    logI, hp]
  rfl

theorem w2288_exact : logarithmicWidth 152400691200 152644976640 =
    ⟨1936254600787603730760,1936254600787603730825⟩ := by
  change logI (152644976640 / 152400691200 : ℚ) = _
  have hp := rationalPoint 310557 310060 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152644976640 / 152400691200 : ℚ) = 310557/310060 by norm_num,
    logI, hp]
  rfl

theorem w2289_exact : logarithmicWidth 152400691200 152889262080 =
    ⟨3869412992058218304562,3869412992058218304627⟩ := by
  change logI (152889262080 / 152400691200 : ℚ) = _
  have hp := rationalPoint 155527 155030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152889262080 / 152400691200 : ℚ) = 155527/155030 by norm_num,
    logI, hp]
  rfl

theorem w2290_exact : logarithmicWidth 152400691200 153377832960 =
    ⟨7726480644028374349032,7726480644028374349097⟩ := by
  change logI (153377832960 / 152400691200 : ℚ) = _
  have hp := rationalPoint 78012 77515 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153377832960 / 152400691200 : ℚ) = 78012/77515 by norm_num,
    logI, hp]
  rfl

theorem w2291_exact : logarithmicWidth 152570757120 152933498880 =
    ⟨2870847636223798738196,2870847636223798738263⟩ := by
  change logI (152933498880 / 152570757120 : ℚ) = _
  have hp := rationalPoint 155572 155203 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152933498880 / 152570757120 : ℚ) = 155572/155203 by norm_num,
    logI, hp]
  rfl

theorem w2292_exact : logarithmicWidth 152644976640 152889262080 =
    ⟨1933158391270614573798,1933158391270614573863⟩ := by
  change logI (152889262080 / 152644976640 : ℚ) = _
  have hp := rationalPoint 311054 310557 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (152889262080 / 152644976640 : ℚ) = 311054/310557 by norm_num,
    logI, hp]
  rfl

theorem w2293_exact : logarithmicWidth 152874516480 153977487360 =
    ⟨8690937006286180666614,8690937006286180666679⟩ := by
  change logI (153977487360 / 152874516480 : ℚ) = _
  have hp := rationalPoint 78317 77756 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153977487360 / 152874516480 : ℚ) = 78317/77756 by norm_num,
    logI, hp]
  rfl

theorem w2294_exact : logarithmicWidth 152874516480 155080458240 =
    ⟨17319840777310789701336,17319840777310789701401⟩ := by
  change logI (155080458240 / 152874516480 : ℚ) = _
  have hp := rationalPoint 39439 38878 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155080458240 / 152874516480 : ℚ) = 39439/38878 by norm_num,
    logI, hp]
  rfl

theorem w2295_exact : logarithmicWidth 152874516480 157286400000 =
    ⟨34395047154458425920572,34395047154458425920639⟩ := by
  change logI (157286400000 / 152874516480 : ℚ) = _
  have hp := rationalPoint 20000 19439 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 152874516480 : ℚ) = 20000/19439 by norm_num,
    logI, hp]
  rfl

theorem w2296_exact : logarithmicWidth 152889262080 153133547520 =
    ⟨1930072068067497449228,1930072068067497449293⟩ := by
  change logI (153133547520 / 152889262080 : ℚ) = _
  have hp := rationalPoint 311551 311054 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153133547520 / 152889262080 : ℚ) = 311551/311054 by norm_num,
    logI, hp]
  rfl

theorem w2297_exact : logarithmicWidth 152889262080 153377832960 =
    ⟨3857067651970156044466,3857067651970156044533⟩ := by
  change logI (153377832960 / 152889262080 : ℚ) = _
  have hp := rationalPoint 156024 155527 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153377832960 / 152889262080 : ℚ) = 156024/155527 by norm_num,
    logI, hp]
  rfl

theorem w2298_exact : logarithmicWidth 152933498880 153296240640 =
    ⟨2864046354929724702838,2864046354929724702905⟩ := by
  change logI (153296240640 / 152933498880 : ℚ) = _
  have hp := rationalPoint 155941 155572 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153296240640 / 152933498880 : ℚ) = 155941/155572 by norm_num,
    logI, hp]
  rfl

theorem w2299_exact : logarithmicWidth 152933498880 153658982400 =
    ⟨5721323578038851846662,5721323578038851846729⟩ := by
  change logI (153658982400 / 152933498880 : ℚ) = _
  have hp := rationalPoint 78155 77786 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153658982400 / 152933498880 : ℚ) = 78155/77786 by norm_num,
    logI, hp]
  rfl

theorem w2300_exact : logarithmicWidth 152933498880 154384465920 =
    ⟨11415698091743340958324,11415698091743340958391⟩ := by
  change logI (154384465920 / 152933498880 : ℚ) = _
  have hp := rationalPoint 39262 38893 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154384465920 / 152933498880 : ℚ) = 39262/38893 by norm_num,
    logI, hp]
  rfl

theorem w2301_exact : logarithmicWidth 153133547520 153377832960 =
    ⟨1926995583902658595234,1926995583902658595301⟩ := by
  change logI (153377832960 / 153133547520 : ℚ) = _
  have hp := rationalPoint 312048 311551 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153377832960 / 153133547520 : ℚ) = 312048/311551 by norm_num,
    logI, hp]
  rfl

theorem w2302_exact : logarithmicWidth 153296240640 153658982400 =
    ⟨2857277223109127143820,2857277223109127143887⟩ := by
  change logI (153658982400 / 153296240640 : ℚ) = _
  have hp := rationalPoint 156310 155941 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153658982400 / 153296240640 : ℚ) = 156310/155941 by norm_num,
    logI, hp]
  rfl

theorem w2303_exact : logarithmicWidth 153377832960 153622118400 =
    ⟨1923928891801448960850,1923928891801448960917⟩ := by
  change logI (153622118400 / 153377832960 : ℚ) = _
  have hp := rationalPoint 312545 312048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153622118400 / 153377832960 : ℚ) = 312545/312048 by norm_num,
    logI, hp]
  rfl

theorem w2304_exact : logarithmicWidth 153377832960 153866403840 =
    ⟨3844800836889222296966,3844800836889222297031⟩ := by
  change logI (153866403840 / 153377832960 : ℚ) = _
  have hp := rationalPoint 156521 156024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153866403840 / 153377832960 : ℚ) = 156521/156024 by norm_num,
    logI, hp]
  rfl

theorem w2305_exact : logarithmicWidth 153377832960 154354974720 =
    ⟨7677412636868170845074,7677412636868170845139⟩ := by
  change logI (154354974720 / 153377832960 : ℚ) = _
  have hp := rationalPoint 78509 78012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154354974720 / 153377832960 : ℚ) = 78509/78012 by norm_num,
    logI, hp]
  rfl

theorem w2306_exact : logarithmicWidth 153377832960 155332116480 =
    ⟨15306376561091467759684,15306376561091467759751⟩ := by
  change logI (155332116480 / 153377832960 : ℚ) = _
  have hp := rationalPoint 39503 39006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155332116480 / 153377832960 : ℚ) = 39503/39006 by norm_num,
    logI, hp]
  rfl

theorem w2307_exact : logarithmicWidth 153377832960 157286400000 =
    ⟨30421377485967657326466,30421377485967657326531⟩ := by
  change logI (157286400000 / 153377832960 : ℚ) = _
  have hp := rationalPoint 20000 19503 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 153377832960 : ℚ) = 20000/19503 by norm_num,
    logI, hp]
  rfl

theorem w2308_exact : logarithmicWidth 153622118400 153866403840 =
    ⟨1920871945087773336110,1920871945087773336177⟩ := by
  change logI (153866403840 / 153622118400 : ℚ) = _
  have hp := rationalPoint 313042 312545 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (153866403840 / 153622118400 : ℚ) = 313042/312545 by norm_num,
    logI, hp]
  rfl

theorem w2309_exact : logarithmicWidth 153658982400 154021724160 =
    ⟨2850540013344855112094,2850540013344855112159⟩ := by
  change logI (154021724160 / 153658982400 : ℚ) = _
  have hp := rationalPoint 156679 156310 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154021724160 / 153658982400 : ℚ) = 156679/156310 by norm_num,
    logI, hp]
  rfl

theorem w2310_exact : logarithmicWidth 153658982400 154384465920 =
    ⟨5694374513704489111660,5694374513704489111727⟩ := by
  change logI (154384465920 / 153658982400 : ℚ) = _
  have hp := rationalPoint 78524 78155 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154384465920 / 153658982400 : ℚ) = 78524/78155 by norm_num,
    logI, hp]
  rfl

theorem w2311_exact : logarithmicWidth 153866403840 154110689280 =
    ⟨1917824697381722239268,1917824697381722239335⟩ := by
  change logI (154110689280 / 153866403840 : ℚ) = _
  have hp := rationalPoint 313539 313042 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154110689280 / 153866403840 : ℚ) = 313539/313042 by norm_num,
    logI, hp]
  rfl

theorem w2312_exact : logarithmicWidth 153866403840 154354974720 =
    ⟨3832611799978948548106,3832611799978948548171⟩ := by
  change logI (154354974720 / 153866403840 : ℚ) = _
  have hp := rationalPoint 157018 156521 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154354974720 / 153866403840 : ℚ) = 157018/156521 by norm_num,
    logI, hp]
  rfl

theorem w2313_exact : logarithmicWidth 153977487360 155080458240 =
    ⟨8628903771024609034718,8628903771024609034783⟩ := by
  change logI (155080458240 / 153977487360 : ℚ) = _
  have hp := rationalPoint 78878 78317 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155080458240 / 153977487360 : ℚ) = 78878/78317 by norm_num,
    logI, hp]
  rfl

theorem w2314_exact : logarithmicWidth 154021724160 154384465920 =
    ⟨2843834500359633999562,2843834500359633999627⟩ := by
  change logI (154384465920 / 154021724160 : ℚ) = _
  have hp := rationalPoint 157048 156679 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154384465920 / 154021724160 : ℚ) = 157048/156679 by norm_num,
    logI, hp]
  rfl

theorem w2315_exact : logarithmicWidth 154110689280 154354974720 =
    ⟨1914787102597226308834,1914787102597226308899⟩ := by
  change logI (154354974720 / 154110689280 : ℚ) = _
  have hp := rationalPoint 314036 313539 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154354974720 / 154110689280 : ℚ) = 314036/313539 by norm_num,
    logI, hp]
  rfl

theorem w2316_exact : logarithmicWidth 154354974720 154599260160 =
    ⟨1911759114939732951272,1911759114939732951339⟩ := by
  change logI (154599260160 / 154354974720 : ℚ) = _
  have hp := rationalPoint 314533 314036 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154599260160 / 154354974720 : ℚ) = 314533/314036 by norm_num,
    logI, hp]
  rfl

theorem w2317_exact : logarithmicWidth 154354974720 154843545600 =
    ⟨3820499803843637949684,3820499803843637949749⟩ := by
  change logI (154843545600 / 154354974720 : ℚ) = _
  have hp := rationalPoint 157515 157018 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154843545600 / 154354974720 : ℚ) = 157515/157018 by norm_num,
    logI, hp]
  rfl

theorem w2318_exact : logarithmicWidth 154354974720 155332116480 =
    ⟨7628963924223296914606,7628963924223296914673⟩ := by
  change logI (155332116480 / 154354974720 : ℚ) = _
  have hp := rationalPoint 79006 78509 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155332116480 / 154354974720 : ℚ) = 79006/78509 by norm_num,
    logI, hp]
  rfl

theorem w2319_exact : logarithmicWidth 154384465920 154747207680 =
    ⟨2837160460990955699920,2837160460990955699987⟩ := by
  change logI (154747207680 / 154384465920 : ℚ) = _
  have hp := rationalPoint 157417 157048 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154747207680 / 154384465920 : ℚ) = 157417/157048 by norm_num,
    logI, hp]
  rfl

theorem w2320_exact : logarithmicWidth 154384465920 155109949440 =
    ⟨5667678135157277215814,5667678135157277215879⟩ := by
  change logI (155109949440 / 154384465920 : ℚ) = _
  have hp := rationalPoint 78893 78524 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155109949440 / 154384465920 : ℚ) = 78893/78524 by norm_num,
    logI, hp]
  rfl

theorem w2321_exact : logarithmicWidth 154384465920 155835432960 =
    ⟨11308909040199227644914,11308909040199227644979⟩ := by
  change logI (155835432960 / 154384465920 : ℚ) = _
  have hp := rationalPoint 39631 39262 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155835432960 / 154384465920 : ℚ) = 39631/39262 by norm_num,
    logI, hp]
  rfl

theorem w2322_exact : logarithmicWidth 154599260160 154843545600 =
    ⟨1908740688903904998406,1908740688903904998473⟩ := by
  change logI (154843545600 / 154599260160 : ℚ) = _
  have hp := rationalPoint 315030 314533 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (154843545600 / 154599260160 : ℚ) = 315030/314533 by norm_num,
    logI, hp]
  rfl

theorem w2323_exact : logarithmicWidth 154747207680 155109949440 =
    ⟨2830517674166321515894,2830517674166321515959⟩ := by
  change logI (155109949440 / 154747207680 : ℚ) = _
  have hp := rationalPoint 157786 157417 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155109949440 / 154747207680 : ℚ) = 157786/157417 by norm_num,
    logI, hp]
  rfl

theorem w2324_exact : logarithmicWidth 154843545600 155087831040 =
    ⟨1905731779271341131652,1905731779271341131719⟩ := by
  change logI (155087831040 / 154843545600 : ℚ) = _
  have hp := rationalPoint 315527 315030 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155087831040 / 154843545600 : ℚ) = 315527/315030 by norm_num,
    logI, hp]
  rfl

theorem w2325_exact : logarithmicWidth 154843545600 155332116480 =
    ⟨3808464120379658964920,3808464120379658964985⟩ := by
  change logI (155332116480 / 154843545600 : ℚ) = _
  have hp := rationalPoint 158012 157515 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155332116480 / 154843545600 : ℚ) = 158012/157515 by norm_num,
    logI, hp]
  rfl

theorem w2326_exact : logarithmicWidth 155080458240 156183429120 =
    ⟨8567749811775027557328,8567749811775027557395⟩ := by
  change logI (156183429120 / 155080458240 : ℚ) = _
  have hp := rationalPoint 79439 78878 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156183429120 / 155080458240 : ℚ) = 79439/78878 by norm_num,
    logI, hp]
  rfl

theorem w2327_exact : logarithmicWidth 155080458240 157286400000 =
    ⟨17075206377147636219230,17075206377147636219297⟩ := by
  change logI (157286400000 / 155080458240 : ℚ) = _
  have hp := rationalPoint 40000 39439 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 155080458240 : ℚ) = 40000/39439 by norm_num,
    logI, hp]
  rfl

theorem w2328_exact : logarithmicWidth 155087831040 155332116480 =
    ⟨1902732341108317833264,1902732341108317833329⟩ := by
  change logI (155332116480 / 155087831040 : ℚ) = _
  have hp := rationalPoint 316024 315527 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155332116480 / 155087831040 : ℚ) = 316024/315527 by norm_num,
    logI, hp]
  rfl

theorem w2329_exact : logarithmicWidth 155109949440 155472691200 =
    ⟨2823905920878832045072,2823905920878832045139⟩ := by
  change logI (155472691200 / 155109949440 : ℚ) = _
  have hp := rationalPoint 158155 157786 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155472691200 / 155109949440 : ℚ) = 158155/157786 by norm_num,
    logI, hp]
  rfl

theorem w2330_exact : logarithmicWidth 155109949440 155835432960 =
    ⟨5641230905041950429094,5641230905041950429161⟩ := by
  exact P2OriginalCompactQ80FinalLeaf1932451.logX_exact

theorem w2331_exact : logarithmicWidth 155332116480 155576401920 =
    ⟨1899742329763552627804,1899742329763552627871⟩ := by
  change logI (155576401920 / 155332116480 : ℚ) = _
  have hp := rationalPoint 316521 316024 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155576401920 / 155332116480 : ℚ) = 316521/316024 by norm_num,
    logI, hp]
  rfl

theorem w2332_exact : logarithmicWidth 155332116480 155820687360 =
    ⟨3796504030629541007832,3796504030629541007897⟩ := by
  change logI (155820687360 / 155332116480 : ℚ) = _
  have hp := rationalPoint 158509 158012 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155820687360 / 155332116480 : ℚ) = 158509/158012 by norm_num,
    logI, hp]
  rfl

theorem w2333_exact : logarithmicWidth 155332116480 156309258240 =
    ⟨7581122855268351681062,7581122855268351681127⟩ := by
  change logI (156309258240 / 155332116480 : ℚ) = _
  have hp := rationalPoint 79503 79006 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (156309258240 / 155332116480 : ℚ) = 79503/79006 by norm_num,
    logI, hp]
  rfl

theorem w2334_exact : logarithmicWidth 155332116480 157286400000 =
    ⟨15115000924876189566776,15115000924876189566843⟩ := by
  change logI (157286400000 / 155332116480 : ℚ) = _
  have hp := rationalPoint 40000 39503 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (157286400000 / 155332116480 : ℚ) = 40000/39503 by norm_num,
    logI, hp]
  rfl

theorem w2335_exact : logarithmicWidth 155472691200 155835432960 =
    ⟨2817324984163118384018,2817324984163118384083⟩ := by
  change logI (155835432960 / 155472691200 : ℚ) = _
  have hp := rationalPoint 158524 158155 (by decide) (by decide)
  simp only [Int.cast_ofNat] at hp
  rw [show (155835432960 / 155472691200 : ℚ) = 158524/158155 by norm_num,
    logI, hp]
  rfl

#print axioms w2208_exact
#print axioms w2209_exact
#print axioms w2210_exact
#print axioms w2211_exact
#print axioms w2212_exact
#print axioms w2213_exact
#print axioms w2214_exact
#print axioms w2215_exact
#print axioms w2216_exact
#print axioms w2217_exact
#print axioms w2218_exact
#print axioms w2219_exact
#print axioms w2220_exact
#print axioms w2221_exact
#print axioms w2222_exact
#print axioms w2223_exact
#print axioms w2224_exact
#print axioms w2225_exact
#print axioms w2226_exact
#print axioms w2227_exact
#print axioms w2228_exact
#print axioms w2229_exact
#print axioms w2230_exact
#print axioms w2231_exact
#print axioms w2232_exact
#print axioms w2233_exact
#print axioms w2234_exact
#print axioms w2235_exact
#print axioms w2236_exact
#print axioms w2237_exact
#print axioms w2238_exact
#print axioms w2239_exact
#print axioms w2240_exact
#print axioms w2241_exact
#print axioms w2242_exact
#print axioms w2243_exact
#print axioms w2244_exact
#print axioms w2245_exact
#print axioms w2246_exact
#print axioms w2247_exact
#print axioms w2248_exact
#print axioms w2249_exact
#print axioms w2250_exact
#print axioms w2251_exact
#print axioms w2252_exact
#print axioms w2253_exact
#print axioms w2254_exact
#print axioms w2255_exact
#print axioms w2256_exact
#print axioms w2257_exact
#print axioms w2258_exact
#print axioms w2259_exact
#print axioms w2260_exact
#print axioms w2261_exact
#print axioms w2262_exact
#print axioms w2263_exact
#print axioms w2264_exact
#print axioms w2265_exact
#print axioms w2266_exact
#print axioms w2267_exact
#print axioms w2268_exact
#print axioms w2269_exact
#print axioms w2270_exact
#print axioms w2271_exact
#print axioms w2272_exact
#print axioms w2273_exact
#print axioms w2274_exact
#print axioms w2275_exact
#print axioms w2276_exact
#print axioms w2277_exact
#print axioms w2278_exact
#print axioms w2279_exact
#print axioms w2280_exact
#print axioms w2281_exact
#print axioms w2282_exact
#print axioms w2283_exact
#print axioms w2284_exact
#print axioms w2285_exact
#print axioms w2286_exact
#print axioms w2287_exact
#print axioms w2288_exact
#print axioms w2289_exact
#print axioms w2290_exact
#print axioms w2291_exact
#print axioms w2292_exact
#print axioms w2293_exact
#print axioms w2294_exact
#print axioms w2295_exact
#print axioms w2296_exact
#print axioms w2297_exact
#print axioms w2298_exact
#print axioms w2299_exact
#print axioms w2300_exact
#print axioms w2301_exact
#print axioms w2302_exact
#print axioms w2303_exact
#print axioms w2304_exact
#print axioms w2305_exact
#print axioms w2306_exact
#print axioms w2307_exact
#print axioms w2308_exact
#print axioms w2309_exact
#print axioms w2310_exact
#print axioms w2311_exact
#print axioms w2312_exact
#print axioms w2313_exact
#print axioms w2314_exact
#print axioms w2315_exact
#print axioms w2316_exact
#print axioms w2317_exact
#print axioms w2318_exact
#print axioms w2319_exact
#print axioms w2320_exact
#print axioms w2321_exact
#print axioms w2322_exact
#print axioms w2323_exact
#print axioms w2324_exact
#print axioms w2325_exact
#print axioms w2326_exact
#print axioms w2327_exact
#print axioms w2328_exact
#print axioms w2329_exact
#print axioms w2330_exact
#print axioms w2331_exact
#print axioms w2332_exact
#print axioms w2333_exact
#print axioms w2334_exact
#print axioms w2335_exact

end ImbalancedChen.P2OriginalCompactQ80LogWidths2208To2335
