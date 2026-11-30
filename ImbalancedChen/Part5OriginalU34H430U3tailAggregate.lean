import ImbalancedChen.Part5OriginalU34H430IntegralAggregateBase
import ImbalancedChen.Part5OriginalU34H430TailClampPrecise
import ImbalancedChen.Part5OriginalU34H430U3tailFirstNineTerm
import ImbalancedChen.Part5OriginalU34H430U3tailNextEight
import ImbalancedChen.Part5OriginalU34H430U3tailNextEightB
import ImbalancedChen.Part5OriginalU34H430U3tailNextFour
import ImbalancedChen.Part5OriginalU34H430U3tailRemaining01
import ImbalancedChen.Part5OriginalU34H430U3tailRemaining02
import ImbalancedChen.Part5OriginalU34H430U3tailRemaining03
import ImbalancedChen.Part5OriginalU34H430U3tailRemaining04

/-! Kernel aggregation of the 48 original U3-tail cells and knot-50 clamp. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem U3tail_chunk_00_lower :
    ((309255065433604232664979564607939189563 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (57/224 : ℝ)..(3331/12500 : ℝ), branchTableGain tailResidual t) := by
  have hc0 :
      ((8365677504285247711599709419934855421 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(63701/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_first_cell_n9_gain_gt
  have hc1 :
      ((41082473791808874073433090363746822852 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (63701/250000 : ℝ)..(32059/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell96_nine_term_gt
  have hc2 :
      ((41096678105522059420442846529063787407 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (32059/125000 : ℝ)..(12907/50000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell95_nine_term_gt
  have hc3 :
      ((43688351135189800951054567667407019954 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (12907/50000 : ℝ)..(8119/31250 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell94_nine_term_gt
  have hc4 :
      ((43711264448652636350411437171035553798 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (8119/31250 : ℝ)..(65369/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell93_nine_term_gt
  have hc5 :
      ((43738105053324653939499097620815698270 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (65369/250000 : ℝ)..(32893/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell92_nine_term_gt
  have hc6 :
      ((43768887380659961843504267968440883556 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (32893/125000 : ℝ)..(66203/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell91_nine_term_gt
  have hc7 :
      ((43803628014160998375034547867494568305 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (66203/250000 : ℝ)..(3331/12500 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell90_nine_term_gt
  have h1 :
      ((49448151296094121785032799783681678273 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(32059/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(63701/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (63701/250000 : ℝ)..(32059/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(32059/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (63701/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (63701/250000) (32059/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((90544829401616181205475646312745465680 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(12907/50000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(32059/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (32059/125000 : ℝ)..(12907/50000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(12907/50000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (32059/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (32059/125000) (12907/50000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((134233180536805982156530213980152485634 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(8119/31250 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(12907/50000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (12907/50000 : ℝ)..(8119/31250 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(8119/31250 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (12907/50000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (12907/50000) (8119/31250) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((177944444985458618506941651151188039432 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(65369/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(8119/31250 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (8119/31250 : ℝ)..(65369/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(65369/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (8119/31250) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (8119/31250) (65369/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((221682550038783272446440748772003737702 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(32893/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(65369/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (65369/250000 : ℝ)..(32893/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(32893/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (65369/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (65369/250000) (32893/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((265451437419443234289945016740444621258 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(66203/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(32893/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (32893/125000 : ℝ)..(66203/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(66203/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (32893/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (32893/125000) (66203/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((309255065433604232664979564607939189563 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(3331/12500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(66203/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (66203/250000 : ℝ)..(3331/12500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(3331/12500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (66203/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (66203/250000) (3331/12500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3tail_chunk_01_lower :
    ((612473653429273523128093402159938950621 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (3331/12500 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) := by
  have hc0 :
      ((55350389824550492632630229353060414434 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(67037/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell89_nine_term_gt
  have hc1 :
      ((55404317863681881684098946974781174816 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (67037/250000 : ℝ)..(33727/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell88_nine_term_gt
  have hc2 :
      ((55463322625936725375277928513548586445 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (33727/125000 : ℝ)..(67871/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell87_nine_term_gt
  have hc3 :
      ((55527436237150032896946283579144317745 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (67871/250000 : ℝ)..(4268/15625 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell86_nine_term_gt
  have hc4 :
      ((55596693720648915483757721131086800879 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (4268/15625 : ℝ)..(13741/50000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell85_nine_term_gt
  have hc5 :
      ((111547362281523546919737761697836182411 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (13741/50000 : ℝ)..(34561/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell84_nine_term_gt
  have hc6 :
      ((111706980029932416900529654606752376993 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (34561/125000 : ℝ)..(69539/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell83_nine_term_gt
  have hc7 :
      ((111877150845849511235114876303729096898 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (69539/250000 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell82_nine_term_gt
  have h1 :
      ((110754707688232374316729176327841589250 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(33727/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (3331/12500 : ℝ)..(67037/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (67037/250000 : ℝ)..(33727/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (3331/12500 : ℝ)..(33727/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (67037/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (67037/250000) (33727/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((166218030314169099692007104841390175695 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(67871/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (3331/12500 : ℝ)..(33727/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (33727/125000 : ℝ)..(67871/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (3331/12500 : ℝ)..(67871/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (33727/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (33727/125000) (67871/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((221745466551319132588953388420534493440 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(4268/15625 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (3331/12500 : ℝ)..(67871/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (67871/250000 : ℝ)..(4268/15625 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (3331/12500 : ℝ)..(4268/15625 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (67871/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (67871/250000) (4268/15625) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((277342160271968048072711109551621294319 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(13741/50000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (3331/12500 : ℝ)..(4268/15625 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (4268/15625 : ℝ)..(13741/50000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (3331/12500 : ℝ)..(13741/50000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (4268/15625) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (4268/15625) (13741/50000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((388889522553491594992448871249457476730 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(34561/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (3331/12500 : ℝ)..(13741/50000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (13741/50000 : ℝ)..(34561/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (3331/12500 : ℝ)..(34561/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (13741/50000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (13741/50000) (34561/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((500596502583424011892978525856209853723 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(69539/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (3331/12500 : ℝ)..(34561/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (34561/125000 : ℝ)..(69539/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (3331/12500 : ℝ)..(69539/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (34561/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (34561/125000) (69539/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((612473653429273523128093402159938950621 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (3331/12500 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (3331/12500 : ℝ)..(69539/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (69539/250000 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (3331/12500 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (69539/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (69539/250000) (17489/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3tail_chunk_02_lower :
    ((1081906182227656371985576694895252600707 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (17489/62500 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) := by
  have hc0 :
      ((46437105722623216720065841196511353660 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(70373/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell81_nine_term_gt
  have hc1 :
      ((46516491444679289342837457155971603454 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (70373/250000 : ℝ)..(7079/25000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell80_nine_term_gt
  have hc2 :
      ((244956486371993251211880224985642213182 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (7079/25000 : ℝ)..(71207/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell79_nine_term_gt
  have hc3 :
      ((245421323017581289065221227892725723300 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (71207/250000 : ℝ)..(8953/31250 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell78_nine_term_gt
  have hc4 :
      ((54220082899011914217313909431166034874 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (8953/31250 : ℝ)..(72041/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell77_nine_term_gt
  have hc5 :
      ((54333288331707373395404702900959181224 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (72041/250000 : ℝ)..(36229/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell76_nine_term_gt
  have hc6 :
      ((58799780852411494155621741375775329080 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (36229/125000 : ℝ)..(583/2000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell75_nine_term_gt
  have hc7 :
      ((331221623587648543877231589956501161933 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (583/2000 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell74_nine_term_gt
  have h1 :
      ((92953597167302506062903298352482957114 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(7079/25000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (17489/62500 : ℝ)..(70373/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (70373/250000 : ℝ)..(7079/25000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (17489/62500 : ℝ)..(7079/25000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (70373/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (70373/250000) (7079/25000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((337910083539295757274783523338125170296 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(71207/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (17489/62500 : ℝ)..(7079/25000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (7079/25000 : ℝ)..(71207/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (17489/62500 : ℝ)..(71207/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (7079/25000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (7079/25000) (71207/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((583331406556877046340004751230850893596 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(8953/31250 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (17489/62500 : ℝ)..(71207/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (71207/250000 : ℝ)..(8953/31250 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (17489/62500 : ℝ)..(8953/31250 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (71207/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (71207/250000) (8953/31250) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((637551489455888960557318660662016928470 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(72041/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (17489/62500 : ℝ)..(8953/31250 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (8953/31250 : ℝ)..(72041/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (17489/62500 : ℝ)..(72041/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (8953/31250) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (8953/31250) (72041/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((691884777787596333952723363562976109694 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(36229/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (17489/62500 : ℝ)..(72041/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (72041/250000 : ℝ)..(36229/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (17489/62500 : ℝ)..(36229/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (72041/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (72041/250000) (36229/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((750684558640007828108345104938751438774 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(583/2000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (17489/62500 : ℝ)..(36229/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (36229/125000 : ℝ)..(583/2000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (17489/62500 : ℝ)..(583/2000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (36229/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (36229/125000) (583/2000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((1081906182227656371985576694895252600707 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (17489/62500 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (17489/62500 : ℝ)..(583/2000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (583/2000 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (17489/62500 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (583/2000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (583/2000) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3tail_chunk_03_lower :
    ((591293895118940407586846254172557910860 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (18323/62500 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) := by
  have hc0 :
      ((63998801101706070026456917435277771413 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(73709/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell73_nine_term_gt
  have hc1 :
      ((64157251786818225200386613928898243688 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (73709/250000 : ℝ)..(37063/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell72_nine_term_gt
  have hc2 :
      ((70710493372943666083567908084874844237 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (37063/125000 : ℝ)..(74543/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell71_nine_term_gt
  have hc3 :
      ((70899575502570360416098608018395352258 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (74543/250000 : ℝ)..(937/3125 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell70_nine_term_gt
  have hc4 :
      ((76818910689175835642235744690682825226 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (937/3125 : ℝ)..(75377/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell69_nine_term_gt
  have hc5 :
      ((77039795075361814053679686186122486145 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (75377/250000 : ℝ)..(37897/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell68_nine_term_gt
  have hc6 :
      ((83705618992678768228161766942909425620 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (37897/125000 : ℝ)..(76211/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell67_nine_term_gt
  have hc7 :
      ((83963448597685667936259008885396962273 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (76211/250000 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell66_nine_term_gt
  have h1 :
      ((128156052888524295226843531364176015101 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(37063/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (18323/62500 : ℝ)..(73709/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (73709/250000 : ℝ)..(37063/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (18323/62500 : ℝ)..(37063/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (73709/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (73709/250000) (37063/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((198866546261467961310411439449050859338 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(74543/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (18323/62500 : ℝ)..(37063/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (37063/125000 : ℝ)..(74543/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (18323/62500 : ℝ)..(74543/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (37063/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (37063/125000) (74543/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((269766121764038321726510047467446211596 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(937/3125 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (18323/62500 : ℝ)..(74543/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (74543/250000 : ℝ)..(937/3125 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (18323/62500 : ℝ)..(937/3125 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (74543/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (74543/250000) (937/3125) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((346585032453214157368745792158129036822 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(75377/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (18323/62500 : ℝ)..(937/3125 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (937/3125 : ℝ)..(75377/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (18323/62500 : ℝ)..(75377/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (937/3125) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (937/3125) (75377/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((423624827528575971422425478344251522967 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(37897/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (18323/62500 : ℝ)..(75377/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (75377/250000 : ℝ)..(37897/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (18323/62500 : ℝ)..(37897/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (75377/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (75377/250000) (37897/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((507330446521254739650587245287160948587 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(76211/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (18323/62500 : ℝ)..(37897/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (37897/125000 : ℝ)..(76211/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (18323/62500 : ℝ)..(76211/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (37897/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (37897/125000) (76211/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((591293895118940407586846254172557910860 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (18323/62500 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (18323/62500 : ℝ)..(76211/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (76211/250000 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (18323/62500 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (76211/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (76211/250000) (19157/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3tail_chunk_04_lower :
    ((812936779162620798825284576432826640073 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (19157/62500 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) := by
  have hc0 :
      ((94168297894124905165558337580054970745 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(15409/50000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell65_nine_term_gt
  have hc1 :
      ((91149061551924181866794394819853523355 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (15409/50000 : ℝ)..(38731/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell64_nine_term_gt
  have hc2 :
      ((94934293031688680591153451771173887134 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (38731/125000 : ℝ)..(77879/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell63_nine_term_gt
  have hc3 :
      ((95266689688811106965073077921662899246 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (77879/250000 : ℝ)..(9787/31250 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell62_nine_term_gt
  have hc4 :
      ((105263553393018478726828473309489859624 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (9787/31250 : ℝ)..(78713/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell61_nine_term_gt
  have hc5 :
      ((105654955759983307126266683636810281498 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (78713/250000 : ℝ)..(7913/25000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell60_nine_term_gt
  have hc6 :
      ((113027299528011866703977458649047901151 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (7913/25000 : ℝ)..(79547/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell59_nine_term_gt
  have hc7 :
      ((113472628315058271679632698744733317320 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (79547/250000 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell58_nine_term_gt
  have h1 :
      ((185317359446049087032352732399908494100 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(38731/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19157/62500 : ℝ)..(15409/50000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (15409/50000 : ℝ)..(38731/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19157/62500 : ℝ)..(38731/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (15409/50000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (15409/50000) (38731/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((280251652477737767623506184171082381234 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(77879/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19157/62500 : ℝ)..(38731/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (38731/125000 : ℝ)..(77879/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19157/62500 : ℝ)..(77879/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (38731/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (38731/125000) (77879/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((375518342166548874588579262092745280480 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(9787/31250 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19157/62500 : ℝ)..(77879/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (77879/250000 : ℝ)..(9787/31250 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19157/62500 : ℝ)..(9787/31250 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (77879/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (77879/250000) (9787/31250) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((480781895559567353315407735402235140104 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(78713/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19157/62500 : ℝ)..(9787/31250 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (9787/31250 : ℝ)..(78713/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19157/62500 : ℝ)..(78713/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (9787/31250) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (9787/31250) (78713/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((586436851319550660441674419039045421602 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(7913/25000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19157/62500 : ℝ)..(78713/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (78713/250000 : ℝ)..(7913/25000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19157/62500 : ℝ)..(7913/25000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (78713/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (78713/250000) (7913/25000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((699464150847562527145651877688093322753 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(79547/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19157/62500 : ℝ)..(7913/25000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (7913/25000 : ℝ)..(79547/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19157/62500 : ℝ)..(79547/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (7913/25000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (7913/25000) (79547/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((812936779162620798825284576432826640073 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19157/62500 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19157/62500 : ℝ)..(79547/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (79547/250000 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19157/62500 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (79547/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (79547/250000) (19991/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3tail_chunk_05_lower :
    ((1068478521458958244416926791728158949712 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (19991/62500 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) := by
  have hc0 :
      ((116511990810178473852913003932963548093 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(80381/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell57_nine_term_gt
  have hc1 :
      ((126128290382281925321405756363461220141 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (80381/250000 : ℝ)..(40399/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell56_nine_term_gt
  have hc2 :
      ((125822914691125149309043944438759136075 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (40399/125000 : ℝ)..(16243/50000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell55_nine_term_gt
  have hc3 :
      ((133927879154472528529606513779403619268 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (16243/50000 : ℝ)..(5102/15625 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell54_nine_term_gt
  have hc4 :
      ((134532889941657934406270604998847816053 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (5102/15625 : ℝ)..(82049/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell53_nine_term_gt
  have hc5 :
      ((143163255396751559185392077946910878715 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (82049/250000 : ℝ)..(41233/125000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell52_nine_term_gt
  have hc6 :
      ((143844535391304693333226298595523681868 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (41233/125000 : ℝ)..(82883/250000 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell51_nine_term_gt
  have hc7 :
      ((144546765691185980479068591672289049499 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (82883/250000 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) := by
    exact U3tail_cell50_nine_term_gt
  have h1 :
      ((242640281192460399174318760296424768234 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(40399/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19991/62500 : ℝ)..(80381/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (80381/250000 : ℝ)..(40399/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19991/62500 : ℝ)..(40399/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (80381/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (80381/250000) (40399/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((368463195883585548483362704735183904309 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(16243/50000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19991/62500 : ℝ)..(40399/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (40399/125000 : ℝ)..(16243/50000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19991/62500 : ℝ)..(16243/50000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (40399/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (40399/125000) (16243/50000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((502391075038058077012969218514587523577 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(5102/15625 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19991/62500 : ℝ)..(16243/50000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (16243/50000 : ℝ)..(5102/15625 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19991/62500 : ℝ)..(5102/15625 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (16243/50000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (16243/50000) (5102/15625) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((636923964979716011419239823513435339630 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(82049/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19991/62500 : ℝ)..(5102/15625 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (5102/15625 : ℝ)..(82049/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19991/62500 : ℝ)..(82049/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (5102/15625) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (5102/15625) (82049/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((780087220376467570604631901460346218345 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(41233/125000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19991/62500 : ℝ)..(82049/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (82049/250000 : ℝ)..(41233/125000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19991/62500 : ℝ)..(41233/125000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (82049/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (82049/250000) (41233/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((923931755767772263937858200055869900213 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(82883/250000 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19991/62500 : ℝ)..(41233/125000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (41233/125000 : ℝ)..(82883/250000 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19991/62500 : ℝ)..(82883/250000 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (41233/125000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (41233/125000) (82883/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((1068478521458958244416926791728158949712 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (19991/62500 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (19991/62500 : ℝ)..(82883/250000 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (82883/250000 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (19991/62500 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (82883/250000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (82883/250000) (833/2500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

theorem U3tail_cells_branch_gain_lower :
    ((4476344096831053578607707283996674241536 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (57/224 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) := by
  have h1 :
      ((921728718862877755793072966767878140184 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(3331/12500 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (3331/12500 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (3331/12500) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (3331/12500) (17489/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [U3tail_chunk_00_lower, U3tail_chunk_01_lower]
  have h2 :
      ((2003634901090534127778649661663130740891 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(17489/62500 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (17489/62500 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (17489/62500) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (17489/62500) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, U3tail_chunk_02_lower]
  have h3 :
      ((2594928796209474535365495915835688651751 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(18323/62500 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (18323/62500 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (18323/62500) (19157/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, U3tail_chunk_03_lower]
  have h4 :
      ((3407865575372095334190780492268515291824 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (19157/62500 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (19157/62500) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (19157/62500) (19991/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, U3tail_chunk_04_lower]
  have h5 :
      ((4476344096831053578607707283996674241536 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (57/224 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) := by
    have hsplit :
        (∫ t in (57/224 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) +
          (∫ t in (19991/62500 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) =
        (∫ t in (57/224 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tail_table_gain_exact
          (57/224) (19991/62500) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_tail_table_gain_exact
          (19991/62500) (833/2500) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, U3tail_chunk_05_lower]
  exact h5

theorem U3tail_full_branch_gain_lower :
    ((4487929543618761683413577555148510802093 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (57/224 : ℝ)..(1/3 : ℝ), branchTableGain tailResidual t) := by
  have hsplit :
      (∫ t in (57/224 : ℝ)..(833/2500 : ℝ), branchTableGain tailResidual t) +
        (∫ t in (833/2500 : ℝ)..(1/3 : ℝ), branchTableGain tailResidual t) =
      (∫ t in (57/224 : ℝ)..(1/3 : ℝ), branchTableGain tailResidual t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_tail_table_gain_exact
          (57/224) (833/2500) (by norm_num [a]) (by norm_num) (by norm_num))
      (intervalIntegrable_tail_table_gain_exact
          (833/2500) (1/3) (by norm_num [a]) (by norm_num) (by norm_num))
  rw [← hsplit]
  linarith only [U3tail_cells_branch_gain_lower, tail_clamp_integral_lower_n9]

theorem U3tail_full_U3_gain_lower :
    ((4487929543618761683413577555148510802093 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (57/224 : ℝ)..(1/3 : ℝ), U3H430TableGain t) := by
  have hle : (57/224 : ℝ) ≤ (1/3 : ℝ) := by norm_num
  have heq :
      (∫ t in (57/224 : ℝ)..(1/3 : ℝ), U3H430TableGain t) =
        (∫ t in (57/224 : ℝ)..(1/3 : ℝ), branchTableGain tailResidual t) := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hge : tailCutoff ≤ t := by
      simpa [tailCutoff] using ht.1.le
    simp [U3H430TableGain, hge, not_lt.mpr hge]
  rw [heq]
  exact U3tail_full_branch_gain_lower

end
end ImbalancedChen.Part5UpperTables.OriginalU34
