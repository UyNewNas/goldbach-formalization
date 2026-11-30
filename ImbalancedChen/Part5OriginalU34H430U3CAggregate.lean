import ImbalancedChen.Part5OriginalU34H430IntegralAggregateBase
import ImbalancedChen.Part5OriginalU34H430U3CFirstNineTerm
import ImbalancedChen.Part5OriginalU34H430U3CNextEight
import ImbalancedChen.Part5OriginalU34H430U3CNextEightB
import ImbalancedChen.Part5OriginalU34H430U3CNextFour
import ImbalancedChen.Part5OriginalU34H430U3CRemaining01
import ImbalancedChen.Part5OriginalU34H430U3CRemaining02
import ImbalancedChen.Part5OriginalU34H430U3CRemaining03
import ImbalancedChen.Part5OriginalU34H430U3CRemaining04
import ImbalancedChen.Part5OriginalU34H430U3CRemaining05
import ImbalancedChen.Part5OriginalU34H430U3CRemaining06
import ImbalancedChen.Part5OriginalU34H430U3CRemaining07
import ImbalancedChen.Part5OriginalU34H430U3CRemaining08
import ImbalancedChen.Part5OriginalU34H430U3CRemaining09

/-! Kernel aggregation of all 90 contiguous original U3-C cells. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem U3C_shared_chunk_00_lower :
    ((2485400379039736218646426136544509986 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (25/128 : ℝ)..(500313/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((60184451721538610067696382857553603 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(488637/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_first_cell_n9_gain_gt
  have hc1 :
      ((296816206977192567312283569653318368 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (488637/2500000 : ℝ)..(98061/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell190_nine_term_gt
  have hc2 :
      ((312149105426488676321084308054740744 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (98061/500000 : ℝ)..(491973/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell189_nine_term_gt
  have hc3 :
      ((328117000337245513810809113484701873 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (491973/2500000 : ℝ)..(493641/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell188_nine_term_gt
  have hc4 :
      ((344871894452546328737188413559936635 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (493641/2500000 : ℝ)..(495309/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell187_nine_term_gt
  have hc5 :
      ((362430044086621043578051071033777835 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (495309/2500000 : ℝ)..(496977/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell186_nine_term_gt
  have hc6 :
      ((380808175714218415593725644989179243 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (496977/2500000 : ℝ)..(99729/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell185_nine_term_gt
  have hc7 :
      ((400023500323885063225587632911301685 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (99729/500000 : ℝ)..(500313/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell184_nine_term_gt
  have h1 :
      ((357000658698731177379979952510871971 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(98061/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(488637/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (488637/2500000 : ℝ)..(98061/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(98061/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (488637/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (488637/2500000) (98061/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((669149764125219853701064260565612715 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(491973/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(98061/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (98061/500000 : ℝ)..(491973/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(491973/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (98061/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (98061/500000) (491973/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((997266764462465367511873374050314588 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(493641/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(491973/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (491973/2500000 : ℝ)..(493641/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(493641/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (491973/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (491973/2500000) (493641/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((1342138658915011696249061787610251223 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(495309/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(493641/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (493641/2500000 : ℝ)..(495309/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(495309/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (493641/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (493641/2500000) (495309/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((1704568703001632739827112858644029058 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(496977/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(495309/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (495309/2500000 : ℝ)..(496977/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(496977/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (495309/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (495309/2500000) (496977/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((2085376878715851155420838503633208301 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(99729/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(496977/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (496977/2500000 : ℝ)..(99729/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(99729/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (496977/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (496977/2500000) (99729/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((2485400379039736218646426136544509986 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(500313/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(99729/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (99729/500000 : ℝ)..(500313/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(500313/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (99729/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (99729/500000) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_shared_chunk_01_lower :
    ((4053925863613934671616274642200143918 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (500313/2500000 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((420093728305633703958867708820709515 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(501981/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell183_nine_term_gt
  have hc1 :
      ((441755087527825206824648684420448225 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (501981/2500000 : ℝ)..(503649/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell182_nine_term_gt
  have hc2 :
      ((465041775641861981267465048898783070 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (503649/2500000 : ℝ)..(505317/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell181_nine_term_gt
  have hc3 :
      ((489989026653147379796422502748364168 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (505317/2500000 : ℝ)..(101397/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell180_nine_term_gt
  have hc4 :
      ((515757650934956057748549779216425514 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (101397/500000 : ℝ)..(508653/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell179_nine_term_gt
  have hc5 :
      ((542365677996386061959909889596558473 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (508653/2500000 : ℝ)..(510321/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell178_nine_term_gt
  have hc6 :
      ((572545498182926150279252679295530786 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (510321/2500000 : ℝ)..(511989/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell177_nine_term_gt
  have hc7 :
      ((606377418371198129781158349203324167 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (511989/2500000 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell176_nine_term_gt
  have h1 :
      ((861848815833458910783516393241157740 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(503649/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (500313/2500000 : ℝ)..(501981/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (501981/2500000 : ℝ)..(503649/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (500313/2500000 : ℝ)..(503649/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (501981/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (501981/2500000) (503649/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((1326890591475320892050981442139940810 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(505317/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (500313/2500000 : ℝ)..(503649/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (503649/2500000 : ℝ)..(505317/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (500313/2500000 : ℝ)..(505317/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (503649/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (503649/2500000) (505317/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((1816879618128468271847403944888304978 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(101397/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (500313/2500000 : ℝ)..(505317/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (505317/2500000 : ℝ)..(101397/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (500313/2500000 : ℝ)..(101397/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (505317/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (505317/2500000) (101397/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((2332637269063424329595953724104730492 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(508653/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (500313/2500000 : ℝ)..(101397/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (101397/500000 : ℝ)..(508653/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (500313/2500000 : ℝ)..(508653/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (101397/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (101397/500000) (508653/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((2875002947059810391555863613701288965 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(510321/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (500313/2500000 : ℝ)..(508653/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (508653/2500000 : ℝ)..(510321/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (500313/2500000 : ℝ)..(510321/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (508653/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (508653/2500000) (510321/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((3447548445242736541835116292996819751 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(511989/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (500313/2500000 : ℝ)..(510321/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (510321/2500000 : ℝ)..(511989/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (500313/2500000 : ℝ)..(511989/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (510321/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (510321/2500000) (511989/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((4053925863613934671616274642200143918 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (500313/2500000 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (500313/2500000 : ℝ)..(511989/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (511989/2500000 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (500313/2500000 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (511989/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (511989/2500000) (513657/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_shared_chunk_02_lower :
    ((6265217056337317576430012517969129386 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (513657/2500000 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((641254509636102654824712266696402514 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(20613/100000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell175_nine_term_gt
  have hc1 :
      ((677200366624453175562812470105956179 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (20613/100000 : ℝ)..(516993/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell174_nine_term_gt
  have hc2 :
      ((714301846003855231366587419887321047 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (516993/2500000 : ℝ)..(518661/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell173_nine_term_gt
  have hc3 :
      ((756554564631962880971083827673134287 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (518661/2500000 : ℝ)..(520329/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell172_nine_term_gt
  have hc4 :
      ((800122663310068557665543066449935895 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (520329/2500000 : ℝ)..(521997/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell171_nine_term_gt
  have hc5 :
      ((845036665400756765444919222741786647 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (521997/2500000 : ℝ)..(104733/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell170_nine_term_gt
  have hc6 :
      ((891424763681697835164570723082204227 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (104733/500000 : ℝ)..(525333/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell169_nine_term_gt
  have hc7 :
      ((939321677048420475429783521332388590 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (525333/2500000 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell168_nine_term_gt
  have h1 :
      ((1318454876260555830387524736802358693 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(516993/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (513657/2500000 : ℝ)..(20613/100000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (20613/100000 : ℝ)..(516993/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (513657/2500000 : ℝ)..(516993/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (20613/100000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (20613/100000) (516993/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((2032756722264411061754112156689679740 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(518661/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (513657/2500000 : ℝ)..(516993/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (516993/2500000 : ℝ)..(518661/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (513657/2500000 : ℝ)..(518661/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (516993/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (516993/2500000) (518661/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((2789311286896373942725195984362814027 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(520329/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (513657/2500000 : ℝ)..(518661/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (518661/2500000 : ℝ)..(520329/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (513657/2500000 : ℝ)..(520329/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (518661/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (518661/2500000) (520329/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((3589433950206442500390739050812749922 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(521997/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (513657/2500000 : ℝ)..(520329/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (520329/2500000 : ℝ)..(521997/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (513657/2500000 : ℝ)..(521997/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (520329/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (520329/2500000) (521997/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((4434470615607199265835658273554536569 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(104733/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (513657/2500000 : ℝ)..(521997/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (521997/2500000 : ℝ)..(104733/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (513657/2500000 : ℝ)..(104733/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (521997/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (521997/2500000) (104733/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((5325895379288897101000228996636740796 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(525333/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (513657/2500000 : ℝ)..(104733/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (104733/500000 : ℝ)..(525333/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (513657/2500000 : ℝ)..(525333/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (104733/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (104733/500000) (525333/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((6265217056337317576430012517969129386 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (513657/2500000 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (513657/2500000 : ℝ)..(525333/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (525333/2500000 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (513657/2500000 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (525333/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (525333/2500000) (527001/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_shared_chunk_03_lower :
    ((9452326028208672688796554323061308891 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (527001/2500000 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((988852117770403994276823747735474543 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(528669/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell167_nine_term_gt
  have hc1 :
      ((1040055138627298427461513762737016133 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (528669/2500000 : ℝ)..(530337/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell166_nine_term_gt
  have hc2 :
      ((1093073654201811095595349056000612248 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (530337/2500000 : ℝ)..(106401/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell165_nine_term_gt
  have hc3 :
      ((1147951741269163470100103131786115206 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (106401/500000 : ℝ)..(533673/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell164_nine_term_gt
  have hc4 :
      ((1204897542975119021211067238001260677 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (533673/2500000 : ℝ)..(535341/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell163_nine_term_gt
  have hc5 :
      ((1263906890477127565984206957686755794 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (535341/2500000 : ℝ)..(537009/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell162_nine_term_gt
  have hc6 :
      ((1325089424622784012351882723919011898 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (537009/2500000 : ℝ)..(538677/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell161_nine_term_gt
  have hc7 :
      ((1388499518264965101815607705195062392 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (538677/2500000 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell160_nine_term_gt
  have h1 :
      ((2028907256397702421738337510472490676 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(530337/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (527001/2500000 : ℝ)..(528669/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (528669/2500000 : ℝ)..(530337/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (527001/2500000 : ℝ)..(530337/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (528669/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (528669/2500000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((3121980910599513517333686566473102924 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(106401/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (527001/2500000 : ℝ)..(530337/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (530337/2500000 : ℝ)..(106401/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (527001/2500000 : ℝ)..(106401/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (530337/2500000) (106401/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((4269932651868676987433789698259218130 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(533673/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (527001/2500000 : ℝ)..(106401/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (106401/500000 : ℝ)..(533673/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (527001/2500000 : ℝ)..(533673/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (106401/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (106401/500000) (533673/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((5474830194843796008644856936260478807 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(535341/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (527001/2500000 : ℝ)..(533673/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (533673/2500000 : ℝ)..(535341/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (527001/2500000 : ℝ)..(535341/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (533673/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (533673/2500000) (535341/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((6738737085320923574629063893947234601 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(537009/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (527001/2500000 : ℝ)..(535341/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (535341/2500000 : ℝ)..(537009/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (527001/2500000 : ℝ)..(537009/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (535341/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (535341/2500000) (537009/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((8063826509943707586980946617866246499 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(538677/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (527001/2500000 : ℝ)..(537009/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (537009/2500000 : ℝ)..(538677/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (527001/2500000 : ℝ)..(538677/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (537009/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (537009/2500000) (538677/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((9452326028208672688796554323061308891 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (527001/2500000 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (527001/2500000 : ℝ)..(538677/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (538677/2500000 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (527001/2500000 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (538677/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (538677/2500000) (108069/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_shared_chunk_04_lower :
    ((13708309752924824691770089066480640209 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (108069/500000 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((1454359850050775682133754191144995105 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(542013/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell159_nine_term_gt
  have hc1 :
      ((1522732774443860930153581873243997870 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (542013/2500000 : ℝ)..(543681/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell158_nine_term_gt
  have hc2 :
      ((1593806134649341445625621036889907572 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (543681/2500000 : ℝ)..(545349/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell157_nine_term_gt
  have hc3 :
      ((1667649756755965903707485300117017161 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (545349/2500000 : ℝ)..(547017/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell156_nine_term_gt
  have hc4 :
      ((1744382698874068312799749828090283964 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (547017/2500000 : ℝ)..(109737/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell155_nine_term_gt
  have hc5 :
      ((1824249185103228931409208021399020249 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (109737/500000 : ℝ)..(550353/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell154_nine_term_gt
  have hc6 :
      ((1907316435280190960257146146365223824 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (550353/2500000 : ℝ)..(552021/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell153_nine_term_gt
  have hc7 :
      ((1993812917767392525683542669230194464 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (552021/2500000 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell152_nine_term_gt
  have h1 :
      ((2977092624494636612287336064388992975 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(543681/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (108069/500000 : ℝ)..(542013/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (542013/2500000 : ℝ)..(543681/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (108069/500000 : ℝ)..(543681/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (542013/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (542013/2500000) (543681/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((4570898759143978057912957101278900547 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(545349/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (108069/500000 : ℝ)..(543681/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (543681/2500000 : ℝ)..(545349/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (108069/500000 : ℝ)..(545349/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (543681/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (543681/2500000) (545349/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((6238548515899943961620442401395917708 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(547017/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (108069/500000 : ℝ)..(545349/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (545349/2500000 : ℝ)..(547017/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (108069/500000 : ℝ)..(547017/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (545349/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (545349/2500000) (547017/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((7982931214774012274420192229486201672 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(109737/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (108069/500000 : ℝ)..(547017/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (547017/2500000 : ℝ)..(109737/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (108069/500000 : ℝ)..(109737/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (547017/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (547017/2500000) (109737/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((9807180399877241205829400250885221921 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(550353/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (108069/500000 : ℝ)..(109737/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (109737/500000 : ℝ)..(550353/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (108069/500000 : ℝ)..(550353/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (109737/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (109737/500000) (550353/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((11714496835157432166086546397250445745 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(552021/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (108069/500000 : ℝ)..(550353/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (550353/2500000 : ℝ)..(552021/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (108069/500000 : ℝ)..(552021/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (550353/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (550353/2500000) (552021/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((13708309752924824691770089066480640209 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (108069/500000 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (108069/500000 : ℝ)..(552021/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (552021/2500000 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (108069/500000 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (552021/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (552021/2500000) (553689/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_shared_chunk_05_lower :
    ((19521542774622242672626816506996211730 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (553689/2500000 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((2083830948365532421766706092113376602 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(555357/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell151_nine_term_gt
  have hc1 :
      ((2177621892168564413439627935046630516 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (555357/2500000 : ℝ)..(22281/100000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell150_nine_term_gt
  have hc2 :
      ((2275288989047324458618292520439906445 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (22281/100000 : ℝ)..(558693/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell149_nine_term_gt
  have hc3 :
      ((2376939014463809616014756666926743321 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (558693/2500000 : ℝ)..(560361/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell148_nine_term_gt
  have hc4 :
      ((2482682418486911339433769741694993866 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (560361/2500000 : ℝ)..(562029/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell147_nine_term_gt
  have hc5 :
      ((2592633471281542287565285682700869950 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (562029/2500000 : ℝ)..(563697/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell146_nine_term_gt
  have hc6 :
      ((2706910415420269587194991241386430559 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (563697/2500000 : ℝ)..(113073/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell145_nine_term_gt
  have hc7 :
      ((2825635625388288548593386626687260471 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (113073/500000 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell144_nine_term_gt
  have h1 :
      ((4261452840534096835206334027160007118 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(22281/100000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (553689/2500000 : ℝ)..(555357/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (555357/2500000 : ℝ)..(22281/100000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (553689/2500000 : ℝ)..(22281/100000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (555357/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (555357/2500000) (22281/100000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((6536741829581421293824626547599913563 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(558693/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (553689/2500000 : ℝ)..(22281/100000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (22281/100000 : ℝ)..(558693/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (553689/2500000 : ℝ)..(558693/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (22281/100000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (22281/100000) (558693/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((8913680844045230909839383214526656884 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(560361/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (553689/2500000 : ℝ)..(558693/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (558693/2500000 : ℝ)..(560361/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (553689/2500000 : ℝ)..(560361/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (558693/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (558693/2500000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((11396363262532142249273152956221650750 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(562029/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (553689/2500000 : ℝ)..(560361/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (560361/2500000 : ℝ)..(562029/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (553689/2500000 : ℝ)..(562029/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (560361/2500000) (562029/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((13988996733813684536838438638922520700 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(563697/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (553689/2500000 : ℝ)..(562029/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (562029/2500000 : ℝ)..(563697/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (553689/2500000 : ℝ)..(563697/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (562029/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (562029/2500000) (563697/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((16695907149233954124033429880308951259 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(113073/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (553689/2500000 : ℝ)..(563697/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (563697/2500000 : ℝ)..(113073/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (553689/2500000 : ℝ)..(113073/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (563697/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (563697/2500000) (113073/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((19521542774622242672626816506996211730 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (553689/2500000 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (553689/2500000 : ℝ)..(113073/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (113073/500000 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (553689/2500000 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (113073/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (113073/500000) (567033/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_shared_chunk_06_lower :
    ((27456941580922460272971287452655642868 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (567033/2500000 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((2948935774675837195100160639739418901 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(568701/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell143_nine_term_gt
  have hc1 :
      ((3076942010877085651965652708067848681 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (568701/2500000 : ℝ)..(570369/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell142_nine_term_gt
  have hc2 :
      ((3209790139241272649031424735734653912 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (570369/2500000 : ℝ)..(572037/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell141_nine_term_gt
  have hc3 :
      ((3347620815150553585404982726111129133 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (572037/2500000 : ℝ)..(114741/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell140_nine_term_gt
  have hc4 :
      ((3490579746029829103090177514105079009 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (114741/500000 : ℝ)..(575373/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell139_nine_term_gt
  have hc5 :
      ((3638817903226923138216037214583806154 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (575373/2500000 : ℝ)..(577041/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell138_nine_term_gt
  have hc6 :
      ((3792491744437062688370482140605865614 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (577041/2500000 : ℝ)..(578709/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell137_nine_term_gt
  have hc7 :
      ((3951763447283896261792369773707841464 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (578709/2500000 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell136_nine_term_gt
  have h1 :
      ((6025877785552922847065813347807267582 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(570369/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (567033/2500000 : ℝ)..(568701/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (568701/2500000 : ℝ)..(570369/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (567033/2500000 : ℝ)..(570369/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (568701/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (568701/2500000) (570369/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((9235667924794195496097238083541921494 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(572037/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (567033/2500000 : ℝ)..(570369/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (570369/2500000 : ℝ)..(572037/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (567033/2500000 : ℝ)..(572037/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (570369/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (570369/2500000) (572037/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((12583288739944749081502220809653050627 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(114741/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (567033/2500000 : ℝ)..(572037/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (572037/2500000 : ℝ)..(114741/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (567033/2500000 : ℝ)..(114741/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (572037/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (572037/2500000) (114741/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((16073868485974578184592398323758129636 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(575373/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (567033/2500000 : ℝ)..(114741/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (114741/500000 : ℝ)..(575373/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (567033/2500000 : ℝ)..(575373/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (114741/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (114741/500000) (575373/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((19712686389201501322808435538341935790 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(577041/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (567033/2500000 : ℝ)..(575373/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (575373/2500000 : ℝ)..(577041/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (567033/2500000 : ℝ)..(577041/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (575373/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (575373/2500000) (577041/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((23505178133638564011178917678947801404 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(578709/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (567033/2500000 : ℝ)..(577041/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (577041/2500000 : ℝ)..(578709/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (567033/2500000 : ℝ)..(578709/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (577041/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (577041/2500000) (578709/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((27456941580922460272971287452655642868 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (567033/2500000 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (567033/2500000 : ℝ)..(578709/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (578709/2500000 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (567033/2500000 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (578709/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (578709/2500000) (580377/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_shared_chunk_07_lower :
    ((22355944148175461748274943875282785113 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (580377/2500000 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((4116801154710503804971151536116691309 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (580377/2500000 : ℝ)..(116409/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell135_nine_term_gt
  have hc1 :
      ((4287779232878256240363875750737296493 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (116409/500000 : ℝ)..(583713/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell134_nine_term_gt
  have hc2 :
      ((4464878542319257188130285498640840797 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (583713/2500000 : ℝ)..(585381/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell133_nine_term_gt
  have hc3 :
      ((4648286723139755110749399825721871811 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (585381/2500000 : ℝ)..(587049/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell132_nine_term_gt
  have hc4 :
      ((4838198495127689404060231264066084703 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (587049/2500000 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell131_nine_term_gt
  have h1 :
      ((8404580387588760045335027286853987802 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (580377/2500000 : ℝ)..(583713/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (580377/2500000 : ℝ)..(116409/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (116409/500000 : ℝ)..(583713/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (580377/2500000 : ℝ)..(583713/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (580377/2500000) (116409/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (116409/500000) (583713/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((12869458929908017233465312785494828599 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (580377/2500000 : ℝ)..(585381/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (580377/2500000 : ℝ)..(583713/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (583713/2500000 : ℝ)..(585381/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (580377/2500000 : ℝ)..(585381/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (580377/2500000) (583713/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (583713/2500000) (585381/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((17517745653047772344214712611216700410 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (580377/2500000 : ℝ)..(587049/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (580377/2500000 : ℝ)..(585381/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (585381/2500000 : ℝ)..(587049/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (580377/2500000 : ℝ)..(587049/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (580377/2500000) (585381/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (585381/2500000) (587049/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((22355944148175461748274943875282785113 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (580377/2500000 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (580377/2500000 : ℝ)..(587049/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (587049/2500000 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (580377/2500000 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (580377/2500000) (587049/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (587049/2500000) (588717/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  exact h4

theorem U3C_shared_prefix_branch_gain_lower :
    ((105299607583844650541132404521190372101 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (25/128 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) := by
  have h1 :
      ((6539326242653670890262700778744653904 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(500313/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (500313/2500000 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (500313/2500000) (513657/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [U3C_shared_chunk_00_lower, U3C_shared_chunk_01_lower]
  have h2 :
      ((12804543298990988466692713296713783290 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(513657/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (513657/2500000 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (513657/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (513657/2500000) (527001/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, U3C_shared_chunk_02_lower]
  have h3 :
      ((22256869327199661155489267619775092181 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (527001/2500000 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (527001/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (527001/2500000) (108069/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, U3C_shared_chunk_03_lower]
  have h4 :
      ((35965179080124485847259356686255732390 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(108069/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (108069/500000 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (108069/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (108069/500000) (553689/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, U3C_shared_chunk_04_lower]
  have h5 :
      ((55486721854746728519886173193251944120 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(553689/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (553689/2500000 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (553689/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (553689/2500000) (567033/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, U3C_shared_chunk_05_lower]
  have h6 :
      ((82943663435669188792857460645907586988 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(567033/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (567033/2500000 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (567033/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (567033/2500000) (580377/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, U3C_shared_chunk_06_lower]
  have h7 :
      ((105299607583844650541132404521190372101 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(580377/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (580377/2500000 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (580377/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (580377/2500000) (588717/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, U3C_shared_chunk_07_lower]
  exact h7

private theorem U3C_suffix_chunk_00_lower :
    ((46393279687187313395155045557151890437 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (588717/2500000 : ℝ)..(602061/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((5034815973677806509937947653386568631 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(118077/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell130_nine_term_gt
  have hc1 :
      ((5238349002512966591703206735920427573 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (118077/500000 : ℝ)..(592053/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell129_nine_term_gt
  have hc2 :
      ((5449015504250814890510782886782501975 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (592053/2500000 : ℝ)..(593721/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell128_nine_term_gt
  have hc3 :
      ((5667041849941423577657839034587424905 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (593721/2500000 : ℝ)..(595389/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell127_nine_term_gt
  have hc4 :
      ((5892663248784378535763175474072769252 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (595389/2500000 : ℝ)..(597057/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell126_nine_term_gt
  have hc5 :
      ((6126124159323716338617706006210237734 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (597057/2500000 : ℝ)..(23949/100000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell125_nine_term_gt
  have hc6 :
      ((6367678723516798107061101620999173240 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (23949/100000 : ℝ)..(600393/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell124_nine_term_gt
  have hc7 :
      ((6617591225179408843903286145192787127 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (600393/2500000 : ℝ)..(602061/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell123_nine_term_gt
  have h1 :
      ((10273164976190773101641154389306996204 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(592053/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(118077/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (118077/500000 : ℝ)..(592053/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(592053/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (118077/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (118077/500000) (592053/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((15722180480441587992151937276089498179 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(593721/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(592053/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (592053/2500000 : ℝ)..(593721/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(593721/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (592053/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (592053/2500000) (593721/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((21389222330383011569809776310676923084 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(595389/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(593721/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (593721/2500000 : ℝ)..(595389/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(595389/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (593721/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (593721/2500000) (595389/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((27281885579167390105572951784749692336 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(597057/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(595389/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (595389/2500000 : ℝ)..(597057/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(597057/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (595389/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (595389/2500000) (597057/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((33408009738491106444190657790959930070 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(23949/100000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(597057/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (597057/2500000 : ℝ)..(23949/100000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(23949/100000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (597057/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (597057/2500000) (23949/100000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((39775688462007904551251759411959103310 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(600393/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(23949/100000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (23949/100000 : ℝ)..(600393/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(600393/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (23949/100000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (23949/100000) (600393/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((46393279687187313395155045557151890437 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(602061/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(600393/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (600393/2500000 : ℝ)..(602061/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(602061/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (600393/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (600393/2500000) (602061/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_suffix_chunk_01_lower :
    ((63036659796718040091977356377956299343 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (602061/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((6876136574424947528528882172679514742 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(603729/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell122_nine_term_gt
  have hc1 :
      ((7143600819841476894833770631233389796 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (603729/2500000 : ℝ)..(605397/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell121_nine_term_gt
  have hc2 :
      ((7420281690287697362406650280726150963 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (605397/2500000 : ℝ)..(121413/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell120_nine_term_gt
  have hc3 :
      ((7706489168338783713913486320121959745 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (121413/500000 : ℝ)..(608733/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell119_nine_term_gt
  have hc4 :
      ((8002546097576808064269141987872429277 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (608733/2500000 : ℝ)..(610401/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell118_nine_term_gt
  have hc5 :
      ((8308788826099658280867573607807022605 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (610401/2500000 : ℝ)..(612069/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell117_nine_term_gt
  have hc6 :
      ((8625567888818624018028388862889109978 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (612069/2500000 : ℝ)..(613737/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell116_nine_term_gt
  have hc7 :
      ((8953248731330044229129462514626722237 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (613737/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell115_nine_term_gt
  have h1 :
      ((14019737394266424423362652803912904538 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(605397/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (602061/2500000 : ℝ)..(603729/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (603729/2500000 : ℝ)..(605397/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (602061/2500000 : ℝ)..(605397/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (603729/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (603729/2500000) (605397/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((21440019084554121785769303084639055501 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(121413/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (602061/2500000 : ℝ)..(605397/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (605397/2500000 : ℝ)..(121413/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (602061/2500000 : ℝ)..(121413/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (605397/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (605397/2500000) (121413/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((29146508252892905499682789404761015246 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(608733/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (602061/2500000 : ℝ)..(121413/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (121413/500000 : ℝ)..(608733/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (602061/2500000 : ℝ)..(608733/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (121413/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (121413/500000) (608733/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((37149054350469713563951931392633444523 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(610401/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (602061/2500000 : ℝ)..(608733/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (608733/2500000 : ℝ)..(610401/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (602061/2500000 : ℝ)..(610401/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (608733/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (608733/2500000) (610401/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((45457843176569371844819505000440467128 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(612069/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (602061/2500000 : ℝ)..(610401/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (610401/2500000 : ℝ)..(612069/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (602061/2500000 : ℝ)..(612069/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (610401/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (610401/2500000) (612069/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((54083411065387995862847893863329577106 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(613737/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (602061/2500000 : ℝ)..(612069/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (612069/2500000 : ℝ)..(613737/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (602061/2500000 : ℝ)..(613737/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (612069/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (612069/2500000) (613737/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((63036659796718040091977356377956299343 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (602061/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (602061/2500000 : ℝ)..(613737/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (613737/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (602061/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (613737/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (613737/2500000) (123081/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_suffix_chunk_02_lower :
    ((84864525739254698338098268544366795527 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (123081/500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((9292212478382713769770211225321577743 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(617073/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell114_nine_term_gt
  have hc1 :
      ((9642856750222527208634469538788673466 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (617073/2500000 : ℝ)..(618741/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell113_nine_term_gt
  have hc2 :
      ((10005596530381800337494778654996629243 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (618741/2500000 : ℝ)..(620409/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell112_nine_term_gt
  have hc3 :
      ((10380865088795922930030369616696552873 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (620409/2500000 : ℝ)..(622077/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell111_nine_term_gt
  have hc4 :
      ((10769114964477935845983332376957019644 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (622077/2500000 : ℝ)..(124749/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell110_nine_term_gt
  have hc5 :
      ((11170819012366250502168888646414616004 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (124749/500000 : ℝ)..(625413/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell109_nine_term_gt
  have hc6 :
      ((11586471519386542889649527203866857195 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (625413/2500000 : ℝ)..(627081/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell108_nine_term_gt
  have hc7 :
      ((12016589395241004854366691281324869359 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (627081/2500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell107_nine_term_gt
  have h1 :
      ((18935069228605240978404680764110251209 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(618741/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (123081/500000 : ℝ)..(617073/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (617073/2500000 : ℝ)..(618741/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (123081/500000 : ℝ)..(618741/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (617073/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (617073/2500000) (618741/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((28940665758987041315899459419106880452 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(620409/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (123081/500000 : ℝ)..(618741/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (618741/2500000 : ℝ)..(620409/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (123081/500000 : ℝ)..(620409/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (618741/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (618741/2500000) (620409/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((39321530847782964245929829035803433325 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(622077/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (123081/500000 : ℝ)..(620409/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (620409/2500000 : ℝ)..(622077/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (123081/500000 : ℝ)..(622077/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (620409/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (620409/2500000) (622077/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((50090645812260900091913161412760452969 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(124749/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (123081/500000 : ℝ)..(622077/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (622077/2500000 : ℝ)..(124749/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (123081/500000 : ℝ)..(124749/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (622077/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (622077/2500000) (124749/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  have h5 :
      ((61261464824627150594082050059175068973 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(625413/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (123081/500000 : ℝ)..(124749/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (124749/500000 : ℝ)..(625413/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (123081/500000 : ℝ)..(625413/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (124749/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (124749/500000) (625413/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h4, hc5]
  have h6 :
      ((72847936344013693483731577263041926168 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(627081/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (123081/500000 : ℝ)..(625413/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (625413/2500000 : ℝ)..(627081/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (123081/500000 : ℝ)..(627081/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (625413/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (625413/2500000) (627081/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h5, hc6]
  have h7 :
      ((84864525739254698338098268544366795527 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (123081/500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (123081/500000 : ℝ)..(627081/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (627081/2500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (123081/500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (627081/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (627081/2500000) (628749/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h6, hc7]
  exact h7

private theorem U3C_suffix_chunk_03_lower :
    ((59057116446140100125806186439181060705 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (628749/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
  have hc0 :
      ((12461713443962508411425090960190091737 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (628749/2500000 : ℝ)..(630417/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell106_nine_term_gt
  have hc1 :
      ((12922409722854586049331762839312696202 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (630417/2500000 : ℝ)..(126417/500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell105_nine_term_gt
  have hc2 :
      ((13399270996088210759477559786858958266 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (126417/500000 : ℝ)..(633753/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell104_nine_term_gt
  have hc3 :
      ((13892918290952116806414813928138415205 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (633753/2500000 : ℝ)..(635421/2500000 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell103_nine_term_gt
  have hc4 :
      ((6380803992282678099156958924680899295 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (635421/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
    exact U3C_cell102_nine_term_gt
  have h1 :
      ((25384123166817094460756853799502787939 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (628749/2500000 : ℝ)..(126417/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (628749/2500000 : ℝ)..(630417/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (630417/2500000 : ℝ)..(126417/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (628749/2500000 : ℝ)..(126417/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (628749/2500000) (630417/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (630417/2500000) (126417/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [hc0, hc1]
  have h2 :
      ((38783394162905305220234413586361746205 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (628749/2500000 : ℝ)..(633753/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (628749/2500000 : ℝ)..(126417/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (126417/500000 : ℝ)..(633753/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (628749/2500000 : ℝ)..(633753/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (628749/2500000) (126417/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (126417/500000) (633753/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, hc2]
  have h3 :
      ((52676312453857422026649227514500161410 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (628749/2500000 : ℝ)..(635421/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (628749/2500000 : ℝ)..(633753/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (633753/2500000 : ℝ)..(635421/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (628749/2500000 : ℝ)..(635421/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (628749/2500000) (633753/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (633753/2500000) (635421/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, hc3]
  have h4 :
      ((59057116446140100125806186439181060705 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (628749/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (628749/2500000 : ℝ)..(635421/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (635421/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (628749/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (628749/2500000) (635421/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (635421/2500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h3, hc4]
  exact h4

private theorem U3C_suffix_branch_gain_lower :
    ((253351581669300151951036856918656046012 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (588717/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
  have h1 :
      ((109429939483905353487132401935108189780 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(602061/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (602061/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (602061/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (602061/2500000) (123081/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [U3C_suffix_chunk_00_lower, U3C_suffix_chunk_01_lower]
  have h2 :
      ((194294465223160051825230670479474985307 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(123081/500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (123081/500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (123081/500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (123081/500000) (628749/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h1, U3C_suffix_chunk_02_lower]
  have h3 :
      ((253351581669300151951036856918656046012 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (588717/2500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (628749/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (588717/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (628749/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (628749/2500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [h2, U3C_suffix_chunk_03_lower]
  exact h3

theorem U3C_full_branch_gain_lower :
    ((358651189253144802492169261439846418113 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (25/128 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
  have h1 :
      ((358651189253144802492169261439846418113 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (25/128 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
    have hsplit :
        (∫ t in (25/128 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) +
          (∫ t in (588717/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) =
        (∫ t in (25/128 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_main_table_gain_exact
          (25/128) (588717/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
        (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))
    rw [← hsplit]
    linarith only [U3C_shared_prefix_branch_gain_lower, U3C_suffix_branch_gain_lower]
  exact h1

theorem U3C_full_U3_gain_lower :
    ((358651189253144802492169261439846418113 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (25/128 : ℝ)..(57/224 : ℝ), U3H430TableGain t) := by
  have hle : (25/128 : ℝ) ≤ (57/224 : ℝ) := by norm_num
  have heq :
      (∫ t in (25/128 : ℝ)..(57/224 : ℝ), U3H430TableGain t) =
        (∫ t in (25/128 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hcut : t < tailCutoff := by
      simpa [tailCutoff] using ht.2
    simp [U3H430TableGain, hcut, not_le.mpr hcut]
  rw [heq]
  exact U3C_full_branch_gain_lower

end
end ImbalancedChen.Part5UpperTables.OriginalU34
