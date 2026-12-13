import ImbalancedChen.F096InnerQ80Block00
import ImbalancedChen.F096InnerQ80Block01
import ImbalancedChen.F096InnerQ80Blocks02To03
import ImbalancedChen.F096InnerQ80Blocks04To05
import ImbalancedChen.F096InnerQ80Blocks06To07
import ImbalancedChen.F096InnerQ80Blocks08To09
import ImbalancedChen.F096InnerQ80Blocks10To11
import ImbalancedChen.F096DeletedQ80Assembly

/-! Original mask, all 186 strips discharged using the 12 compiled blocks.
This is the analytic certificate, not the parentwise arithmetic root. -/
namespace ImbalancedChen.F096InnerQ80
open ImbalancedChen.Certificates
open PairedV2 PairedV2.FullMask
open P2AdoptedUnion P2PairedSupportFubini P2SemanticGainSetIntegral
open MeasureTheory

theorem all_strips_checked (i : Fin 186) : StripChecked i := by
  have hi := i.isLt
  by_cases h0 : i.val < 16
  · let j : Fin 16 := ⟨i.val - 0, by omega⟩
    have hj : 0 + j.val = i.val := by dsimp [j]; omega
    have he : Fin.castLE (by decide : 16 ≤ 186) j = i := Fin.ext (by simpa using hj)
    simpa only [he] using checkedBlock00 j
  ·
    by_cases h1 : i.val < 32
    · let j : Fin 16 := ⟨i.val - 16, by omega⟩
      have hj : 16 + j.val = i.val := by dsimp [j]; omega
      have he : (⟨16+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
      simpa only [he] using checkedBlock01 j
    ·
      by_cases h2 : i.val < 48
      · let j : Fin 16 := ⟨i.val - 32, by omega⟩
        have hj : 32 + j.val = i.val := by dsimp [j]; omega
        have he : (⟨32+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
        simpa only [he] using checkedBlock02 j
      ·
        by_cases h3 : i.val < 64
        · let j : Fin 16 := ⟨i.val - 48, by omega⟩
          have hj : 48 + j.val = i.val := by dsimp [j]; omega
          have he : (⟨48+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
          simpa only [he] using checkedBlock03 j
        ·
          by_cases h4 : i.val < 80
          · let j : Fin 16 := ⟨i.val - 64, by omega⟩
            have hj : 64 + j.val = i.val := by dsimp [j]; omega
            have he : (⟨64+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
            simpa only [he] using checkedBlock04 j
          ·
            by_cases h5 : i.val < 96
            · let j : Fin 16 := ⟨i.val - 80, by omega⟩
              have hj : 80 + j.val = i.val := by dsimp [j]; omega
              have he : (⟨80+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
              simpa only [he] using checkedBlock05 j
            ·
              by_cases h6 : i.val < 112
              · let j : Fin 16 := ⟨i.val - 96, by omega⟩
                have hj : 96 + j.val = i.val := by dsimp [j]; omega
                have he : (⟨96+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
                simpa only [he] using checkedBlock06 j
              ·
                by_cases h7 : i.val < 128
                · let j : Fin 16 := ⟨i.val - 112, by omega⟩
                  have hj : 112 + j.val = i.val := by dsimp [j]; omega
                  have he : (⟨112+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
                  simpa only [he] using checkedBlock07 j
                ·
                  by_cases h8 : i.val < 144
                  · let j : Fin 16 := ⟨i.val - 128, by omega⟩
                    have hj : 128 + j.val = i.val := by dsimp [j]; omega
                    have he : (⟨128+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
                    simpa only [he] using checkedBlock08 j
                  ·
                    by_cases h9 : i.val < 160
                    · let j : Fin 16 := ⟨i.val - 144, by omega⟩
                      have hj : 144 + j.val = i.val := by dsimp [j]; omega
                      have he : (⟨144+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
                      simpa only [he] using checkedBlock09 j
                    ·
                      by_cases h10 : i.val < 176
                      · let j : Fin 16 := ⟨i.val - 160, by omega⟩
                        have hj : 160 + j.val = i.val := by dsimp [j]; omega
                        have he : (⟨160+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
                        simpa only [he] using checkedBlock10 j
                      ·
                        let j : Fin 10 := ⟨i.val - 176, by omega⟩
                        have hj : 176 + j.val = i.val := by dsimp [j]; omega
                        have he : (⟨176+j.val, by omega⟩ : Fin 186) = i := Fin.ext hj
                        simpa only [he] using checkedBlock11 j

theorem original_inner_integral_strict :
    (55858378943374979 / 100000000000000000000 : ℝ) < integral :=
  integral_lower_of_all_strips all_strips_checked

theorem f096_locked_analytic :
    (558583 / 1000000000 : ℝ) < integral :=
  lt_trans (by norm_num) original_inner_integral_strict

theorem actual_inner_gain_strict :
    (558583 / 1000000000 : ℝ) < unionSemanticIntegral := by
  apply lt_of_lt_of_le _ unionSemanticIntegral_ge_constant
  rw [unionIntegral_eq_integral]
  exact f096_locked_analytic

theorem actual_deleted_three_gains :
    (6453258 / 1000000000 : ℝ) <
      ∫ x in F096ActualDeletedSwitch.deletedDomain, buchstabKernel x :=
  F096DeletedQ80Assembly.deleted_three_gains all_strips_checked

end ImbalancedChen.F096InnerQ80
