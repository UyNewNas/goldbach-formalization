import DirectProviderCore
import SourceBinding
import ImbalancedChen.P4AOriginalCompactConcretePartition

open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition
open Certificates.P2HistoricQ80DefectLookup
open F031V31
namespace F031V31DFS11297

def tableValues : List (ℕ × HistoricNode) := [
  (33007, ⟨17507699619957215737244, 17507699630906519030832, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33008, ⟨17580423524065661506763, 17580423535060777784843, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33245, ⟨34693770021292323480401, 34693770043145117083085, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33246, ⟨34765467427804507317245, 34765467449703113904421, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33726, ⟨68698486440016347727966, 68698486483905186871302, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33727, ⟨68768195295130950711499, 68768195339065602839327, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33760, ⟨71066335452224094062245, 71066335497670574678309, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33761, ⟨71135907910418754436936, 71135907955911048037492, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33770, ⟨71761879927704932094492, 71761879973609542555476, 1208925819614629174706176, 1208925819614629174706176⟩),
  (33771, ⟨71831412370681834103778, 71831412416632257549254, 1208925819614629174706176, 1208925819614629174706176⟩),
  (196608, ⟨4072577189591136134353447, 4072577200158305708266192, 4072577193963467001384096, 4072577202231668165706581⟩)
]
def prefixValues : List (ℕ × Pair) := [
  (239, (63692737497192513927, 63692745660214064791)),
  (477, (251291545038448915709, 251291561236730500316)),
  (958, (994449772897738194540, 994449805071547923397)),
  (992, (1064864630225190381068, 1064864663515693062281)),
  (1002, (1086014970437606080486, 1086015004056245830241)),
  (163840, (3203032806829737077676944, 3203032813715287682814504))
]
def logs : List (ℚ × I80) := [
  (((152 : ℚ) / 151), ⟨7979737352619483144122, 7979737352619483144189⟩),
  (((157035 : ℚ) / 156442), ⟨4573821148992027338074, 4573821148992027338139⟩)
]
def entries : List (Bounds × RowPayload) := [
  (⟨(158334976000 : ℤ), (159383552000 : ℤ), (153788743680 : ℤ), (154371686400 : ℤ)⟩, ⟨[
    ⟨((2560699 : ℚ) / 36864000), ⟨((57 : ℚ) / 64), ((-3 : ℚ) / 2), (0 : ℚ), (0 : ℚ)⟩, .above⟩,
    ⟨((1292797 : ℚ) / 18432000), ⟨((57 : ℚ) / 64), ((-3 : ℚ) / 2), (0 : ℚ), (0 : ℚ)⟩, .above⟩
  ], (9537838653399410418 : ℤ)⟩)
]
def rows : List Row := boundRows toRect entries
def t : TableProvider := fun i => fetchO i tableValues
def a : PrefixProvider := fun n => fetchO n prefixValues
def L : LogProvider := logCatalog logs

theorem logs_checked : logs.all (fun e => checkLog e.1 e.2)=true := by decide +kernel
theorem source_checked : sourceCheck entries ((rows_11302.drop 246).take 1)=true := by decide +kernel
theorem source_bound : rows.map Row.rect=((rows_11302.drop 246).take 1).map toRect :=
  sourceCheck_sound toRect entries ((rows_11302.drop 246).take 1) source_checked
theorem sum_checked : (rows.map Row.upper).sum=(9537838653399410418 : ℤ) := by decide +kernel
theorem geometry_checked : rows.all (geometryCheck L)=true := by decide +kernel
theorem numeric_checked : rows.all (numericCheck (directIntegral t a) L)=true := by decide +kernel

theorem group_of_actual_readers
    (r : ℕ → HistoricNode) (p : ℕ → Pair)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)
    (hA : ∀ n, n ≤ 163840 → fastPrimitive n=p n)
    (hTb : ∀ e ∈ tableValues, e.1 ≤ 196608 ∧ r e.1=e.2)
    (hAb : ∀ e ∈ prefixValues, e.1 ≤ 163840 ∧ p e.1=e.2) :
    GroupFacts rows (((rows_11302.drop 246).take 1).map toRect) (9537838653399410418 : ℤ) :=
  groupFromProviders (directIntegral t a)
    (directIntegral_sound t (tableCatalog_sound r hT tableValues hTb)
      a (prefixCatalog_sound p hA prefixValues hAb))
    L (logCatalog_sound logs logs_checked) rows _ _
    source_bound geometry_checked numeric_checked sum_checked
end F031V31DFS11297
#print axioms F031V31DFS11297.logs_checked
#print axioms F031V31DFS11297.source_checked
#print axioms F031V31DFS11297.source_bound
#print axioms F031V31DFS11297.sum_checked
#print axioms F031V31DFS11297.geometry_checked
#print axioms F031V31DFS11297.numeric_checked
#print axioms F031V31DFS11297.group_of_actual_readers
