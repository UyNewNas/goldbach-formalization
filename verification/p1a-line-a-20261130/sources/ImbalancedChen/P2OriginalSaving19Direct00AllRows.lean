import ImbalancedChen.P2OriginalSaving19Direct00Integral
import ImbalancedChen.P2OriginalSaving19Direct00Rows01To02Moments
import ImbalancedChen.P2OriginalSaving19Direct00Rows03To06Moments
import ImbalancedChen.P2OriginalSaving19Direct00Rows07To14Moments
import ImbalancedChen.P2OriginalSaving19Direct00Rows15To22Moments
import ImbalancedChen.P2OriginalSaving19Direct00Rows23To30Moments
import ImbalancedChen.P2OriginalSaving19Direct00Rows31To38Moments
import ImbalancedChen.P2OriginalSaving19Direct00Rows39To46Moments
import ImbalancedChen.P2OriginalSaving19Direct00Rows47To55Moments
import ImbalancedChen.P2OriginalSaving19Direct00Overlap

/-! Original G19 cell 00: assemble all 56 exact original row certificates
on the shared vertex bank, with no new geometric or integral premise. -/
namespace ImbalancedChen.P2OriginalSaving19Direct00AllRows
open Set MeasureTheory
open scoped BigOperators
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19DirectRowIntegral P2OriginalSaving19SimplexMoments
open P2OriginalThirdMinorantLogDictionarySourceOnly P2OriginalSaving19SourceMeasure
open P2OriginalSaving19Direct00VertexBank
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

def savedQ96 (r : Fin 56) : ℤ := (#[ 6729532351297, 56254936919881680, 63688254849953009, 6616131927484, 69091857154374035, 5074212093636, 6394258080032, 53489153482388150, 60549562719722224, 6287873705839, 65650783342141174, 4516038305213, 37799674216721593, 42765117481440471, 46380042543308975, 2594124201352, 21717914761676757, 24554586844781135, 2590266478046, 21695069387400105, 3324551761993, 2494802837811, 13794700132552503, 11143532389492423, 24521179486212018, 16558682133260946, 15969413695260587, 52565452682501541, 50472556068766105, 34096404225822403, 32880291776049650, 5049228215544, 3574367552254, 2738388935737, 2739547651603, 2325801284748, 5349962398152, 5090413425656, 3606170214719, 2762918240926, 2764286746413, 2347063974959, 8538082096719, 71335602020098361, 80777799726573103, 8395606290313, 87631078871154639, 6434805543008, 6462951853978, 5378319907414, 5119739894104, 3627450402311, 2780039181091, 2782220944410, 2362685614565, 6810709793337 ] : Array ℤ)[r.val]!

private def index01 (r : Fin 2) : Fin 56 := ⟨1+r.val, by omega⟩
private def index03 (r : Fin 4) : Fin 56 := ⟨3+r.val, by omega⟩

private theorem pilot_vertices : rowVertices (0 : Fin 56) = P2OriginalSaving19Direct00.vertices := by
  have h : ∀ i : Fin 9, ∀ j : Fin 8,
      rowVertices (0 : Fin 56) i j = P2OriginalSaving19Direct00.vertices i j := by
    decide +kernel
  funext i j
  exact h i j

private theorem bind01 (r : Fin 2) : rowVertices (index01 r) = P2OriginalSaving19Direct00Rows01To02.v r := by
  have h : ∀ i : Fin 9, ∀ j : Fin 8,
      rowVertices (index01 r) i j = P2OriginalSaving19Direct00Rows01To02.v r i j := by
    fin_cases r <;> decide +kernel
  funext i j
  exact h i j

private theorem bind03 (r : Fin 4) : rowVertices (index03 r) = P2OriginalSaving19Direct00Rows03To06.v r := by
  have h : ∀ i : Fin 9, ∀ j : Fin 8,
      rowVertices (index03 r) i j = P2OriginalSaving19Direct00Rows03To06.v r i j := by
    fin_cases r <;> decide +kernel
  funext i j
  exact h i j

private theorem rowCases {P : Fin 56 → Prop}
    (h0 : P 0)
    (h01 : ∀ r : Fin 2, P (index01 r))
    (h03 : ∀ r : Fin 4, P (index03 r))
    (h07 : ∀ r : Fin 8, P (P2OriginalSaving19Direct00Rows07To14.rowIndex r))
    (h15 : ∀ r : Fin 8, P (P2OriginalSaving19Direct00Rows15To22.rowIndex r))
    (h23 : ∀ r : Fin 8, P (P2OriginalSaving19Direct00Rows23To30.rowIndex r))
    (h31 : ∀ r : Fin 8, P (P2OriginalSaving19Direct00Rows31To38.rowIndex r))
    (h39 : ∀ r : Fin 8, P (P2OriginalSaving19Direct00Rows39To46.rowIndex r))
    (h47 : ∀ r : Fin 9, P (P2OriginalSaving19Direct00Rows47To55.rowIndex r))
    (r : Fin 56) : P r := by
  by_cases h : r.val = 0
  · have hr : r = 0 := Fin.ext h
    rw [hr]
    exact h0
  · by_cases hb01 : r.val < 3
    · let q : Fin 2 := ⟨r.val - 1, by omega⟩
      have hr : r = index01 q := by
        apply Fin.ext
        change r.val = 1 + (r.val - 1)
        omega
      rw [hr]
      exact h01 q
    · by_cases hb03 : r.val < 7
      · let q : Fin 4 := ⟨r.val - 3, by omega⟩
        have hr : r = index03 q := by
          apply Fin.ext
          change r.val = 3 + (r.val - 3)
          omega
        rw [hr]
        exact h03 q
      · by_cases hb07 : r.val < 15
        · let q : Fin 8 := ⟨r.val - 7, by omega⟩
          have hr : r = P2OriginalSaving19Direct00Rows07To14.rowIndex q := by
            apply Fin.ext
            change r.val = 7 + (r.val - 7)
            omega
          rw [hr]
          exact h07 q
        · by_cases hb15 : r.val < 23
          · let q : Fin 8 := ⟨r.val - 15, by omega⟩
            have hr : r = P2OriginalSaving19Direct00Rows15To22.rowIndex q := by
              apply Fin.ext
              change r.val = 15 + (r.val - 15)
              omega
            rw [hr]
            exact h15 q
          · by_cases hb23 : r.val < 31
            · let q : Fin 8 := ⟨r.val - 23, by omega⟩
              have hr : r = P2OriginalSaving19Direct00Rows23To30.rowIndex q := by
                apply Fin.ext
                change r.val = 23 + (r.val - 23)
                omega
              rw [hr]
              exact h23 q
            · by_cases hb31 : r.val < 39
              · let q : Fin 8 := ⟨r.val - 31, by omega⟩
                have hr : r = P2OriginalSaving19Direct00Rows31To38.rowIndex q := by
                  apply Fin.ext
                  change r.val = 31 + (r.val - 31)
                  omega
                rw [hr]
                exact h31 q
              · by_cases hb39 : r.val < 47
                · let q : Fin 8 := ⟨r.val - 39, by omega⟩
                  have hr : r = P2OriginalSaving19Direct00Rows39To46.rowIndex q := by
                    apply Fin.ext
                    change r.val = 39 + (r.val - 39)
                    omega
                  rw [hr]
                  exact h39 q
                · let q : Fin 9 := ⟨r.val - 47, by omega⟩
                  have hr : r = P2OriginalSaving19Direct00Rows47To55.rowIndex q := by
                    apply Fin.ext
                    change r.val = 47 + (r.val - 47)
                    omega
                  rw [hr]
                  exact h47 q

/-- Determinant nondegeneracy of every original simplex. -/
theorem all_nondegenerate (r : Fin 56) : (edgeOf (rowVertices r)).det ≠ 0 := by
  apply rowCases (r := r)
  · rw [pilot_vertices]
    exact P2OriginalSaving19Direct00.row_data_checks.1
  · intro q
    rw [bind01 q]
    exact (P2OriginalSaving19Direct00Rows01To02.row_data_checks q).1
  · intro q
    rw [bind03 q]
    exact (P2OriginalSaving19Direct00Rows03To06.row_data_checks q).1
  · exact fun q => (P2OriginalSaving19Direct00Rows07To14.row_data_checks q).1
  · exact fun q => (P2OriginalSaving19Direct00Rows15To22.row_data_checks q).1
  · exact fun q => (P2OriginalSaving19Direct00Rows23To30.row_data_checks q).1
  · exact fun q => (P2OriginalSaving19Direct00Rows31To38.row_data_checks q).1
  · exact fun q => (P2OriginalSaving19Direct00Rows39To46.row_data_checks q).1
  · exact fun q => (P2OriginalSaving19Direct00Rows47To55.row_data_checks q).1

noncomputable def originalSupport (r : Fin 56) : Set Point :=
  support (linear (rowVertices r) (all_nondegenerate r)) (base (rowVertices r))

private theorem support_eq_of_vertices {v w : Fin 9 → QPoint}
    (h : v = w) (hv : (edgeOf v).det ≠ 0) (hw : (edgeOf w).det ≠ 0) :
    support (linear v hv) (base v) = support (linear w hw) (base w) := by
  subst w
  rfl

private theorem pilot_support : originalSupport (0 : Fin 56) =
    support P2OriginalSaving19Direct00.linear P2OriginalSaving19Direct00.base := by
  exact support_eq_of_vertices pilot_vertices _ P2OriginalSaving19Direct00.row_data_checks.1

private theorem pilot_q : savedQ96 (0 : Fin 56) = 6729532351297 := by decide +kernel
private theorem q01 (r : Fin 2) : savedQ96 (index01 r) = P2OriginalSaving19Direct00Rows01To02.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support01 (r : Fin 2) :
    originalSupport (index01 r) =
      support (linear (P2OriginalSaving19Direct00Rows01To02.v r) (P2OriginalSaving19Direct00Rows01To02.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows01To02.v r)) := by
  exact support_eq_of_vertices (bind01 r) _ _

private theorem q03 (r : Fin 4) : savedQ96 (index03 r) = P2OriginalSaving19Direct00Rows03To06.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support03 (r : Fin 4) :
    originalSupport (index03 r) =
      support (linear (P2OriginalSaving19Direct00Rows03To06.v r) (P2OriginalSaving19Direct00Rows03To06.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows03To06.v r)) := by
  exact support_eq_of_vertices (bind03 r) _ _

private theorem q07 (r : Fin 8) : savedQ96 (P2OriginalSaving19Direct00Rows07To14.rowIndex r) = P2OriginalSaving19Direct00Rows07To14.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support07 (r : Fin 8) :
    originalSupport (P2OriginalSaving19Direct00Rows07To14.rowIndex r) =
      support (linear (P2OriginalSaving19Direct00Rows07To14.v r) (P2OriginalSaving19Direct00Rows07To14.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows07To14.v r)) := by
  rfl

private theorem q15 (r : Fin 8) : savedQ96 (P2OriginalSaving19Direct00Rows15To22.rowIndex r) = P2OriginalSaving19Direct00Rows15To22.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support15 (r : Fin 8) :
    originalSupport (P2OriginalSaving19Direct00Rows15To22.rowIndex r) =
      support (linear (P2OriginalSaving19Direct00Rows15To22.v r) (P2OriginalSaving19Direct00Rows15To22.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows15To22.v r)) := by
  rfl

private theorem q23 (r : Fin 8) : savedQ96 (P2OriginalSaving19Direct00Rows23To30.rowIndex r) = P2OriginalSaving19Direct00Rows23To30.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support23 (r : Fin 8) :
    originalSupport (P2OriginalSaving19Direct00Rows23To30.rowIndex r) =
      support (linear (P2OriginalSaving19Direct00Rows23To30.v r) (P2OriginalSaving19Direct00Rows23To30.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows23To30.v r)) := by
  rfl

private theorem q31 (r : Fin 8) : savedQ96 (P2OriginalSaving19Direct00Rows31To38.rowIndex r) = P2OriginalSaving19Direct00Rows31To38.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support31 (r : Fin 8) :
    originalSupport (P2OriginalSaving19Direct00Rows31To38.rowIndex r) =
      support (linear (P2OriginalSaving19Direct00Rows31To38.v r) (P2OriginalSaving19Direct00Rows31To38.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows31To38.v r)) := by
  rfl

private theorem q39 (r : Fin 8) : savedQ96 (P2OriginalSaving19Direct00Rows39To46.rowIndex r) = P2OriginalSaving19Direct00Rows39To46.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support39 (r : Fin 8) :
    originalSupport (P2OriginalSaving19Direct00Rows39To46.rowIndex r) =
      support (linear (P2OriginalSaving19Direct00Rows39To46.v r) (P2OriginalSaving19Direct00Rows39To46.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows39To46.v r)) := by
  rfl

private theorem q47 (r : Fin 9) : savedQ96 (P2OriginalSaving19Direct00Rows47To55.rowIndex r) = P2OriginalSaving19Direct00Rows47To55.savedQ96 r := by
  fin_cases r <;> decide +kernel

private theorem support47 (r : Fin 9) :
    originalSupport (P2OriginalSaving19Direct00Rows47To55.rowIndex r) =
      support (linear (P2OriginalSaving19Direct00Rows47To55.v r) (P2OriginalSaving19Direct00Rows47To55.row_data_checks r).1) (base (P2OriginalSaving19Direct00Rows47To55.v r)) := by
  rfl

theorem all_saved_floor_le_integral (r : Fin 56) :
    (savedQ96 r : ℝ) / (2 : ℝ)^96 ≤
      ∫ t in originalSupport r, conservativeDensity t := by
  apply rowCases (r := r)
  · rw [pilot_q, pilot_support]
    exact P2OriginalSaving19Direct00.saved_floor_le_simplex_integral
  · intro q
    rw [q01 q, support01 q]
    exact P2OriginalSaving19Direct00Rows01To02.row_floor_le_integral q
  · intro q
    rw [q03 q, support03 q]
    exact P2OriginalSaving19Direct00Rows03To06.row_floor_le_integral q
  · intro q
    rw [q07 q, support07 q]
    exact P2OriginalSaving19Direct00Rows07To14.row_floor_le_integral q
  · intro q
    rw [q15 q, support15 q]
    exact P2OriginalSaving19Direct00Rows15To22.row_floor_le_integral q
  · intro q
    rw [q23 q, support23 q]
    exact P2OriginalSaving19Direct00Rows23To30.row_floor_le_integral q
  · intro q
    rw [q31 q, support31 q]
    exact P2OriginalSaving19Direct00Rows31To38.row_floor_le_integral q
  · intro q
    rw [q39 q, support39 q]
    exact P2OriginalSaving19Direct00Rows39To46.row_floor_le_integral q
  · intro q
    rw [q47 q, support47 q]
    exact P2OriginalSaving19Direct00Rows47To55.row_floor_le_integral q

theorem exact_saved_total : (∑ r : Fin 56, savedQ96 r) = 1055527309463438251 := by
  decide +kernel

#print axioms all_nondegenerate
#print axioms all_saved_floor_le_integral
#print axioms exact_saved_total
end ImbalancedChen.P2OriginalSaving19Direct00AllRows
