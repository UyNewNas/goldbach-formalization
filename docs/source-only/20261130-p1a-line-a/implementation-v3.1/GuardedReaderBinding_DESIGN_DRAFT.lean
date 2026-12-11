import RowBatchBinding

/-! F031 V3.1 design correction, not compiled.
Replace uses of RowBatchBinding.tableReadCheck/prefixReadCheck by guarded
checks below. No numeric recurrence or new original proof target.
TableRead_bind and prefixRead_bind remain valid transport lemmas.
The key property is that a missing array element is NEVER accepted. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

def tableReadGuarded (cur : Array HistoricNode) (e : ℕ × HistoricNode) : Bool :=
  decide (cur.size = 128) && decide (e.1 < 128) &&
    decide (cur[e.1]? = some e.2)

def prefixReadGuarded (u : Array Pair) (e : ℕ × Pair) : Bool :=
  decide (u.size = 129) && decide (e.1 ≤ 128) &&
    decide (u[e.1]? = some e.2)

theorem tableReadGuarded_sound (cur : Array HistoricNode)
    (e : ℕ × HistoricNode) (h : tableReadGuarded cur e = true) :
    cur.size = 128 ∧ e.1 < 128 ∧ cur[e.1]? = some e.2 := by
  simp only [tableReadGuarded, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem prefixReadGuarded_sound (u : Array Pair)
    (e : ℕ × Pair) (h : prefixReadGuarded u e = true) :
    u.size = 129 ∧ e.1 ≤ 128 ∧ u[e.1]? = some e.2 := by
  simp only [prefixReadGuarded, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem tableKeys_guarded_bound (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (hb : b < 1280) (cur : Array HistoricNode) (hc : cur = tiles b)
    (xs : List (ℕ × HistoricNode))
    (h : xs.all (tableReadGuarded cur) = true) :
    ∀ e ∈ tableKeys b xs, e.1 ≤ 196608 ∧ tileReader tiles e.1 = e.2 := by
  intro e he
  obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
  subst e
  obtain ⟨_,hk,hv'⟩ := tableReadGuarded_sound cur v
    ((List.all_eq_true.mp h) v hv)
  have hlook : lookup cur v.1 = v.2 := by simp only [lookup,hv',Option.getD_some]
  exact ⟨by unfold idx; omega,
    tableRead_bind tiles b v.1 (idx b v.1) cur v.2 hk rfl hc hlook⟩

theorem prefixKeys_guarded_bound (A : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (b : ℕ) (hb : b < 1280) (u : Array Pair) (hu : u = A b)
    (xs : List (ℕ × Pair))
    (h : xs.all (prefixReadGuarded u) = true) :
    ∀ e ∈ prefixKeys b xs, e.1 ≤ 163840 ∧ prefixReader A e.1 = e.2 := by
  intro e he
  obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
  subst e
  obtain ⟨_,hk,hv'⟩ := prefixReadGuarded_sound u v
    ((List.all_eq_true.mp h) v hv)
  have hlook : u[v.1]?.getD (0,0) = v.2 := by
    simp only [hv',Option.getD_some]
  exact ⟨by omega,
    prefixRead_bind A hJoin b v.1 (128*b+v.1) u v.2 hb hk rfl hu hlook⟩

-- Base-table records are NOT assigned to a noninitial tile.
def baseTableReadGuarded (e : ℕ × HistoricNode) : Bool :=
  decide (e.1 ≤ 32768) && decide (e.2 = initial)

theorem baseTableReadGuarded_sound (tiles : ℕ → Array HistoricNode)
    (e : ℕ × HistoricNode) (h : baseTableReadGuarded e = true) :
    e.1 ≤ 196608 ∧ tileReader tiles e.1 = e.2 := by
  simp only [baseTableReadGuarded,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨by omega, (reader_initial tiles e.1 h.1).trans h.2.symm⟩

-- Negative regression probes; not original payload rows.
example : tableReadGuarded #[] (0, initial) = false := by decide +kernel
example : prefixReadGuarded #[] (0, (0,0)) = false := by decide +kernel
example : prefixReadGuarded #[(0,0)] (0, (0,0)) = false := by decide +kernel
example : prefixReadGuarded (Array.replicate 129 (0,0)) (129, (0,0)) = false := by decide +kernel
example : prefixReadGuarded (Array.replicate 129 (0,0)) (128, (0,0)) = true := by decide +kernel
example : baseTableReadGuarded (32768, initial) = true := by decide +kernel
example : baseTableReadGuarded (32769, initial) = false := by decide +kernel

end F031V31
#print axioms F031V31.tableReadGuarded_sound
#print axioms F031V31.prefixReadGuarded_sound
#print axioms F031V31.tableKeys_guarded_bound
#print axioms F031V31.prefixKeys_guarded_bound
#print axioms F031V31.baseTableReadGuarded_sound
