import CanonicalRangeAssembly
import DirectProviderCore
import SourceBinding

/-! Uncompiled design: generic batched sparse binding and group pack.
No proof of original input equality is replaced by a hash or external Bool. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactOriginalCertificateAcceptance
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31

def tableKeys (b : ℕ) (xs : List (ℕ × HistoricNode)) :
    List (ℕ × HistoricNode) :=
  xs.map (fun e => (idx b e.1,e.2))

def prefixKeys (b : ℕ) (xs : List (ℕ × Pair)) : List (ℕ × Pair) :=
  xs.map (fun e => (128*b+e.1,e.2))

def tableReadCheck (cur : Array HistoricNode) (e : ℕ × HistoricNode) : Bool :=
  (decide (cur.size=128) && decide (e.1 < 128)) &&
    decide (cur[e.1]?=some e.2)

def prefixReadCheck (u : Array Pair) (e : ℕ × Pair) : Bool :=
  (decide (u.size=129) && decide (e.1 ≤ 128)) &&
    decide (u[e.1]?=some e.2)

theorem tableKeys_bound (tiles : ℕ → Array HistoricNode) (b : ℕ)
    (hb : b < 1280) (cur : Array HistoricNode) (hc : cur=tiles b)
    (xs : List (ℕ × HistoricNode))
    (h : xs.all (tableReadCheck cur)=true) :
    ∀ e ∈ tableKeys b xs, e.1 ≤ 196608 ∧ tileReader tiles e.1=e.2 := by
  intro e he
  obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
  subst e
  have hh := (List.all_eq_true.mp h) v hv
  simp only [tableReadCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hv' : lookup cur v.1=v.2 := by simp [lookup,hh.2]
  exact ⟨by unfold idx; omega,
    tableRead_bind tiles b v.1 (idx b v.1) cur v.2 hh.1.2 rfl hc hv'⟩

theorem prefixKeys_bound (A : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (b : ℕ) (hb : b < 1280) (u : Array Pair) (hu : u=A b)
    (xs : List (ℕ × Pair)) (h : xs.all (prefixReadCheck u)=true) :
    ∀ e ∈ prefixKeys b xs, e.1 ≤ 163840 ∧ prefixReader A e.1=e.2 := by
  intro e he
  obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
  subst e
  have hh := (List.all_eq_true.mp h) v hv
  simp only [prefixReadCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hv' : u[v.1]?.getD (0,0)=v.2 := by simp [hh.2]
  exact ⟨by omega,
    prefixRead_bind A hJoin b v.1 (128*b+v.1) u v.2 hb hh.1.2 rfl hu hv'⟩

theorem memFacts_append {α : Type} (P : α → Prop) (xs ys : List α)
    (hx : ∀ e ∈ xs, P e) (hy : ∀ e ∈ ys, P e) :
    ∀ e ∈ xs++ys, P e := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact hx e h
  · exact hy e h

-- Per batch: same payload in all three checks and in source/sum output.
-- Original source equality is checked once per original chunk (not for
-- every small batch), after joining the batch lists in source order.
theorem groupOfLocalChecks {B : Type}
    (rectOf : B → Rect) (entries : List (B × RowPayload))
    (t : TableProvider) (ht : TableSound t)
    (a : PrefixProvider) (ha : PrefixSound a)
    (logs : List (ℚ × I80))
    (hl : logs.all (fun e => checkLog e.1 e.2)=true)
    (charge : ℤ)
    (hg : (boundRows rectOf entries).all (geometryCheck (logCatalog logs))=true)
    (hn : (boundRows rectOf entries).all
      (numericCheck (directIntegral t a) (logCatalog logs))=true)
    (hu : ((boundRows rectOf entries).map Row.upper).sum=charge) :
    GroupFacts (boundRows rectOf entries) ((entries.map Prod.fst).map rectOf) charge :=
  groupFromProviders (directIntegral t a) (directIntegral_sound t ht a ha)
    (logCatalog logs) (logCatalog_sound logs hl)
    _ _ charge (boundRows_map rectOf entries) hg hn hu

theorem chunkOfBoundBatches {B : Type} [DecidableEq B]
    (rectOf : B → Rect) (entries : List (B × RowPayload)) (original : List B)
    (charge : ℤ)
    (h : GroupFacts (boundRows rectOf entries) ((entries.map Prod.fst).map rectOf) charge)
    (hs : sourceCheck entries original=true) :
    GroupFacts (boundRows rectOf entries) (original.map rectOf) charge :=
  boundGroup_source_transport rectOf _ _ _ charge charge h
    (of_decide_eq_true hs) rfl

end F031V31
#print axioms F031V31.tableKeys_bound
#print axioms F031V31.prefixKeys_bound
#print axioms F031V31.memFacts_append
#print axioms F031V31.groupOfLocalChecks
#print axioms F031V31.chunkOfBoundBatches
