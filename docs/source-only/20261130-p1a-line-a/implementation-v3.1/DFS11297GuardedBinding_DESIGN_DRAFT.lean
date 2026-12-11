import GuardedReaderBinding
import CanonicalRootContract
import DFS11297Concrete

/-! Design validation only. No new numeric payload. The lists below are slices of
the exact already validated concrete pilot catalogs; canonical array equality is not
assumed merely because the original source or external file hashes agree. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition
open Certificates.P2HistoricQ80DefectLookup
open F031V31
namespace F031V31DFS11297Guarded

def localT0001 : List (ℕ × HistoricNode) :=
  ((F031V31DFS11297.tableValues.drop 0).take 2).map (fun e => (e.1 - 32897, e.2))
def keysT0001 : List (ℕ × HistoricNode) := tableKeys 1 localT0001

def localT0003 : List (ℕ × HistoricNode) :=
  ((F031V31DFS11297.tableValues.drop 2).take 2).map (fun e => (e.1 - 33153, e.2))
def keysT0003 : List (ℕ × HistoricNode) := tableKeys 3 localT0003

def localT0007 : List (ℕ × HistoricNode) :=
  ((F031V31DFS11297.tableValues.drop 4).take 6).map (fun e => (e.1 - 33665, e.2))
def keysT0007 : List (ℕ × HistoricNode) := tableKeys 7 localT0007

def localT1279 : List (ℕ × HistoricNode) :=
  ((F031V31DFS11297.tableValues.drop 10).take 1).map (fun e => (e.1 - 196481, e.2))
def keysT1279 : List (ℕ × HistoricNode) := tableKeys 1279 localT1279

structure TableChecks (canonicalT : ℕ → Array HistoricNode) : Prop where
  c0001 : (localT0001).all (tableReadGuarded (canonicalT 1))=true
  c0003 : (localT0003).all (tableReadGuarded (canonicalT 3))=true
  c0007 : (localT0007).all (tableReadGuarded (canonicalT 7))=true
  c1279 : (localT1279).all (tableReadGuarded (canonicalT 1279))=true

theorem boundT0001 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0001, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 1 (by decide) (canonicalT 1) rfl localT0001 checks.c0001

theorem boundT0003 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0003, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 3 (by decide) (canonicalT 3) rfl localT0003 checks.c0003

theorem boundT0007 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0007, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 7 (by decide) (canonicalT 7) rfl localT0007 checks.c0007

theorem boundT1279 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT1279, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 1279 (by decide) (canonicalT 1279) rfl localT1279 checks.c1279

def keysTjoin01 : List (ℕ × HistoricNode) := keysT0001 ++ keysT0003
theorem boundTjoin01 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin01, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0001 keysT0003
    (boundT0001 canonicalT checks) (boundT0003 canonicalT checks)

def keysTjoin02 : List (ℕ × HistoricNode) := keysT0007 ++ keysT1279
theorem boundTjoin02 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin02, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0007 keysT1279
    (boundT0007 canonicalT checks) (boundT1279 canonicalT checks)

def keysTjoin03 : List (ℕ × HistoricNode) := keysTjoin01 ++ keysTjoin02
theorem boundTjoin03 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin03, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin01 keysTjoin02
    (boundTjoin01 canonicalT checks) (boundTjoin02 canonicalT checks)

theorem TCatalogIdentity : keysTjoin03 = F031V31DFS11297.tableValues := by
  decide +kernel
theorem TBound (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ F031V31DFS11297.tableValues, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e := by
  rw [← TCatalogIdentity]
  exact boundTjoin03 canonicalT checks

def localA0001 : List (ℕ × Pair) :=
  ((F031V31DFS11297.prefixValues.drop 0).take 1).map (fun e => (e.1 - 128, e.2))
def keysA0001 : List (ℕ × Pair) := prefixKeys 1 localA0001

def localA0003 : List (ℕ × Pair) :=
  ((F031V31DFS11297.prefixValues.drop 1).take 1).map (fun e => (e.1 - 384, e.2))
def keysA0003 : List (ℕ × Pair) := prefixKeys 3 localA0003

def localA0007 : List (ℕ × Pair) :=
  ((F031V31DFS11297.prefixValues.drop 2).take 3).map (fun e => (e.1 - 896, e.2))
def keysA0007 : List (ℕ × Pair) := prefixKeys 7 localA0007

def localA1279 : List (ℕ × Pair) :=
  ((F031V31DFS11297.prefixValues.drop 5).take 1).map (fun e => (e.1 - 163712, e.2))
def keysA1279 : List (ℕ × Pair) := prefixKeys 1279 localA1279

structure PrefixChecks (canonicalA : ℕ → Array Pair) : Prop where
  c0001 : (localA0001).all (prefixReadGuarded (canonicalA 1))=true
  c0003 : (localA0003).all (prefixReadGuarded (canonicalA 3))=true
  c0007 : (localA0007).all (prefixReadGuarded (canonicalA 7))=true
  c1279 : (localA1279).all (prefixReadGuarded (canonicalA 1279))=true

theorem boundA0001 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0001, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 1 (by decide) (canonicalA 1) rfl localA0001 checks.c0001

theorem boundA0003 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0003, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 3 (by decide) (canonicalA 3) rfl localA0003 checks.c0003

theorem boundA0007 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0007, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 7 (by decide) (canonicalA 7) rfl localA0007 checks.c0007

theorem boundA1279 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA1279, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 1279 (by decide) (canonicalA 1279) rfl localA1279 checks.c1279

def keysAjoin01 : List (ℕ × Pair) := keysA0001 ++ keysA0003
theorem boundAjoin01 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin01, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0001 keysA0003
    (boundA0001 canonicalA hJoin checks) (boundA0003 canonicalA hJoin checks)

def keysAjoin02 : List (ℕ × Pair) := keysA0007 ++ keysA1279
theorem boundAjoin02 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin02, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0007 keysA1279
    (boundA0007 canonicalA hJoin checks) (boundA1279 canonicalA hJoin checks)

def keysAjoin03 : List (ℕ × Pair) := keysAjoin01 ++ keysAjoin02
theorem boundAjoin03 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin03, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin01 keysAjoin02
    (boundAjoin01 canonicalA hJoin checks) (boundAjoin02 canonicalA hJoin checks)

theorem ACatalogIdentity : keysAjoin03 = F031V31DFS11297.prefixValues := by
  decide +kernel
theorem ABound (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ F031V31DFS11297.prefixValues, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e := by
  rw [← ACatalogIdentity]
  exact boundAjoin03 canonicalA hJoin checks

theorem groupFromCanonicalInputs
    (canonicalT : ℕ → Array HistoricNode) (canonicalA : ℕ → Array Pair)
    (hc : CanonicalInputs canonicalT canonicalA)
    (tChecks : TableChecks canonicalT) (aChecks : PrefixChecks canonicalA) :
    GroupFacts F031V31DFS11297.rows (((rows_11302.drop 246).take 1).map toRect) (9537838653399410418 : ℤ) := by
  obtain ⟨hT,hA⟩ := hc.readers
  exact F031V31DFS11297.group_of_actual_readers (tileReader canonicalT) (prefixReader canonicalA)
    hT hA (TBound canonicalT tChecks) (ABound canonicalA hc.boundary aChecks)

end F031V31DFS11297Guarded
#print axioms F031V31DFS11297Guarded.TCatalogIdentity
#print axioms F031V31DFS11297Guarded.ACatalogIdentity
#print axioms F031V31DFS11297Guarded.TBound
#print axioms F031V31DFS11297Guarded.ABound
#print axioms F031V31DFS11297Guarded.groupFromCanonicalInputs
