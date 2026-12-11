import GuardedReaderBinding
import CanonicalRootContract
import DFS2601Concrete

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
namespace F031V31DFS2601Guarded

def localT0002 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 0).take 2).map (fun e => (e.1 - 33025, e.2))
def keysT0002 : List (ℕ × HistoricNode) := tableKeys 2 localT0002

def localT0044 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 2).take 2).map (fun e => (e.1 - 38401, e.2))
def keysT0044 : List (ℕ × HistoricNode) := tableKeys 44 localT0044

def localT0046 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 4).take 4).map (fun e => (e.1 - 38657, e.2))
def keysT0046 : List (ℕ × HistoricNode) := tableKeys 46 localT0046

def localT0047 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 8).take 2).map (fun e => (e.1 - 38785, e.2))
def keysT0047 : List (ℕ × HistoricNode) := tableKeys 47 localT0047

def localT0048 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 10).take 6).map (fun e => (e.1 - 38913, e.2))
def keysT0048 : List (ℕ × HistoricNode) := tableKeys 48 localT0048

def localT0049 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 16).take 2).map (fun e => (e.1 - 39041, e.2))
def keysT0049 : List (ℕ × HistoricNode) := tableKeys 49 localT0049

def localT0183 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 18).take 2).map (fun e => (e.1 - 56193, e.2))
def keysT0183 : List (ℕ × HistoricNode) := tableKeys 183 localT0183

def localT0186 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 20).take 2).map (fun e => (e.1 - 56577, e.2))
def keysT0186 : List (ℕ × HistoricNode) := tableKeys 186 localT0186

def localT0187 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 22).take 4).map (fun e => (e.1 - 56705, e.2))
def keysT0187 : List (ℕ × HistoricNode) := tableKeys 187 localT0187

def localT0189 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 26).take 2).map (fun e => (e.1 - 56961, e.2))
def keysT0189 : List (ℕ × HistoricNode) := tableKeys 189 localT0189

def localT0190 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 28).take 2).map (fun e => (e.1 - 57089, e.2))
def keysT0190 : List (ℕ × HistoricNode) := tableKeys 190 localT0190

def localT0191 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 30).take 3).map (fun e => (e.1 - 57217, e.2))
def keysT0191 : List (ℕ × HistoricNode) := tableKeys 191 localT0191

def localT0192 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 33).take 1).map (fun e => (e.1 - 57345, e.2))
def keysT0192 : List (ℕ × HistoricNode) := tableKeys 192 localT0192

def localT0568 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 34).take 2).map (fun e => (e.1 - 105473, e.2))
def keysT0568 : List (ℕ × HistoricNode) := tableKeys 568 localT0568

def localT0569 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 36).take 2).map (fun e => (e.1 - 105601, e.2))
def keysT0569 : List (ℕ × HistoricNode) := tableKeys 569 localT0569

def localT0572 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 38).take 4).map (fun e => (e.1 - 105985, e.2))
def keysT0572 : List (ℕ × HistoricNode) := tableKeys 572 localT0572

def localT0619 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 42).take 2).map (fun e => (e.1 - 112001, e.2))
def keysT0619 : List (ℕ × HistoricNode) := tableKeys 619 localT0619

def localT1279 : List (ℕ × HistoricNode) :=
  ((F031V31DFS2601.tableValues.drop 44).take 1).map (fun e => (e.1 - 196481, e.2))
def keysT1279 : List (ℕ × HistoricNode) := tableKeys 1279 localT1279

structure TableChecks (canonicalT : ℕ → Array HistoricNode) : Prop where
  c0002 : (localT0002).all (tableReadGuarded (canonicalT 2))=true
  c0044 : (localT0044).all (tableReadGuarded (canonicalT 44))=true
  c0046 : (localT0046).all (tableReadGuarded (canonicalT 46))=true
  c0047 : (localT0047).all (tableReadGuarded (canonicalT 47))=true
  c0048 : (localT0048).all (tableReadGuarded (canonicalT 48))=true
  c0049 : (localT0049).all (tableReadGuarded (canonicalT 49))=true
  c0183 : (localT0183).all (tableReadGuarded (canonicalT 183))=true
  c0186 : (localT0186).all (tableReadGuarded (canonicalT 186))=true
  c0187 : (localT0187).all (tableReadGuarded (canonicalT 187))=true
  c0189 : (localT0189).all (tableReadGuarded (canonicalT 189))=true
  c0190 : (localT0190).all (tableReadGuarded (canonicalT 190))=true
  c0191 : (localT0191).all (tableReadGuarded (canonicalT 191))=true
  c0192 : (localT0192).all (tableReadGuarded (canonicalT 192))=true
  c0568 : (localT0568).all (tableReadGuarded (canonicalT 568))=true
  c0569 : (localT0569).all (tableReadGuarded (canonicalT 569))=true
  c0572 : (localT0572).all (tableReadGuarded (canonicalT 572))=true
  c0619 : (localT0619).all (tableReadGuarded (canonicalT 619))=true
  c1279 : (localT1279).all (tableReadGuarded (canonicalT 1279))=true

theorem boundT0002 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0002, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 2 (by decide) (canonicalT 2) rfl localT0002 checks.c0002

theorem boundT0044 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0044, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 44 (by decide) (canonicalT 44) rfl localT0044 checks.c0044

theorem boundT0046 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0046, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 46 (by decide) (canonicalT 46) rfl localT0046 checks.c0046

theorem boundT0047 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0047, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 47 (by decide) (canonicalT 47) rfl localT0047 checks.c0047

theorem boundT0048 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0048, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 48 (by decide) (canonicalT 48) rfl localT0048 checks.c0048

theorem boundT0049 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0049, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 49 (by decide) (canonicalT 49) rfl localT0049 checks.c0049

theorem boundT0183 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0183, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 183 (by decide) (canonicalT 183) rfl localT0183 checks.c0183

theorem boundT0186 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0186, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 186 (by decide) (canonicalT 186) rfl localT0186 checks.c0186

theorem boundT0187 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0187, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 187 (by decide) (canonicalT 187) rfl localT0187 checks.c0187

theorem boundT0189 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0189, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 189 (by decide) (canonicalT 189) rfl localT0189 checks.c0189

theorem boundT0190 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0190, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 190 (by decide) (canonicalT 190) rfl localT0190 checks.c0190

theorem boundT0191 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0191, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 191 (by decide) (canonicalT 191) rfl localT0191 checks.c0191

theorem boundT0192 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0192, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 192 (by decide) (canonicalT 192) rfl localT0192 checks.c0192

theorem boundT0568 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0568, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 568 (by decide) (canonicalT 568) rfl localT0568 checks.c0568

theorem boundT0569 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0569, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 569 (by decide) (canonicalT 569) rfl localT0569 checks.c0569

theorem boundT0572 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0572, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 572 (by decide) (canonicalT 572) rfl localT0572 checks.c0572

theorem boundT0619 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT0619, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 619 (by decide) (canonicalT 619) rfl localT0619 checks.c0619

theorem boundT1279 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysT1279, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  tableKeys_guarded_bound canonicalT 1279 (by decide) (canonicalT 1279) rfl localT1279 checks.c1279

def keysTjoin01 : List (ℕ × HistoricNode) := keysT0002 ++ keysT0044
theorem boundTjoin01 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin01, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0002 keysT0044
    (boundT0002 canonicalT checks) (boundT0044 canonicalT checks)

def keysTjoin02 : List (ℕ × HistoricNode) := keysT0046 ++ keysT0047
theorem boundTjoin02 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin02, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0046 keysT0047
    (boundT0046 canonicalT checks) (boundT0047 canonicalT checks)

def keysTjoin03 : List (ℕ × HistoricNode) := keysTjoin01 ++ keysTjoin02
theorem boundTjoin03 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin03, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin01 keysTjoin02
    (boundTjoin01 canonicalT checks) (boundTjoin02 canonicalT checks)

def keysTjoin04 : List (ℕ × HistoricNode) := keysT0048 ++ keysT0049
theorem boundTjoin04 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin04, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0048 keysT0049
    (boundT0048 canonicalT checks) (boundT0049 canonicalT checks)

def keysTjoin05 : List (ℕ × HistoricNode) := keysT0186 ++ keysT0187
theorem boundTjoin05 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin05, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0186 keysT0187
    (boundT0186 canonicalT checks) (boundT0187 canonicalT checks)

def keysTjoin06 : List (ℕ × HistoricNode) := keysT0183 ++ keysTjoin05
theorem boundTjoin06 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin06, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0183 keysTjoin05
    (boundT0183 canonicalT checks) (boundTjoin05 canonicalT checks)

def keysTjoin07 : List (ℕ × HistoricNode) := keysTjoin04 ++ keysTjoin06
theorem boundTjoin07 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin07, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin04 keysTjoin06
    (boundTjoin04 canonicalT checks) (boundTjoin06 canonicalT checks)

def keysTjoin08 : List (ℕ × HistoricNode) := keysTjoin03 ++ keysTjoin07
theorem boundTjoin08 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin08, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin03 keysTjoin07
    (boundTjoin03 canonicalT checks) (boundTjoin07 canonicalT checks)

def keysTjoin09 : List (ℕ × HistoricNode) := keysT0189 ++ keysT0190
theorem boundTjoin09 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin09, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0189 keysT0190
    (boundT0189 canonicalT checks) (boundT0190 canonicalT checks)

def keysTjoin10 : List (ℕ × HistoricNode) := keysT0191 ++ keysT0192
theorem boundTjoin10 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin10, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0191 keysT0192
    (boundT0191 canonicalT checks) (boundT0192 canonicalT checks)

def keysTjoin11 : List (ℕ × HistoricNode) := keysTjoin09 ++ keysTjoin10
theorem boundTjoin11 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin11, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin09 keysTjoin10
    (boundTjoin09 canonicalT checks) (boundTjoin10 canonicalT checks)

def keysTjoin12 : List (ℕ × HistoricNode) := keysT0568 ++ keysT0569
theorem boundTjoin12 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin12, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0568 keysT0569
    (boundT0568 canonicalT checks) (boundT0569 canonicalT checks)

def keysTjoin13 : List (ℕ × HistoricNode) := keysT0619 ++ keysT1279
theorem boundTjoin13 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin13, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0619 keysT1279
    (boundT0619 canonicalT checks) (boundT1279 canonicalT checks)

def keysTjoin14 : List (ℕ × HistoricNode) := keysT0572 ++ keysTjoin13
theorem boundTjoin14 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin14, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysT0572 keysTjoin13
    (boundT0572 canonicalT checks) (boundTjoin13 canonicalT checks)

def keysTjoin15 : List (ℕ × HistoricNode) := keysTjoin12 ++ keysTjoin14
theorem boundTjoin15 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin15, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin12 keysTjoin14
    (boundTjoin12 canonicalT checks) (boundTjoin14 canonicalT checks)

def keysTjoin16 : List (ℕ × HistoricNode) := keysTjoin11 ++ keysTjoin15
theorem boundTjoin16 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin16, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin11 keysTjoin15
    (boundTjoin11 canonicalT checks) (boundTjoin15 canonicalT checks)

def keysTjoin17 : List (ℕ × HistoricNode) := keysTjoin08 ++ keysTjoin16
theorem boundTjoin17 (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ keysTjoin17, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e :=
  memFacts_append (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) keysTjoin08 keysTjoin16
    (boundTjoin08 canonicalT checks) (boundTjoin16 canonicalT checks)

theorem TCatalogIdentity : keysTjoin17 = F031V31DFS2601.tableValues := by
  decide +kernel
theorem TBound (canonicalT : ℕ → Array HistoricNode) (checks : TableChecks canonicalT) :
    ∀ e ∈ F031V31DFS2601.tableValues, (fun e : ℕ × HistoricNode => e.1 ≤ 196608 ∧ tileReader canonicalT e.1=e.2) e := by
  rw [← TCatalogIdentity]
  exact boundTjoin17 canonicalT checks

def localA0002 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 0).take 1).map (fun e => (e.1 - 256, e.2))
def keysA0002 : List (ℕ × Pair) := prefixKeys 2 localA0002

def localA0044 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 1).take 1).map (fun e => (e.1 - 5632, e.2))
def keysA0044 : List (ℕ × Pair) := prefixKeys 44 localA0044

def localA0046 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 2).take 2).map (fun e => (e.1 - 5888, e.2))
def keysA0046 : List (ℕ × Pair) := prefixKeys 46 localA0046

def localA0047 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 4).take 1).map (fun e => (e.1 - 6016, e.2))
def keysA0047 : List (ℕ × Pair) := prefixKeys 47 localA0047

def localA0048 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 5).take 3).map (fun e => (e.1 - 6144, e.2))
def keysA0048 : List (ℕ × Pair) := prefixKeys 48 localA0048

def localA0049 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 8).take 1).map (fun e => (e.1 - 6272, e.2))
def keysA0049 : List (ℕ × Pair) := prefixKeys 49 localA0049

def localA0183 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 9).take 1).map (fun e => (e.1 - 23424, e.2))
def keysA0183 : List (ℕ × Pair) := prefixKeys 183 localA0183

def localA0186 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 10).take 1).map (fun e => (e.1 - 23808, e.2))
def keysA0186 : List (ℕ × Pair) := prefixKeys 186 localA0186

def localA0187 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 11).take 2).map (fun e => (e.1 - 23936, e.2))
def keysA0187 : List (ℕ × Pair) := prefixKeys 187 localA0187

def localA0189 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 13).take 1).map (fun e => (e.1 - 24192, e.2))
def keysA0189 : List (ℕ × Pair) := prefixKeys 189 localA0189

def localA0190 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 14).take 1).map (fun e => (e.1 - 24320, e.2))
def keysA0190 : List (ℕ × Pair) := prefixKeys 190 localA0190

def localA0191 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 15).take 1).map (fun e => (e.1 - 24448, e.2))
def keysA0191 : List (ℕ × Pair) := prefixKeys 191 localA0191

def localA0192 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 16).take 1).map (fun e => (e.1 - 24576, e.2))
def keysA0192 : List (ℕ × Pair) := prefixKeys 192 localA0192

def localA0568 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 17).take 1).map (fun e => (e.1 - 72704, e.2))
def keysA0568 : List (ℕ × Pair) := prefixKeys 568 localA0568

def localA0569 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 18).take 1).map (fun e => (e.1 - 72832, e.2))
def keysA0569 : List (ℕ × Pair) := prefixKeys 569 localA0569

def localA0572 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 19).take 2).map (fun e => (e.1 - 73216, e.2))
def keysA0572 : List (ℕ × Pair) := prefixKeys 572 localA0572

def localA0619 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 21).take 1).map (fun e => (e.1 - 79232, e.2))
def keysA0619 : List (ℕ × Pair) := prefixKeys 619 localA0619

def localA1279 : List (ℕ × Pair) :=
  ((F031V31DFS2601.prefixValues.drop 22).take 1).map (fun e => (e.1 - 163712, e.2))
def keysA1279 : List (ℕ × Pair) := prefixKeys 1279 localA1279

structure PrefixChecks (canonicalA : ℕ → Array Pair) : Prop where
  c0002 : (localA0002).all (prefixReadGuarded (canonicalA 2))=true
  c0044 : (localA0044).all (prefixReadGuarded (canonicalA 44))=true
  c0046 : (localA0046).all (prefixReadGuarded (canonicalA 46))=true
  c0047 : (localA0047).all (prefixReadGuarded (canonicalA 47))=true
  c0048 : (localA0048).all (prefixReadGuarded (canonicalA 48))=true
  c0049 : (localA0049).all (prefixReadGuarded (canonicalA 49))=true
  c0183 : (localA0183).all (prefixReadGuarded (canonicalA 183))=true
  c0186 : (localA0186).all (prefixReadGuarded (canonicalA 186))=true
  c0187 : (localA0187).all (prefixReadGuarded (canonicalA 187))=true
  c0189 : (localA0189).all (prefixReadGuarded (canonicalA 189))=true
  c0190 : (localA0190).all (prefixReadGuarded (canonicalA 190))=true
  c0191 : (localA0191).all (prefixReadGuarded (canonicalA 191))=true
  c0192 : (localA0192).all (prefixReadGuarded (canonicalA 192))=true
  c0568 : (localA0568).all (prefixReadGuarded (canonicalA 568))=true
  c0569 : (localA0569).all (prefixReadGuarded (canonicalA 569))=true
  c0572 : (localA0572).all (prefixReadGuarded (canonicalA 572))=true
  c0619 : (localA0619).all (prefixReadGuarded (canonicalA 619))=true
  c1279 : (localA1279).all (prefixReadGuarded (canonicalA 1279))=true

theorem boundA0002 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0002, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 2 (by decide) (canonicalA 2) rfl localA0002 checks.c0002

theorem boundA0044 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0044, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 44 (by decide) (canonicalA 44) rfl localA0044 checks.c0044

theorem boundA0046 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0046, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 46 (by decide) (canonicalA 46) rfl localA0046 checks.c0046

theorem boundA0047 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0047, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 47 (by decide) (canonicalA 47) rfl localA0047 checks.c0047

theorem boundA0048 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0048, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 48 (by decide) (canonicalA 48) rfl localA0048 checks.c0048

theorem boundA0049 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0049, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 49 (by decide) (canonicalA 49) rfl localA0049 checks.c0049

theorem boundA0183 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0183, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 183 (by decide) (canonicalA 183) rfl localA0183 checks.c0183

theorem boundA0186 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0186, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 186 (by decide) (canonicalA 186) rfl localA0186 checks.c0186

theorem boundA0187 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0187, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 187 (by decide) (canonicalA 187) rfl localA0187 checks.c0187

theorem boundA0189 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0189, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 189 (by decide) (canonicalA 189) rfl localA0189 checks.c0189

theorem boundA0190 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0190, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 190 (by decide) (canonicalA 190) rfl localA0190 checks.c0190

theorem boundA0191 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0191, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 191 (by decide) (canonicalA 191) rfl localA0191 checks.c0191

theorem boundA0192 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0192, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 192 (by decide) (canonicalA 192) rfl localA0192 checks.c0192

theorem boundA0568 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0568, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 568 (by decide) (canonicalA 568) rfl localA0568 checks.c0568

theorem boundA0569 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0569, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 569 (by decide) (canonicalA 569) rfl localA0569 checks.c0569

theorem boundA0572 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0572, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 572 (by decide) (canonicalA 572) rfl localA0572 checks.c0572

theorem boundA0619 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA0619, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 619 (by decide) (canonicalA 619) rfl localA0619 checks.c0619

theorem boundA1279 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysA1279, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  prefixKeys_guarded_bound canonicalA hJoin 1279 (by decide) (canonicalA 1279) rfl localA1279 checks.c1279

def keysAjoin01 : List (ℕ × Pair) := keysA0002 ++ keysA0044
theorem boundAjoin01 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin01, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0002 keysA0044
    (boundA0002 canonicalA hJoin checks) (boundA0044 canonicalA hJoin checks)

def keysAjoin02 : List (ℕ × Pair) := keysA0046 ++ keysA0047
theorem boundAjoin02 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin02, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0046 keysA0047
    (boundA0046 canonicalA hJoin checks) (boundA0047 canonicalA hJoin checks)

def keysAjoin03 : List (ℕ × Pair) := keysAjoin01 ++ keysAjoin02
theorem boundAjoin03 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin03, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin01 keysAjoin02
    (boundAjoin01 canonicalA hJoin checks) (boundAjoin02 canonicalA hJoin checks)

def keysAjoin04 : List (ℕ × Pair) := keysA0048 ++ keysA0049
theorem boundAjoin04 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin04, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0048 keysA0049
    (boundA0048 canonicalA hJoin checks) (boundA0049 canonicalA hJoin checks)

def keysAjoin05 : List (ℕ × Pair) := keysA0186 ++ keysA0187
theorem boundAjoin05 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin05, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0186 keysA0187
    (boundA0186 canonicalA hJoin checks) (boundA0187 canonicalA hJoin checks)

def keysAjoin06 : List (ℕ × Pair) := keysA0183 ++ keysAjoin05
theorem boundAjoin06 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin06, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0183 keysAjoin05
    (boundA0183 canonicalA hJoin checks) (boundAjoin05 canonicalA hJoin checks)

def keysAjoin07 : List (ℕ × Pair) := keysAjoin04 ++ keysAjoin06
theorem boundAjoin07 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin07, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin04 keysAjoin06
    (boundAjoin04 canonicalA hJoin checks) (boundAjoin06 canonicalA hJoin checks)

def keysAjoin08 : List (ℕ × Pair) := keysAjoin03 ++ keysAjoin07
theorem boundAjoin08 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin08, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin03 keysAjoin07
    (boundAjoin03 canonicalA hJoin checks) (boundAjoin07 canonicalA hJoin checks)

def keysAjoin09 : List (ℕ × Pair) := keysA0189 ++ keysA0190
theorem boundAjoin09 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin09, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0189 keysA0190
    (boundA0189 canonicalA hJoin checks) (boundA0190 canonicalA hJoin checks)

def keysAjoin10 : List (ℕ × Pair) := keysA0191 ++ keysA0192
theorem boundAjoin10 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin10, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0191 keysA0192
    (boundA0191 canonicalA hJoin checks) (boundA0192 canonicalA hJoin checks)

def keysAjoin11 : List (ℕ × Pair) := keysAjoin09 ++ keysAjoin10
theorem boundAjoin11 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin11, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin09 keysAjoin10
    (boundAjoin09 canonicalA hJoin checks) (boundAjoin10 canonicalA hJoin checks)

def keysAjoin12 : List (ℕ × Pair) := keysA0568 ++ keysA0569
theorem boundAjoin12 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin12, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0568 keysA0569
    (boundA0568 canonicalA hJoin checks) (boundA0569 canonicalA hJoin checks)

def keysAjoin13 : List (ℕ × Pair) := keysA0619 ++ keysA1279
theorem boundAjoin13 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin13, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0619 keysA1279
    (boundA0619 canonicalA hJoin checks) (boundA1279 canonicalA hJoin checks)

def keysAjoin14 : List (ℕ × Pair) := keysA0572 ++ keysAjoin13
theorem boundAjoin14 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin14, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysA0572 keysAjoin13
    (boundA0572 canonicalA hJoin checks) (boundAjoin13 canonicalA hJoin checks)

def keysAjoin15 : List (ℕ × Pair) := keysAjoin12 ++ keysAjoin14
theorem boundAjoin15 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin15, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin12 keysAjoin14
    (boundAjoin12 canonicalA hJoin checks) (boundAjoin14 canonicalA hJoin checks)

def keysAjoin16 : List (ℕ × Pair) := keysAjoin11 ++ keysAjoin15
theorem boundAjoin16 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin16, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin11 keysAjoin15
    (boundAjoin11 canonicalA hJoin checks) (boundAjoin15 canonicalA hJoin checks)

def keysAjoin17 : List (ℕ × Pair) := keysAjoin08 ++ keysAjoin16
theorem boundAjoin17 (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ keysAjoin17, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e :=
  memFacts_append (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) keysAjoin08 keysAjoin16
    (boundAjoin08 canonicalA hJoin checks) (boundAjoin16 canonicalA hJoin checks)

theorem ACatalogIdentity : keysAjoin17 = F031V31DFS2601.prefixValues := by
  decide +kernel
theorem ABound (canonicalA : ℕ → Array Pair) (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary canonicalA b) (checks : PrefixChecks canonicalA) :
    ∀ e ∈ F031V31DFS2601.prefixValues, (fun e : ℕ × Pair => e.1 ≤ 163840 ∧ prefixReader canonicalA e.1=e.2) e := by
  rw [← ACatalogIdentity]
  exact boundAjoin17 canonicalA hJoin checks

theorem groupFromCanonicalInputs
    (canonicalT : ℕ → Array HistoricNode) (canonicalA : ℕ → Array Pair)
    (hc : CanonicalInputs canonicalT canonicalA)
    (tChecks : TableChecks canonicalT) (aChecks : PrefixChecks canonicalA) :
    GroupFacts F031V31DFS2601.rows (((rows_2613.drop 113).take 1).map toRect) (12177341945304804273 : ℤ) := by
  obtain ⟨hT,hA⟩ := hc.readers
  exact F031V31DFS2601.group_of_actual_readers (tileReader canonicalT) (prefixReader canonicalA)
    hT hA (TBound canonicalT tChecks) (ABound canonicalA hc.boundary aChecks)

end F031V31DFS2601Guarded
#print axioms F031V31DFS2601Guarded.TCatalogIdentity
#print axioms F031V31DFS2601Guarded.ACatalogIdentity
#print axioms F031V31DFS2601Guarded.TBound
#print axioms F031V31DFS2601Guarded.ABound
#print axioms F031V31DFS2601Guarded.groupFromCanonicalInputs
