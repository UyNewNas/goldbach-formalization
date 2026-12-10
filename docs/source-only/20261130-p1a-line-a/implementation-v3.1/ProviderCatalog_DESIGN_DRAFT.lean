import NGeneric

/-!
F031 V3.1 design-validation draft. NOT compiled or accepted.
All semantics refer to the original definitions. The catalog is finite and
fail-closed; this file neither checks production data nor introduces axioms.
-/
open ImbalancedChen
open P2OriginalCompactPrimitive2DAffineCandidate
open P2OriginalCompactOriginalCertificateAcceptance
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31

def fetchO {K V : Type} [DecidableEq K] (k : K) : List (K × V) → Option V
  | [] => none
  | (key,v)::xs => if k=key then some v else fetchO k xs

theorem fetchO_member {K V : Type} [DecidableEq K] (k : K) (v : V)
    (xs : List (K × V)) (h : fetchO k xs = some v) :
    (k,v) ∈ xs := by
  induction xs with
  | nil => simp [fetchO] at h
  | cons e xs ih =>
    obtain ⟨key,w⟩ := e
    by_cases hk : k=key
    · subst key
      have hw : w=v := by simpa [fetchO] using h
      subst w
      exact List.mem_cons_self
    · have ht : fetchO k xs = some v := by simpa only [fetchO,if_neg hk] using h
      exact List.mem_cons_of_mem _ (ih ht)

theorem fetchO_semantic {K V : Type} [DecidableEq K] (f : K → V)
    (xs : List (K × V)) (hs : ∀ e ∈ xs, f e.1=e.2)
    (k : K) (v : V) (h : fetchO k xs=some v) : f k=v :=
  hs (k,v) (fetchO_member k v xs h)

theorem fetchO_from_check {K V : Type} [DecidableEq K] (f : K → V)
    (checkOne : K × V → Bool)
    (hOne : ∀ e, checkOne e=true → f e.1=e.2)
    (xs : List (K × V)) (hAll : xs.all checkOne=true)
    (k : K) (v : V) (h : fetchO k xs=some v) : f k=v :=
  fetchO_semantic f xs
    (allCheck_sound (fun e => f e.1=e.2) checkOne hOne xs hAll) k v h

-- A bucket selector is untrusted for completeness, but sound when it
-- returns an actual member of the certified catalog.
def catalogO {K V : Type} [DecidableEq K]
    (buckets : List (List (K × V))) (select : K → Nat) (k : K) : Option V :=
  match buckets[select k]? with
  | none => none
  | some xs => fetchO k xs

theorem catalogO_sound {K V : Type} [DecidableEq K] (f : K → V)
    (buckets : List (List (K × V))) (select : K → Nat)
    (hs : ∀ xs ∈ buckets, ∀ e ∈ xs, f e.1=e.2)
    (k : K) (v : V) (h : catalogO buckets select k=some v) : f k=v := by
  cases he : buckets[select k]? with
  | none => simp [catalogO,he] at h
  | some xs =>
    have hm : xs ∈ buckets := List.mem_of_getElem? he
    have hf : fetchO k xs=some v := by simpa only [catalogO,he] using h
    exact fetchO_semantic f xs (hs xs hm) k v hf

def logCatalog (xs : List (ℚ × I80)) : LogProvider :=
  fun q => fetchO q xs

theorem logCatalog_sound (xs : List (ℚ × I80))
    (h : xs.all (fun e => checkLog e.1 e.2)=true) : LogSound (logCatalog xs) := by
  intro q v hq
  exact fetchO_from_check Certificates.P2HistoricLogPointInterpreter.logI
    (fun e => checkLog e.1 e.2)
    (fun e he => checkLog_sound e.1 e.2 he) xs h q v hq

abbrev IKey := ℚ × ℚ × ℚ × ℚ
def integralAt (k : IKey) : ℤ × ℤ :=
  integral k.1 k.2.1 k.2.2.1 k.2.2.2
def integralCatalog (xs : List (IKey × (ℤ × ℤ))) : IntegralProvider :=
  fun A C l h => fetchO (A,C,l,h) xs
theorem integralCatalog_sound (xs : List (IKey × (ℤ × ℤ)))
    (hs : ∀ e ∈ xs, integralAt e.1=e.2) : IntegralSound (integralCatalog xs) := by
  intro A C l h v hv
  exact fetchO_semantic integralAt xs hs (A,C,l,h) v hv

-- Each group uses its own local providers; joins consume Prop results,
-- not a giant global lookup table.
theorem rowGroup_sound
    (ints : List (IKey × (ℤ × ℤ))) (logs : List (ℚ × I80))
    (hI : ∀ e ∈ ints, integralAt e.1=e.2)
    (hL : logs.all (fun e => checkLog e.1 e.2)=true)
    (rows : List Row)
    (hG : rows.all (geometryCheck (logCatalog logs))=true)
    (hN : rows.all (numericCheck (integralCatalog ints) (logCatalog logs))=true) :
    (∀ row ∈ rows, GeometryOK row) ∧ (∀ row ∈ rows, NumericOK row) := by
  constructor
  · exact allCheck_sound GeometryOK (geometryCheck (logCatalog logs))
      (geometryCheck_sound _ (logCatalog_sound logs hL)) rows hG
  · exact allCheck_sound NumericOK (numericCheck (integralCatalog ints) (logCatalog logs))
      (numericCheck_sound _ (integralCatalog_sound ints hI) _
        (logCatalog_sound logs hL)) rows hN

-- Small negative tests; synthetic, not production acceptance.
example : fetchO (1 : Nat) ([] : List (Nat × Nat)) = none := by rfl
example : fetchO (2 : Nat) [(1,7)] = none := by decide +kernel
example : fetchO (1 : Nat) [(1,7)] = some 7 := by decide +kernel
example : fetchO (2 : Nat) [(1,7),(2,7)] = some 7 := by decide +kernel
example : catalogO ([[(1,7)]] : List (List (Nat × Nat))) (fun _ => 1) 1 = none := by decide +kernel
end F031V31

#print axioms F031V31.fetchO_member
#print axioms F031V31.fetchO_semantic
#print axioms F031V31.fetchO_from_check
#print axioms F031V31.catalogO_sound
#print axioms F031V31.logCatalog_sound
#print axioms F031V31.integralCatalog_sound
#print axioms F031V31.rowGroup_sound
