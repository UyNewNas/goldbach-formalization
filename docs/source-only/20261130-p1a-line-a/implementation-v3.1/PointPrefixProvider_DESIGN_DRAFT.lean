import QueryIntegralProvider
import HistoricalTileBinding

/-! Uncompiled design draft, not accepted. Point checking uses at most
two table records, with explicit rejection of missing required reads.
Prefix catalogs export only certified exact original values. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31

abbrev TableProvider := ℕ → Option HistoricNode
def TableSound (t : TableProvider) : Prop :=
  ∀ i v, t i=some v → lookup tableArray i=v

-- Values outside the actual read keys are irrelevant, by point_local_congr.
-- No default value is used for any required key.
def twoRead (j : ℕ) (u v : HistoricNode) : ℕ → HistoricNode :=
  fun i => if i=j then u else v

def rawPointO (t : TableProvider) (a b : ℤ) : Option I80 :=
  if a ≤ 2*b then some (pointWith (fun _ => initial) a b)
  else if a > 12*b then mapO (fun u => pointWith (fun _ => u) a b) (t 196608)
  else
    let j := queryIndex 16384 a b
    if queryResidual 16384 a b=0 then
      mapO (fun u => pointWith (fun _ => u) a b) (t j)
    else zipO (fun u v => pointWith (twoRead j u v) a b) (t j) (t (j+1))

theorem rawPointO_sound (t : TableProvider) (ht : TableSound t)
    (a b : ℤ) (v : I80) (hc : rawPointO t a b=some v) :
    pointWith (lookup tableArray) a b=v := by
  by_cases h2 : a ≤ 2*b
  · have he : pointWith (lookup tableArray) a b=pointWith (fun _ => initial) a b := by
      simp only [pointWith,if_pos h2]
    rw [he]
    simpa only [rawPointO,if_pos h2,Option.some.injEq] using hc
  · by_cases h12 : a > 12*b
    · simp only [rawPointO,if_neg h2,if_pos h12] at hc
      have he : pointWith (lookup tableArray) a b=
          pointWith (fun _ => lookup tableArray 196608) a b := by
        apply point_local_congr
        · intro _
          rfl
        · intro _ hn
          exact (hn h12).elim
        · intro _ hn _
          exact (hn h12).elim
      rw [he]
      exact mapO_sound (fun u => pointWith (fun _ => u) a b) _ _ _ (ht 196608) hc
    · let j := queryIndex 16384 a b
      by_cases hr : queryResidual 16384 a b=0
      · simp only [rawPointO,if_neg h2,if_neg h12,if_pos hr] at hc
        have he : pointWith (lookup tableArray) a b=
            pointWith (fun _ => lookup tableArray j) a b := by
          apply point_local_congr
          · intro hx
            exact (h12 hx).elim
          · intro _ _
            rfl
          · intro _ _ hx
            exact (hx hr).elim
        rw [he]
        exact mapO_sound (fun u => pointWith (fun _ => u) a b) _ _ _ (ht j) hc
      · simp only [rawPointO,if_neg h2,if_neg h12,if_neg hr] at hc
        have he : pointWith (lookup tableArray) a b=
            pointWith (twoRead j (lookup tableArray j) (lookup tableArray (j+1))) a b := by
          apply point_local_congr
          · intro hx
            exact (h12 hx).elim
          · intro _ _
            simp [twoRead,j]
          · intro _ _ _
            have hne : j+1≠j := by omega
            change lookup tableArray (j+1)=twoRead j (lookup tableArray j) (lookup tableArray (j+1)) (j+1)
            simp [twoRead,hne]
        rw [he]
        exact zipO_sound (fun u v => pointWith (twoRead j u v) a b)
          _ _ _ _ _ (ht j) (ht (j+1)) hc

def pointO (t : TableProvider) (q : ℚ) : Option I80 :=
  rawPointO t q.num q.den

theorem pointO_sound (t : TableProvider) (ht : TableSound t) (q : ℚ)
    (v : I80) (hc : pointO t q=some v) : fastPoint q=v :=
  rawPointO_sound t ht q.num q.den v hc

def i80Check (u : Option I80) (v : I80) : Bool :=
  match u with
  | none => false
  | some w => decide (w.lo=v.lo) && decide (w.hi=v.hi)

theorem i80Check_sound (u : Option I80) (v : I80) (h : i80Check u v=true) :
    u=some v := by
  cases u with
  | none => simp [i80Check] at h
  | some w =>
    simp only [i80Check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [i80_fields_eq w v h.1 h.2]

def checkPoint (t : TableProvider) (e : ℚ × I80) : Bool :=
  i80Check (pointO t e.1) e.2

theorem pointCatalog_sound (t : TableProvider) (ht : TableSound t)
    (xs : List (ℚ × I80)) (h : xs.all (checkPoint t)=true) :
    PointSound (fun q => fetchO q xs) := by
  intro q v hv
  exact fetchO_from_check fastPoint (checkPoint t)
    (fun e he => pointO_sound t ht e.1 e.2 (i80Check_sound _ _ he)) xs h q v hv

-- A finite local read catalog is bound to the global certified reader by
-- equality of each selected index and value. No table recomputation.
theorem tableCatalog_sound (r : ℕ → HistoricNode)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)
    (xs : List (ℕ × HistoricNode))
    (hs : ∀ e ∈ xs, e.1 ≤ 196608 ∧ r e.1=e.2) :
    TableSound (fun i => fetchO i xs) := by
  intro i v hv
  obtain ⟨hi,he⟩ := hs (i,v) (fetchO_member i v xs hv)
  exact (hT i hi).trans he

theorem prefixCatalog_sound (a : ℕ → Pair)
    (hA : ∀ n, n ≤ 163840 → fastPrimitive n=a n)
    (xs : List (ℕ × Pair))
    (hs : ∀ e ∈ xs, e.1 ≤ 163840 ∧ a e.1=e.2) :
    PrefixSound (fun n => fetchO n xs) := by
  intro n v hv
  obtain ⟨hn,he⟩ := hs (n,v) (fetchO_member n v xs hv)
  exact (hA n hn).trans he

-- A batch of recurrence facts implies global prefix agreement only when
-- its facts use the same actual table and prefix readers.
def PrefixRangePass (r : Reader) (a : ℕ → Pair) (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → a (n+1)=advance r n (a n)
theorem prefixRange_join (r : Reader) (a : ℕ → Pair) (lo mid hi : ℕ)
    (hL : PrefixRangePass r a lo mid) (hR : PrefixRangePass r a mid hi) :
    PrefixRangePass r a lo hi := by
  intro n hn hhi
  by_cases hm : n < mid
  · exact hL n hn hm
  · exact hR n (by omega) hhi
theorem prefixAgreement_from_ranges (r : Reader) (a : ℕ → Pair)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)
    (h0 : a 0=(0,0)) (hStep : PrefixRangePass r a 0 163840) :
    ∀ n, n ≤ 163840 → fastPrimitive n=a n :=
  prefix_agreement r a hT h0 (fun n hn => hStep n (Nat.zero_le n) hn)

end F031V31
#print axioms F031V31.rawPointO_sound
#print axioms F031V31.pointO_sound
#print axioms F031V31.i80Check_sound
#print axioms F031V31.pointCatalog_sound
#print axioms F031V31.tableCatalog_sound
#print axioms F031V31.prefixCatalog_sound
#print axioms F031V31.prefixRange_join
#print axioms F031V31.prefixAgreement_from_ranges
