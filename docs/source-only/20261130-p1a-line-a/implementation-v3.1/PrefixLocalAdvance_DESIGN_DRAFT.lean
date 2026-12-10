import PointPrefixProvider

/-!
F031 V3.1 B.A1 — concrete prefix check from recovered original Fast source.
Uncompiled design draft. Original archive:
verification/p1a-line-a-20261130/evidence/F031Q80PrimitiveFast20261206/F031-fast-primitive-evaluator.tar.gz
blob b081dc73f4130093bead3bb54dfb7794ac9fd6ad; original documented archive
SHA256 53bbe3ae7acc6074b53f8ae4795d7232be6190a28fbef932e867aab2f82b85e7.
No production acceptance. The original advance is never evaluated using the
full table during finite checks.
-/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31

-- Exact original integer increment, using three checked point values.
def prefixCalc (p : Pair) (x y z : I80) : Pair :=
  (p.1+(x.lo+y.lo)/32768, p.2+ceilDiv z.hi 16384)

def prefixStepO (t : TableProvider) (n : ℕ) (p : Pair) : Option Pair :=
  zipO (fun (xy : I80 × I80) z => prefixCalc p xy.1 xy.2 z)
    (zipO Prod.mk
      (rawPointO t (32768+(n:ℤ)) 16384)
      (rawPointO t (32768+((n+1:ℕ):ℤ)) 16384))
    (rawPointO t (65537+2*(n:ℤ)) 32768)

theorem prefixStepO_sound (t : TableProvider) (ht : TableSound t)
    (n : ℕ) (p v : Pair) (hc : prefixStepO t n p=some v) :
    advance (lookup tableArray) n p=v := by
  have hxy : ∀ w, zipO Prod.mk
      (rawPointO t (32768+(n:ℤ)) 16384)
      (rawPointO t (32768+((n+1:ℕ):ℤ)) 16384)=some w →
      (pointWith (lookup tableArray) (32768+(n:ℤ)) 16384,
       pointWith (lookup tableArray) (32768+((n+1:ℕ):ℤ)) 16384)=w := by
    intro w hw
    exact zipO_sound Prod.mk _ _ _ _ _
      (rawPointO_sound t ht _ _) (rawPointO_sound t ht _ _) hw
  have hh := zipO_sound (fun (xy : I80 × I80) z => prefixCalc p xy.1 xy.2 z)
    _ _ _ _ _ hxy (rawPointO_sound t ht _ _) hc
  simpa only [prefixCalc,advance,endpointWith,midWith] using hh

structure PrefixStepRecord where
  n : ℕ
  before : Pair
  after : Pair

def prefixRecordCheck (t : TableProvider) (e : PrefixStepRecord) : Bool :=
  decide (e.n < 163840) && pairCheck (prefixStepO t e.n e.before) e.after

theorem prefixRecordCheck_sound (t : TableProvider) (ht : TableSound t)
    (e : PrefixStepRecord) (hc : prefixRecordCheck t e=true) :
    e.n < 163840 ∧ advance (lookup tableArray) e.n e.before=e.after := by
  simp only [prefixRecordCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1,prefixStepO_sound t ht _ _ _ (pairCheck_sound _ _ hc.2)⟩

-- Every checked record is connected to the SAME global prefix reader.
def PrefixStepBound (a : ℕ → Pair) (e : PrefixStepRecord) : Prop :=
  a e.n=e.before ∧ a (e.n+1)=e.after

theorem prefixBatchRange (t : TableProvider) (ht : TableSound t)
    (a : ℕ → Pair) (xs : List PrefixStepRecord) (lo hi : ℕ)
    (hc : xs.all (prefixRecordCheck t)=true)
    (hb : ∀ e ∈ xs, PrefixStepBound a e)
    (hcover : ∀ n, lo ≤ n → n < hi → ∃ e ∈ xs, e.n=n) :
    PrefixRangePass (lookup tableArray) a lo hi := by
  intro n hlo hhi
  obtain ⟨e,he,hen⟩ := hcover n hlo hhi
  obtain ⟨hbefore,hafter⟩ := hb e he
  have hs := (prefixRecordCheck_sound t ht e ((List.all_eq_true.mp hc) e he)).2
  have hstep : a (e.n+1)=advance (lookup tableArray) e.n (a e.n) := by
    rw [hbefore,hafter]
    exact hs.symm
  simpa only [hen] using hstep

-- Use the original reader symbolically in the final prefix induction.
-- Its equality to itself is rfl; table values are not reduced by this proof.
theorem prefixFromCheckedRanges (a : ℕ → Pair)
    (h0 : a 0=(0,0))
    (hs : PrefixRangePass (lookup tableArray) a 0 163840) :
    ∀ n, n ≤ 163840 → fastPrimitive n=a n :=
  prefixAgreement_from_ranges (lookup tableArray) a (fun _ _ => rfl) h0 hs

end F031V31
#print axioms F031V31.prefixStepO_sound
#print axioms F031V31.prefixRecordCheck_sound
#print axioms F031V31.prefixBatchRange
#print axioms F031V31.prefixFromCheckedRanges
