import ProviderCatalog

/-! F031 V3.1 design validation draft. Not compiled or accepted.
    Q/I arithmetic is exactly the original PAQI transport, with Option
    lookups at the actual keys. No global provider reduction. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery
open P2OriginalCompactPrimitive2DAffineCandidate P2OriginalCompactPrimitive2DSoundness
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31

abbrev Pair := ℤ × ℤ
abbrev PointProvider := ℚ → Option I80
abbrev PrefixProvider := ℕ → Option Pair
abbrev QueryProvider := ℚ → Option Pair
def PointSound (p : PointProvider) : Prop :=
  ∀ q v, p q=some v → fastPoint q=v
def PrefixSound (p : PrefixProvider) : Prop :=
  ∀ n v, p n=some v → fastPrimitive n=v
def QuerySound (p : QueryProvider) : Prop :=
  ∀ q v, p q=some v → query q=v

-- Inputs are ordered by the actual function's argument roles.
def partialCalc (x q : ℚ) (v : Pair) (px pq pm : I80) : Pair :=
  (v.1 + lowerIncrement x q px.lo pq.lo,
   v.2 + upperIncrement x q pm.hi)
def tailCalc (q : ℚ) (v : Pair) (last : HistoricNode) : Pair :=
  (v.1 + ⌊(q-12)*((last.ll/12 : ℤ):ℚ)⌋,
   v.2 + ⌈(q-12)*(ceilDiv last.hh 12 : ℚ)⌉)

def queryO (p : PointProvider) (a : PrefixProvider)
    (last : Option HistoricNode) (q : ℚ) : Option Pair :=
  if q ≤ 2 then some (0,0)
  else if 12 ≤ q then zipO (tailCalc q) (a 163840) last
  else
    let n := cellIndex q
    let x := grid n
    zipO (fun v (pts : I80 × (I80 × I80)) =>
      partialCalc x q v pts.1 pts.2.1 pts.2.2)
      (a n)
      (zipO Prod.mk (p x) (zipO Prod.mk (p q) (p ((x+q)/2))))

theorem queryO_sound (p : PointProvider) (hp : PointSound p)
    (a : PrefixProvider) (ha : PrefixSound a)
    (last : Option HistoricNode)
    (hlast : ∀ v, last=some v → lookup tableArray 196608=v)
    (q : ℚ) (v : Pair) (hc : queryO p a last q=some v) :
    query q=v := by
  by_cases h2 : q ≤ 2
  · simpa only [queryO,query,if_pos h2,Option.some.injEq] using hc
  · by_cases h12 : 12 ≤ q
    · simp only [queryO,if_neg h2,if_pos h12] at hc
      have he := zipO_sound (tailCalc q) _ _ _ _ _ (ha 163840) hlast hc
      simpa only [query,if_neg h2,if_pos h12,tailQuery,tailPoint,tailCalc] using he
    · simp only [queryO,if_neg h2,if_neg h12] at hc
      let x := grid (cellIndex q)
      have hpq : ∀ z, zipO Prod.mk (p q) (p ((x+q)/2))=some z →
          (fastPoint q,fastPoint ((x+q)/2))=z := by
        intro z hz
        exact zipO_sound Prod.mk _ _ _ _ _ (hp q) (hp ((x+q)/2)) hz
      have hpts : ∀ z, zipO Prod.mk (p x) (zipO Prod.mk (p q) (p ((x+q)/2)))=some z →
          (fastPoint x,(fastPoint q,fastPoint ((x+q)/2)))=z := by
        intro z hz
        exact zipO_sound Prod.mk _ _ _ _ _ (hp x) hpq hz
      have he := zipO_sound
        (fun u (pts : I80 × (I80 × I80)) => partialCalc x q u pts.1 pts.2.1 pts.2.2)
        _ _ _ _ _ (ha (cellIndex q)) hpts hc
      simpa only [query,if_neg h2,if_neg h12,partialQuery,partialCalc,x] using he

def sortedCalc (a : ℚ) (u v : Pair) : Pair :=
  (max 0 ⌊(((v.1-u.2 : ℤ):ℚ)/a)⌋,
   max 0 ⌈(((v.2-u.1 : ℤ):ℚ)/a)⌉)
def sortedO (f : QueryProvider) (s t a : ℚ) : Option Pair :=
  if t ≤ 2 then some (0,0)
  else zipO (sortedCalc a) (f s) (f t)
theorem sortedO_sound (f : QueryProvider) (hf : QuerySound f)
    (s t a : ℚ) (v : Pair) (hc : sortedO f s t a=some v) :
    sortedIntegral s t a=v := by
  by_cases ht : t ≤ 2
  · simpa only [sortedO,sortedIntegral,if_pos ht,Option.some.injEq] using hc
  · simp only [sortedO,if_neg ht] at hc
    have he := zipO_sound (sortedCalc a) _ _ _ _ _ (hf s) (hf t) hc
    simpa only [sortedIntegral,if_neg ht,sortedCalc] using he

def constCalc (l h : ℚ) (v : I80) : Pair :=
  (⌊(h-l)*(v.lo:ℚ)⌋,⌈(h-l)*(v.hi:ℚ)⌉)
def integralO (p : PointProvider) (f : QueryProvider) (A C l h : ℚ) : Option Pair :=
  if l=h then some (0,0)
  else if A=0 then mapO (constCalc l h) (p C)
  else if A < 0 then sortedO f (A*h+C) (A*l+C) (-A)
  else sortedO f (A*l+C) (A*h+C) A
theorem integralO_sound (p : PointProvider) (hp : PointSound p)
    (f : QueryProvider) (hf : QuerySound f) (A C l h : ℚ)
    (v : Pair) (hc : integralO p f A C l h=some v) : integral A C l h=v := by
  by_cases he : l=h
  · simpa only [integralO,integral,if_pos he,Option.some.injEq] using hc
  · by_cases hz : A=0
    · simp only [integralO,if_neg he,if_pos hz] at hc
      have hh := mapO_sound (constCalc l h) _ _ _ (hp C) hc
      simpa only [integral,if_neg he,if_pos hz,constCalc] using hh
    · by_cases hn : A < 0
      · simp only [integralO,if_neg he,if_neg hz,if_pos hn] at hc
        simpa only [integral,if_neg he,if_neg hz,if_pos hn] using
          sortedO_sound f hf _ _ _ v hc
      · simp only [integralO,if_neg he,if_neg hz,if_neg hn] at hc
        simpa only [integral,if_neg he,if_neg hz,if_neg hn] using
          sortedO_sound f hf _ _ _ v hc

def pairCheck (r : Option Pair) (v : Pair) : Bool :=
  match r with | none => false | some u => decide (u=v)
theorem pairCheck_sound (r : Option Pair) (v : Pair)
    (h : pairCheck r v=true) : r=some v := by
  cases r with
  | none => simp [pairCheck] at h
  | some u =>
    have hu : u=v := by simpa [pairCheck] using h
    rw [hu]

def checkQuery (p : PointProvider) (a : PrefixProvider)
    (last : Option HistoricNode) (e : ℚ × Pair) : Bool :=
  pairCheck (queryO p a last e.1) e.2
theorem queryCatalog_sound (p : PointProvider) (hp : PointSound p)
    (a : PrefixProvider) (ha : PrefixSound a) (last : Option HistoricNode)
    (hlast : ∀ v, last=some v → lookup tableArray 196608=v)
    (xs : List (ℚ × Pair))
    (h : xs.all (checkQuery p a last)=true) :
    QuerySound (fun q => fetchO q xs) := by
  intro q v hv
  exact fetchO_from_check query (checkQuery p a last)
    (fun e he => queryO_sound p hp a ha last hlast e.1 e.2
      (pairCheck_sound _ _ he)) xs h q v hv

def checkIntegral (p : PointProvider) (f : QueryProvider)
    (e : IKey × Pair) : Bool :=
  let k := e.1
  pairCheck (integralO p f k.1 k.2.1 k.2.2.1 k.2.2.2) e.2
theorem integralCheckedCatalog_sound (p : PointProvider) (hp : PointSound p)
    (f : QueryProvider) (hf : QuerySound f) (xs : List (IKey × Pair))
    (h : xs.all (checkIntegral p f)=true) :
    IntegralSound (integralCatalog xs) := by
  apply integralCatalog_sound
  apply allCheck_sound (fun e => integralAt e.1=e.2) (checkIntegral p f) _ xs h
  intro e he
  exact integralO_sound p hp f hf _ _ _ _ _ (pairCheck_sound _ _ he)

-- Rejection and unused-branch tests: synthetic, not original data.
example : queryO (fun _ => none) (fun _ => none) none 2=some (0,0) := by decide +kernel
example : queryO (fun _ => none) (fun _ => none) none 12=none := by decide +kernel
example : queryO (fun _ => none) (fun _ => some (0,0)) none 3=none := by decide +kernel
example : integralO (fun _ => none) (fun _ => none) 1 0 1 1=some (0,0) := by decide +kernel
example : integralO (fun _ => none) (fun _ => none) 0 3 0 1=none := by decide +kernel
example : sortedO (fun _ => none) 1 2 1=some (0,0) := by decide +kernel
example : sortedO (fun _ => none) 2 3 1=none := by decide +kernel
example : pairCheck (some (0,1)) (0,2)=false := by decide +kernel
end F031V31
#print axioms F031V31.queryO_sound
#print axioms F031V31.sortedO_sound
#print axioms F031V31.integralO_sound
#print axioms F031V31.pairCheck_sound
#print axioms F031V31.queryCatalog_sound
#print axioms F031V31.integralCheckedCatalog_sound
