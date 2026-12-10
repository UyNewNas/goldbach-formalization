import ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows
import ImbalancedChen.P2OriginalCompactPrimitive2DAffineCandidate
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery
open P2OriginalCompactPrimitive2DAffineCandidate P2OriginalCompactPrimitive2DSoundness
open Certificates.P2HistoricQ80DefectLookup
namespace F031V31
def checkedRef {K V : Type} [DecidableEq K] (k : K) (entry : Option (K × V)) : Option V :=
  match entry with
  | none => none
  | some (key,v) => if k=key then some v else none
theorem checkedRef_sound {K V : Type} [DecidableEq K] (f : K → V) (k : K)
    (entry : Option (K × V)) (v : V)
    (hSem : ∀ key x, entry=some (key,x) → f key=x)
    (h : checkedRef k entry=some v) : f k=v := by
  cases entry with
  | none => simp [checkedRef] at h
  | some e =>
    obtain ⟨key,x⟩ := e
    by_cases hk : k=key
    · subst key
      have hx : x=v := by simpa [checkedRef] using h
      exact (hSem k x rfl).trans hx
    · simp [checkedRef,hk] at h
theorem point_local_congr (r s : ℕ → HistoricNode) (a b : ℤ)
    (ht : a > 12*b → r 196608=s 196608)
    (hm : ¬ a ≤ 2*b → ¬ a > 12*b →
      r (queryIndex 16384 a b)=s (queryIndex 16384 a b))
    (hi : ¬ a ≤ 2*b → ¬ a > 12*b → queryResidual 16384 a b ≠ 0 →
      r (queryIndex 16384 a b+1)=s (queryIndex 16384 a b+1)) :
    pointWith r a b=pointWith s a b := by
  by_cases h2 : a ≤ 2*b
  · simp only [pointWith,if_pos h2]
  · by_cases h12 : a > 12*b
    · simp only [pointWith,if_neg h2,if_pos h12,ht h12]
    · by_cases hr : queryResidual 16384 a b=0
      · simp only [pointWith,if_neg h2,if_neg h12,numerator,if_pos hr,hm h2 h12]
      · simp only [pointWith,if_neg h2,if_neg h12,numerator,if_neg hr,hm h2 h12,
          hi h2 h12 hr]
theorem point_bounded_agree (r : ℕ → HistoricNode) (a b : ℤ)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)
    (h0 : ¬ a ≤ 2*b → ¬ a > 12*b → queryIndex 16384 a b ≤ 196608)
    (h1 : ¬ a ≤ 2*b → ¬ a > 12*b → queryResidual 16384 a b ≠ 0 →
      queryIndex 16384 a b+1 ≤ 196608) :
    pointWith (lookup tableArray) a b=pointWith r a b := by
  apply point_local_congr
  · intro _
    exact hT _ le_rfl
  · intro h2 h12
    exact hT _ (h0 h2 h12)
  · intro h2 h12 hr
    exact hT _ (h1 h2 h12 hr)
theorem fastPoint_bounded_agree (r : ℕ → HistoricNode) (q : ℚ)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)
    (h0 : ¬ q.num ≤ 2*(q.den:ℤ) → ¬ q.num > 12*(q.den:ℤ) →
      queryIndex 16384 q.num q.den ≤ 196608)
    (h1 : ¬ q.num ≤ 2*(q.den:ℤ) → ¬ q.num > 12*(q.den:ℤ) →
      queryResidual 16384 q.num q.den ≠ 0 → queryIndex 16384 q.num q.den+1 ≤ 196608) :
    fastPoint q=pointWith r q.num q.den := point_bounded_agree r _ _ hT h0 h1
theorem i80_fields_eq (a b : I80) (hl : a.lo=b.lo) (hh : a.hi=b.hi) : a=b := by
  cases a
  cases b
  cases hl
  cases hh
  rfl
theorem prefix_step (r : Reader) (n : ℕ) (p : ℤ × ℤ)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)
    (hn : n < 163840) (hp : fastPrimitive n=p) :
    fastPrimitive (n+1)=advance r n p := by
  have h := primitive_block_sound r n 1 (by omega) (fun i hi => hT i (by omega)) p hp
  exact h
theorem prefix_agreement (r : Reader) (a : ℕ → ℤ × ℤ)
    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)
    (h0 : a 0=(0,0))
    (hStep : ∀ n, n < 163840 → a (n+1)=advance r n (a n)) :
    ∀ n, n ≤ 163840 → fastPrimitive n=a n := by
  intro n
  induction n with
  | zero =>
    intro _
    exact h0.symm
  | succ n ih =>
    intro hn
    exact (prefix_step r n (a n) hT (by omega) (ih (by omega))).trans (hStep n (by omega)).symm
def partialWith (p : ℚ → I80) (a : ℕ → ℤ × ℤ) (q : ℚ) : ℤ × ℤ :=
  let n := cellIndex q
  let x := grid n
  let v := a n
  (v.1 + lowerIncrement x q (p x).lo (p q).lo,
   v.2 + upperIncrement x q (p ((x+q)/2)).hi)
def tailWith (a : ℕ → ℤ × ℤ) (last : HistoricNode) (q : ℚ) : ℤ × ℤ :=
  let v := a 163840
  (v.1 + ⌊(q-12)*((last.ll/12 : ℤ):ℚ)⌋,
   v.2 + ⌈(q-12)*(ceilDiv last.hh 12 : ℚ)⌉)
def queryWith (p : ℚ → I80) (a : ℕ → ℤ × ℤ) (last : HistoricNode) (q : ℚ) : ℤ × ℤ :=
  if q ≤ 2 then (0,0) else if 12 ≤ q then tailWith a last q else partialWith p a q
theorem query_transport (p : ℚ → I80) (a : ℕ → ℤ × ℤ) (last : HistoricNode) (q : ℚ)
    (hTail : ¬ q ≤ 2 → 12 ≤ q →
      fastPrimitive 163840=a 163840 ∧ lookup tableArray 196608=last)
    (hPart : ¬ q ≤ 2 → ¬ 12 ≤ q →
      fastPrimitive (cellIndex q)=a (cellIndex q) ∧
      fastPoint (grid (cellIndex q))=p (grid (cellIndex q)) ∧
      fastPoint q=p q ∧ fastPoint ((grid (cellIndex q)+q)/2)=p ((grid (cellIndex q)+q)/2)) :
    query q=queryWith p a last q := by
  by_cases h2 : q ≤ 2
  · simp only [query,queryWith,if_pos h2]
  · by_cases h12 : 12 ≤ q
    · obtain ⟨ha,ht⟩ := hTail h2 h12
      simp only [query,queryWith,if_neg h2,if_pos h12,tailQuery,tailWith,tailPoint,ha,ht]
    · obtain ⟨ha,hx,hq,hm⟩ := hPart h2 h12
      simp only [query,queryWith,if_neg h2,if_neg h12,partialQuery,partialWith,ha,hx,hq,hm]
def sortedWith (f : ℚ → ℤ × ℤ) (s t a : ℚ) : ℤ × ℤ :=
  if t ≤ 2 then (0,0)
  else (max 0 ⌊(((f t).1-(f s).2 : ℤ):ℚ)/a⌋,
        max 0 ⌈(((f t).2-(f s).1 : ℤ):ℚ)/a⌉)
def integralWith (p : ℚ → I80) (f : ℚ → ℤ × ℤ) (A C l h : ℚ) : ℤ × ℤ :=
  if l=h then (0,0)
  else if A=0 then (⌊(h-l)*((p C).lo:ℚ)⌋,⌈(h-l)*((p C).hi:ℚ)⌉)
  else if A < 0 then sortedWith f (A*h+C) (A*l+C) (-A)
  else sortedWith f (A*l+C) (A*h+C) A
theorem sorted_transport (f : ℚ → ℤ × ℤ) (s t a : ℚ)
    (hEq : ¬ t ≤ 2 → query s=f s ∧ query t=f t) :
    sortedIntegral s t a=sortedWith f s t a := by
  by_cases ht : t ≤ 2
  · simp only [sortedIntegral,sortedWith,if_pos ht]
  · obtain ⟨hs,hT⟩ := hEq ht
    simp only [sortedIntegral,sortedWith,if_neg ht,hs,hT]
theorem integral_transport (p : ℚ → I80) (f : ℚ → ℤ × ℤ) (A C l h : ℚ)
    (hConst : l≠h → A=0 → fastPoint C=p C)
    (hNeg : l≠h → A≠0 → A < 0 → ¬ A*l+C ≤ 2 →
      query (A*h+C)=f (A*h+C) ∧ query (A*l+C)=f (A*l+C))
    (hPos : l≠h → A≠0 → ¬ A < 0 → ¬ A*h+C ≤ 2 →
      query (A*l+C)=f (A*l+C) ∧ query (A*h+C)=f (A*h+C)) :
    integral A C l h=integralWith p f A C l h := by
  by_cases he : l=h
  · simp only [integral,integralWith,if_pos he]
  · by_cases hz : A=0
    · simp only [integral,integralWith,if_neg he,if_pos hz,hConst he hz]
    · by_cases hn : A < 0
      · simp only [integral,integralWith,if_neg he,if_neg hz,if_pos hn]
        exact sorted_transport f _ _ _ (hNeg he hz hn)
      · simp only [integral,integralWith,if_neg he,if_neg hz,if_neg hn]
        exact sorted_transport f _ _ _ (hPos he hz hn)
end F031V31
#print axioms F031V31.checkedRef_sound
#print axioms F031V31.point_local_congr
#print axioms F031V31.point_bounded_agree
#print axioms F031V31.fastPoint_bounded_agree
#print axioms F031V31.i80_fields_eq
#print axioms F031V31.prefix_step
#print axioms F031V31.prefix_agreement
#print axioms F031V31.query_transport
#print axioms F031V31.sorted_transport
#print axioms F031V31.integral_transport
