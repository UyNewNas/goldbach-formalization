import ImbalancedChen.P5OriginalRestoreScalarCheck

/-! F073 shared arithmetic certificates. A checked tree is sound even
if it is incomplete or not ordered: every returned key/value pair is
certified by its leaf. Each exact log/CDF value is checked separately
from the rows which consume it. Missing keys contribute zero, never an
unverified positive floor. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators
set_option maxRecDepth 2000

inductive RestoreCache (K V : Type) where
  | empty
  | leaf (key : K) (value : V)
  | split (pivot : K) (left right : RestoreCache K V)

def RestoreCache.get {K V : Type} [DecidableEq K] (less : K → K → Bool)
    (k : K) : RestoreCache K V → Option V
  | .empty => none
  | .leaf q v => if q = k then some v else none
  | .split p l r => if less k p then l.get less k else r.get less k

def RestoreCache.check {K V : Type} [DecidableEq V] (f : K → V) :
    RestoreCache K V → Bool
  | .empty => true
  | .leaf k v => decide (v = f k)
  | .split _ l r => l.check f && r.check f

theorem RestoreCache.get_sound {K V : Type} [DecidableEq K] [DecidableEq V]
    (less : K → K → Bool) (f : K → V) (t : RestoreCache K V)
    (ht : t.check f = true) (k : K) (v : V) (hv : t.get less k = some v) :
    v = f k := by
  induction t with
  | empty => simp [RestoreCache.get] at hv
  | leaf q w =>
      by_cases he : q = k
      · subst q
        simp [RestoreCache.get] at hv
        subst w
        exact of_decide_eq_true ht
      · simp [RestoreCache.get,he] at hv
  | split p l r ihl ihr =>
      have hc : l.check f = true ∧ r.check f = true := by
        simpa only [RestoreCache.check,Bool.and_eq_true] using ht
      by_cases hp : less k p = true
      · apply ihl hc.1
        simpa only [RestoreCache.get,hp,if_true] using hv
      · have hp' : less k p = false := Bool.eq_false_iff.mpr hp
        apply ihr hc.2
        simpa only [RestoreCache.get,hp',Bool.false_eq_true,if_false] using hv

abbrev RestoreLogCache := RestoreCache (ℕ × ℕ) ℕ
abbrev RestoreCDFCache := RestoreCache ℤ ℤ

def logCacheLess (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

def cdfCacheLess (a b : ℤ) : Bool := decide (a < b)

def logCacheValue (p : ℕ × ℕ) : ℕ := restoreLogFloor p.1 p.2

def cachedFloor (L : RestoreLogCache) (T : RestoreCDFCache)
    (box : RestoreBox) (c a0 a1 : ℤ) (j : Fin 8) : ℕ :=
  let e0 := 8*a0+(j.val:ℤ)*(a1-a0)
  let e1 := e0+(a1-a0)
  let b := sourceLayerB box
  let a := (2*(b:ℤ)+8*c-e1).toNat
  match L.get logCacheLess (a,b),
      T.get cdfCacheLess (e1-8*aloUnits box),
      T.get cdfCacheLess (e0-8*aloUnits box) with
  | some z, some v1, some v0 =>
      (800*b*z*2^80*(v1-v0).toNat)/(18*139776^4*a*2^112*sourceLayerP box)
  | _, _, _ => 0

theorem cachedFloor_le (L : RestoreLogCache) (T : RestoreCDFCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (box : RestoreBox) (c a0 a1 : ℤ) (j : Fin 8) :
    cachedFloor L T box c a0 a1 j ≤ fastLayer box c a0 a1 j := by
  let e0 := 8*a0+(j.val:ℤ)*(a1-a0)
  let e1 := e0+(a1-a0)
  let b := sourceLayerB box
  let a := (2*(b:ℤ)+8*c-e1).toNat
  let x := e1-8*aloUnits box
  let y := e0-8*aloUnits box
  change (match L.get logCacheLess (a,b),T.get cdfCacheLess x,T.get cdfCacheLess y with
    | some z, some v1, some v0 =>
      (800*b*z*2^80*(v1-v0).toNat)/(18*139776^4*a*2^112*sourceLayerP box)
    | _, _, _ => 0) ≤ _
  cases hz : L.get logCacheLess (a,b) with
  | none => simp
  | some z =>
      cases hx : T.get cdfCacheLess x with
      | none => simp
      | some v1 =>
          cases hy : T.get cdfCacheLess y with
          | none => simp
          | some v0 =>
              have hz' := RestoreCache.get_sound logCacheLess logCacheValue L hL _ _ hz
              have hx' := RestoreCache.get_sound cdfCacheLess polyUnits T hT _ _ hx
              have hy' := RestoreCache.get_sound cdfCacheLess polyUnits T hT _ _ hy
              simp only [hz',hx',hy',logCacheValue]
              exact le_rfl

def cachedPreparedFloor (L : RestoreLogCache) (T : RestoreCDFCache) (r : PreparedRestore) : ℕ :=
  ∑ j : Fin 8, cachedFloor L T (decodeRestoreCode r.code) r.cap r.lo r.hi j

theorem cachedPreparedFloor_le (L : RestoreLogCache) (T : RestoreCDFCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (r : PreparedRestore) :
    cachedPreparedFloor L T r ≤ preparedFloor r := by
  unfold cachedPreparedFloor preparedFloor
  exact Finset.sum_le_sum fun j _ => cachedFloor_le L T hL hT _ _ _ _ j

def cachedPreparedCheck (L : RestoreLogCache) (T : RestoreCDFCache)
    (p : PreparedRestore × ℤ) : Bool :=
  let r := p.1
  let u := p.2
  let box := decodeRestoreCode r.code
  decide (u = u3Units box ∧ intHistory box ∧ 0 < r.cap ∧
    r.cap = scalarWinner box u ∧ r.lo = max (aloUnits box) (u+1) ∧
    r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧ r.floor ≤ cachedPreparedFloor L T r)

theorem cachedPreparedCheck_sound (L : RestoreLogCache) (T : RestoreCDFCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (p : PreparedRestore × ℤ) (h : cachedPreparedCheck L T p = true) :
    p.1.floor ≤ fastBoxFloor (decodeRestoreCode p.1.code) := by
  let r := p.1
  let u := p.2
  let box := decodeRestoreCode r.code
  have hc : u = u3Units box ∧ intHistory box ∧ 0 < r.cap ∧
      r.cap = scalarWinner box u ∧ r.lo = max (aloUnits box) (u+1) ∧
      r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧ r.floor ≤ cachedPreparedFloor L T r := by
    unfold cachedPreparedCheck at h
    exact of_decide_eq_true h
  obtain ⟨hu,hh,hpos,hcap,hlo,hhi,hclip,hfloor⟩ := hc
  have hcap' : r.cap = fastCap box := by rw [hcap,hu,scalarWinner_eq]
  have hlo' : r.lo = fastClip0 box := by rw [hlo,hu]; rfl
  have hn : (intMasks box).Nonempty := by
    by_contra hnone
    have hz : fastCap box = 0 := by simp only [fastCap,dif_neg hnone]
    rw [hcap',hz] at hpos
    exact lt_irrefl _ hpos
  have hsum := hfloor.trans (cachedPreparedFloor_le L T hL hT r)
  change r.floor ≤ fastBoxFloor box
  unfold fastBoxFloor
  rw [if_pos hh,if_pos hn]
  dsimp only
  rw [← hcap',← hlo',← hhi,if_pos hclip]
  exact hsum

attribute [local irreducible] fastBoxFloor

def cachedBankCheck (L : RestoreLogCache) (T : RestoreCDFCache)
    (ps : List (PreparedRestore × ℤ)) : Bool :=
  sparseRestoreCheck (preparedCodes (scalarPreparedRows ps)) &&
    ps.all (cachedPreparedCheck L T)

theorem cachedPreparedTotal_le_sparse (L : RestoreLogCache) (T : RestoreCDFCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (ps : List (PreparedRestore × ℤ)) (h : ps.all (cachedPreparedCheck L T) = true) :
    preparedTotal (scalarPreparedRows ps) ≤ sparseRestoreFloor (preparedCodes (scalarPreparedRows ps)) := by
  unfold preparedTotal sparseRestoreFloor preparedCodes scalarPreparedRows
  simp only [List.map_map,Function.comp_def]
  apply List.sum_le_sum
  intro p hp
  exact cachedPreparedCheck_sound L T hL hT p ((List.all_eq_true.mp h) p hp)

theorem cachedPreparedTotal_le (L : RestoreLogCache) (T : RestoreCDFCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (ps : List (PreparedRestore × ℤ)) (h : cachedBankCheck L T ps = true) :
    preparedTotal (scalarPreparedRows ps) ≤ sourceRestoreTotal := by
  have hc : sparseRestoreCheck (preparedCodes (scalarPreparedRows ps)) = true ∧
      ps.all (cachedPreparedCheck L T) = true := by
    simpa only [cachedBankCheck,Bool.and_eq_true] using h
  exact (cachedPreparedTotal_le_sparse L T hL hT ps hc.2).trans (sparseRestoreFloor_le _ hc.1)

/-- Numerical certificates on disjoint sorted lists can be combined
without reevaluating any of their verified individual floor sums. -/
theorem sparseRestoreFloor_append (xs ys : List ℕ) :
    sparseRestoreFloor (xs ++ ys) = sparseRestoreFloor xs + sparseRestoreFloor ys := by
  simp only [sparseRestoreFloor,List.map_append,List.sum_append]

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

