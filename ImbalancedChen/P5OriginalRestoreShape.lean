import ImbalancedChen.P5OriginalRestoreCache

/-! F073 quotient reuse: for equal integer layer shapes the large
numerator/denominator quotient is independent of the box-specific P.
The final floor divides that exact quotient by P. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators
set_option maxRecDepth 2000

structure RestoreShape where
  b : ℕ
  gap : ℤ
  x : ℤ
  step : ℤ
  deriving DecidableEq, Repr

def restoreShape (r : PreparedRestore) : RestoreShape :=
  let box := decodeRestoreCode r.code
  ⟨sourceLayerB box,8*(r.cap-r.lo),8*(r.lo-aloUnits box),r.hi-r.lo⟩

def shapeLess (p q : RestoreShape) : Bool :=
  decide (p.b < q.b ∨ p.b = q.b ∧
    (p.gap < q.gap ∨ p.gap = q.gap ∧
      (p.x < q.x ∨ p.x = q.x ∧ p.step < q.step)))

def shapeA (s : RestoreShape) (j : Fin 8) : ℕ :=
  (2*(s.b:ℤ)+s.gap-((j.val:ℤ)+1)*s.step).toNat

def shapeX (s : RestoreShape) (j : ℕ) : ℤ :=
  s.x+(j:ℤ)*s.step

def shapePreFloor (s : RestoreShape) (j : Fin 8) : ℕ :=
  let a := shapeA s j
  let V := (polyUnits (shapeX s (j.val+1))-polyUnits (shapeX s j.val)).toNat
  (800*s.b*restoreLogFloor a s.b*2^80*V)/(18*139776^4*a*2^112)

theorem shapePreFloor_div (r : PreparedRestore) (j : Fin 8) :
    shapePreFloor (restoreShape r) j / sourceLayerP (decodeRestoreCode r.code) =
      fastLayer (decodeRestoreCode r.code) r.cap r.lo r.hi j := by
  let box := decodeRestoreCode r.code
  let e0 := 8*r.lo+(j.val:ℤ)*(r.hi-r.lo)
  let e1 := e0+(r.hi-r.lo)
  have ha : shapeA (restoreShape r) j =
      (2*(sourceLayerB box:ℤ)+8*r.cap-e1).toNat := by
    unfold shapeA restoreShape
    dsimp only
    congr 1
    unfold e1 e0 box
    ring
  have hx0 : shapeX (restoreShape r) j.val = e0-8*aloUnits box := by
    unfold shapeX restoreShape
    dsimp only
    unfold e0 box
    ring
  have hx1 : shapeX (restoreShape r) (j.val+1) = e1-8*aloUnits box := by
    unfold shapeX restoreShape
    dsimp only
    unfold e1 e0 box
    push_cast
    ring
  unfold shapePreFloor fastLayer restoreLayerFloor
  dsimp only
  rw [ha,hx1,hx0,Nat.div_div_eq_div_mul]
  rfl

/-- Compute the same prequotient using already certified log and CDF
values. Missing entries contribute zero, which preserves lower bounds. -/
def cachedShapePre (L : RestoreLogCache) (T : RestoreCDFCache)
    (s : RestoreShape) (j : Fin 8) : ℕ :=
  let a := shapeA s j
  match L.get logCacheLess (a,s.b),
      T.get cdfCacheLess (shapeX s (j.val+1)),
      T.get cdfCacheLess (shapeX s j.val) with
  | some z, some v1, some v0 =>
      (800*s.b*z*2^80*(v1-v0).toNat)/(18*139776^4*a*2^112)
  | _, _, _ => 0

theorem cachedShapePre_le (L : RestoreLogCache) (T : RestoreCDFCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (s : RestoreShape) (j : Fin 8) :
    cachedShapePre L T s j ≤ shapePreFloor s j := by
  unfold cachedShapePre
  dsimp only
  cases hz : L.get logCacheLess (shapeA s j,s.b) with
  | none => simp
  | some z =>
      cases hx : T.get cdfCacheLess (shapeX s (j.val+1)) with
      | none => simp
      | some v1 =>
          cases hy : T.get cdfCacheLess (shapeX s j.val) with
          | none => simp
          | some v0 =>
              have hz' := RestoreCache.get_sound logCacheLess logCacheValue L hL _ _ hz
              have hx' := RestoreCache.get_sound cdfCacheLess polyUnits T hT _ _ hx
              have hy' := RestoreCache.get_sound cdfCacheLess polyUnits T hT _ _ hy
              simp only [hz',hx',hy',logCacheValue]
              exact le_rfl

abbrev RestoreShapeCache := RestoreCache RestoreShape (Fin 8 → ℕ)

def shapeCacheValue (L : RestoreLogCache) (T : RestoreCDFCache)
    (s : RestoreShape) : Fin 8 → ℕ := cachedShapePre L T s

/-- A shape lookup is used once per box, then the eight checked natural
quotients are divided by that box's original P. -/
def shapePreparedFloor (C : RestoreShapeCache) (r : PreparedRestore) : ℕ :=
  match C.get shapeLess (restoreShape r) with
  | none => 0
  | some qs => ∑ j : Fin 8, qs j / sourceLayerP (decodeRestoreCode r.code)

/-- A shape shard can be certified against its own checked log view.
This predicate allows disjoint shards to be assembled without
rechecking any log or shape value. -/
def ShapeCacheSound (C : RestoreShapeCache) : Prop :=
  ∀ s qs, C.get shapeLess s = some qs → ∀ j, qs j ≤ shapePreFloor s j

theorem shapeCacheSound_of_check (L : RestoreLogCache) (T : RestoreCDFCache)
    (C : RestoreShapeCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (hC : C.check (shapeCacheValue L T) = true) : ShapeCacheSound C := by
  intro s qs he j
  have hq := RestoreCache.get_sound shapeLess (shapeCacheValue L T) C hC _ _ he
  rw [hq]
  exact cachedShapePre_le L T hL hT _ j

theorem shapeCacheSound_empty : ShapeCacheSound (.empty : RestoreShapeCache) := by
  intro s qs he
  simp [RestoreCache.get] at he

theorem shapeCacheSound_split (p : RestoreShape) (l r : RestoreShapeCache)
    (hl : ShapeCacheSound l) (hr : ShapeCacheSound r) :
    ShapeCacheSound (.split p l r) := by
  intro s qs he j
  by_cases h : shapeLess s p = true
  · exact hl s qs (by simpa only [RestoreCache.get,h,if_true] using he) j
  · have h' : shapeLess s p = false := Bool.eq_false_iff.mpr h
    exact hr s qs (by simpa only [RestoreCache.get,h',Bool.false_eq_true,if_false] using he) j

theorem shapePreparedFloor_le_of_sound (C : RestoreShapeCache)
    (hC : ShapeCacheSound C) (r : PreparedRestore) :
    shapePreparedFloor C r ≤ preparedFloor r := by
  unfold shapePreparedFloor
  cases he : C.get shapeLess (restoreShape r) with
  | none => simp
  | some qs =>
      unfold preparedFloor
      apply Finset.sum_le_sum
      intro j _
      rw [← shapePreFloor_div r j]
      exact Nat.div_le_div_right (hC _ _ he j)

theorem shapePreparedFloor_le (L : RestoreLogCache) (T : RestoreCDFCache)
    (C : RestoreShapeCache)
    (hL : L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (hC : C.check (shapeCacheValue L T) = true) (r : PreparedRestore) :
    shapePreparedFloor C r ≤ preparedFloor r :=
  shapePreparedFloor_le_of_sound C (shapeCacheSound_of_check L T C hL hT hC) r

def shapePreparedCheck (C : RestoreShapeCache) (p : PreparedRestore × ℤ) : Bool :=
  let r := p.1
  let u := p.2
  let box := decodeRestoreCode r.code
  decide (u = u3Units box ∧ intHistory box ∧ 0 < r.cap ∧
    r.cap = scalarWinner box u ∧ r.lo = max (aloUnits box) (u+1) ∧
    r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧ r.floor ≤ shapePreparedFloor C r)

theorem shapePreparedCheck_sound_of_sound (C : RestoreShapeCache) (hC : ShapeCacheSound C)
    (p : PreparedRestore × ℤ) (h : shapePreparedCheck C p = true) :
    p.1.floor ≤ fastBoxFloor (decodeRestoreCode p.1.code) := by
  let r := p.1
  let u := p.2
  let box := decodeRestoreCode r.code
  have hc : u = u3Units box ∧ intHistory box ∧ 0 < r.cap ∧
      r.cap = scalarWinner box u ∧ r.lo = max (aloUnits box) (u+1) ∧
      r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧ r.floor ≤ shapePreparedFloor C r := by
    unfold shapePreparedCheck at h
    exact of_decide_eq_true h
  obtain ⟨hu,hh,hpos,hcap,hlo,hhi,hclip,hfloor⟩ := hc
  have hcap' : r.cap = fastCap box := by rw [hcap,hu,scalarWinner_eq]
  have hlo' : r.lo = fastClip0 box := by rw [hlo,hu]; rfl
  have hn : (intMasks box).Nonempty := by
    by_contra hnone
    have hz : fastCap box = 0 := by simp only [fastCap,dif_neg hnone]
    rw [hcap',hz] at hpos
    exact lt_irrefl _ hpos
  have hsum := hfloor.trans (shapePreparedFloor_le_of_sound C hC r)
  change r.floor ≤ fastBoxFloor box
  unfold fastBoxFloor
  rw [if_pos hh,if_pos hn]
  dsimp only
  rw [← hcap',← hlo',← hhi,if_pos hclip]
  exact hsum

theorem shapePreparedCheck_sound (L : RestoreLogCache) (T : RestoreCDFCache)
    (C : RestoreShapeCache) (hL : L.check logCacheValue = true)
    (hT : T.check polyUnits = true) (hC : C.check (shapeCacheValue L T) = true)
    (p : PreparedRestore × ℤ) (h : shapePreparedCheck C p = true) :
    p.1.floor ≤ fastBoxFloor (decodeRestoreCode p.1.code) :=
  shapePreparedCheck_sound_of_sound C (shapeCacheSound_of_check L T C hL hT hC) p h

attribute [local irreducible] fastBoxFloor

theorem shapePreparedTotal_le_sparse_of_sound (C : RestoreShapeCache)
    (hC : ShapeCacheSound C)
    (ps : List (PreparedRestore × ℤ)) (h : ps.all (shapePreparedCheck C) = true) :
    preparedTotal (scalarPreparedRows ps) ≤ sparseRestoreFloor (preparedCodes (scalarPreparedRows ps)) := by
  unfold preparedTotal sparseRestoreFloor preparedCodes scalarPreparedRows
  simp only [List.map_map,Function.comp_def]
  apply List.sum_le_sum
  intro p hp
  exact shapePreparedCheck_sound_of_sound C hC p ((List.all_eq_true.mp h) p hp)

theorem shapePreparedTotal_le_sparse (L : RestoreLogCache) (T : RestoreCDFCache)
    (C : RestoreShapeCache) (hL : L.check logCacheValue = true)
    (hT : T.check polyUnits = true) (hC : C.check (shapeCacheValue L T) = true)
    (ps : List (PreparedRestore × ℤ)) (h : ps.all (shapePreparedCheck C) = true) :
    preparedTotal (scalarPreparedRows ps) ≤ sparseRestoreFloor (preparedCodes (scalarPreparedRows ps)) :=
  shapePreparedTotal_le_sparse_of_sound C (shapeCacheSound_of_check L T C hL hT hC) ps h

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

