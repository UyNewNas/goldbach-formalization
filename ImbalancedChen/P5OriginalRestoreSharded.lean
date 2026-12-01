import ImbalancedChen.P5OriginalRestoreBatch

/-! Sharded global tables. Log keys are assigned to one global shard
and reused across independently certified shapes. The row's supplied
shape shard index is only a lookup hint: a wrong index cannot create
an unverified positive contribution. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

set_option maxRecDepth 2000

def cachedShapePreSharded (T : RestoreCDFCache) (s : RestoreShape) (j : Fin 8) :
    List RestoreLogCache → ℕ
  | [] => 0
  | L::Ls =>
      let v := cachedShapePre L T s j
      if v = 0 then cachedShapePreSharded T s j Ls else v

theorem cachedShapePreSharded_le (Ls : List RestoreLogCache) (T : RestoreCDFCache)
    (hL : ∀ L ∈ Ls, L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (s : RestoreShape) (j : Fin 8) :
    cachedShapePreSharded T s j Ls ≤ shapePreFloor s j := by
  induction Ls with
  | nil => exact Nat.zero_le _
  | cons L Ls ih =>
      unfold cachedShapePreSharded
      dsimp only
      split
      · exact ih (fun K hK => hL K (List.mem_cons_of_mem _ hK))
      · exact cachedShapePre_le L T (hL L List.mem_cons_self) hT s j

def shardedShapeValue (Ls : List RestoreLogCache) (T : RestoreCDFCache)
    (s : RestoreShape) : Fin 8 → ℕ := fun j => cachedShapePreSharded T s j Ls

theorem shapeCacheSound_of_shards (Ls : List RestoreLogCache) (T : RestoreCDFCache)
    (C : RestoreShapeCache)
    (hL : ∀ L ∈ Ls, L.check logCacheValue = true) (hT : T.check polyUnits = true)
    (hC : C.check (shardedShapeValue Ls T) = true) : ShapeCacheSound C := by
  intro s qs he j
  have hq := RestoreCache.get_sound shapeLess (shardedShapeValue Ls T) C hC _ _ he
  rw [hq]
  exact cachedShapePreSharded_le Ls T hL hT _ j

abbrev IndexedRestoreRow := (PreparedRestore × ℤ) × ℕ

def indexedRows (rs : List IndexedRestoreRow) : List (PreparedRestore × ℤ) :=
  rs.map Prod.fst

def selectedShapeShard (Cs : List RestoreShapeCache) (n : ℕ) : RestoreShapeCache :=
  (Cs[n]?).getD .empty

theorem selectedShapeShard_sound (Cs : List RestoreShapeCache)
    (hCs : ∀ C ∈ Cs, ShapeCacheSound C) (n : ℕ) :
    ShapeCacheSound (selectedShapeShard Cs n) := by
  unfold selectedShapeShard
  cases h : Cs[n]? with
  | none => exact shapeCacheSound_empty
  | some C => exact hCs C (List.mem_of_getElem? h)

def indexedRowCheck (Cs : List RestoreShapeCache) (r : IndexedRestoreRow) : Bool :=
  shapePreparedCheck (selectedShapeShard Cs r.2) r.1

theorem indexedRowCheck_sound (Cs : List RestoreShapeCache)
    (hCs : ∀ C ∈ Cs, ShapeCacheSound C) (r : IndexedRestoreRow)
    (h : indexedRowCheck Cs r = true) :
    r.1.1.floor ≤ fastBoxFloor (decodeRestoreCode r.1.1.code) :=
  shapePreparedCheck_sound_of_sound _ (selectedShapeShard_sound Cs hCs r.2) _ h

attribute [local irreducible] fastBoxFloor

theorem indexedTotal_le_sparse (Cs : List RestoreShapeCache)
    (hCs : ∀ C ∈ Cs, ShapeCacheSound C) (rs : List IndexedRestoreRow)
    (h : rs.all (indexedRowCheck Cs) = true) :
    preparedTotal (scalarPreparedRows (indexedRows rs)) ≤
      sparseRestoreFloor (preparedCodes (scalarPreparedRows (indexedRows rs))) := by
  unfold preparedTotal sparseRestoreFloor preparedCodes scalarPreparedRows indexedRows
  simp only [List.map_map,Function.comp_def]
  apply List.sum_le_sum
  intro r hr
  exact indexedRowCheck_sound Cs hCs r ((List.all_eq_true.mp h) r hr)

def makeIndexedRestoreBatch {a b : ℕ} (Cs : List RestoreShapeCache)
    (hCs : ∀ C ∈ Cs, ShapeCacheSound C)
    (codes old : List ℕ) (rs : List IndexedRestoreRow)
    (hr : restoreRangeCheck a b codes = true)
    (hp : restorePartitionCheck codes old
      (preparedCodes (scalarPreparedRows (indexedRows rs))) = true)
    (hc : rs.all (indexedRowCheck Cs) = true) : RestoreBatch a b where
  codes := codes
  oldCodes := old
  newCodes := preparedCodes (scalarPreparedRows (indexedRows rs))
  value := preparedTotal (scalarPreparedRows (indexedRows rs))
  rangeOK := hr
  partitionOK := restorePartitionCheck_sum _ _ _ hp
  valueOK := indexedTotal_le_sparse Cs hCs rs hc

@[simp] theorem RestoreBatch.append_value {a b c : ℕ}
    (x : RestoreBatch a b) (y : RestoreBatch b c) :
    (x.append y).value = x.value+y.value := rfl

@[simp] theorem RestoreBatch.append_oldCodes {a b c : ℕ}
    (x : RestoreBatch a b) (y : RestoreBatch b c) :
    (x.append y).oldCodes = x.oldCodes++y.oldCodes := rfl

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

