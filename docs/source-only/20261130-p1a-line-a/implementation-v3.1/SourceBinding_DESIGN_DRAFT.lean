import RootAssembly

/-!
F031 V3.1 source-binding design prototype.
Uncompiled; no production acceptance. The actual source type and projection
are parameters, so this module does not guess the unavailable source
partition definitions. Instantiate with the original Bounds and toRect
only after restoring their accepted module identities.
-/
open ImbalancedChen
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactOriginalCertificateAcceptance
namespace F031V31

structure RowPayload where
  pieces : List ZPiece
  upper : ℤ

def rowFromBound {B : Type} (rectOf : B → Rect) (e : B × RowPayload) : Row :=
  { rect := rectOf e.1, pieces := e.2.pieces, upper := e.2.upper }

def boundRows {B : Type} (rectOf : B → Rect) (es : List (B × RowPayload)) : List Row :=
  es.map (rowFromBound rectOf)

theorem boundRows_map {B : Type} (rectOf : B → Rect) (es : List (B × RowPayload)) :
    (boundRows rectOf es).map Row.rect = (es.map Prod.fst).map rectOf := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change rectOf e.1 :: (boundRows rectOf es).map Row.rect =
      rectOf e.1 :: (es.map Prod.fst).map rectOf
    rw [ih]

theorem boundRows_source {B : Type} (rectOf : B → Rect)
    (es : List (B × RowPayload)) (original : List B)
    (h : es.map Prod.fst=original) :
    (boundRows rectOf es).map Row.rect=original.map rectOf := by
  rw [boundRows_map,h]

-- The comparison is between the actual candidate list and actual imported
-- original source list, not two independently generated candidates.
def sourceCheck {B : Type} [DecidableEq B]
    (es : List (B × RowPayload)) (original : List B) : Bool :=
  decide (es.map Prod.fst=original)

theorem sourceCheck_sound {B : Type} [DecidableEq B]
    (rectOf : B → Rect) (es : List (B × RowPayload)) (original : List B)
    (h : sourceCheck es original=true) :
    (boundRows rectOf es).map Row.rect=original.map rectOf :=
  boundRows_source rectOf es original (of_decide_eq_true h)

theorem boundRows_append {B : Type} (rectOf : B → Rect)
    (xs ys : List (B × RowPayload)) :
    boundRows rectOf (xs++ys)=boundRows rectOf xs++boundRows rectOf ys := by
  simp only [boundRows,List.map_append]

theorem source_append {B : Type} (xs ys a b : List B)
    (hx : xs=a) (hy : ys=b) : xs++ys=a++b :=
  congrArg₂ List.append hx hy

theorem source_drop_left {B : Type} (xs ys a b : List B) (n : ℕ)
    (hx : xs=a.drop n) (hy : ys=b) (hlen : n≤a.length) :
    xs++ys=(a++b).drop n := by
  exact (congrArg₂ List.append hx hy).trans
    (List.drop_append_of_le_length hlen).symm

-- One group represents exactly the same row list in every premise.
-- No global provider lookup is necessary after the group is certified.
theorem boundGroup_from_checks {B : Type} [DecidableEq B]
    (rectOf : B → Rect) (es : List (B × RowPayload)) (original : List B)
    (ints : List (IKey × (ℤ × ℤ))) (logs : List (ℚ × Certificates.P2HistoricQ80DefectLookup.I80))
    (hI : ∀ e ∈ ints, integralAt e.1=e.2)
    (hL : logs.all (fun e => checkLog e.1 e.2)=true)
    (charge : ℤ)
    (hs : sourceCheck es original=true)
    (hg : (boundRows rectOf es).all (geometryCheck (logCatalog logs))=true)
    (hn : (boundRows rectOf es).all (numericCheck (integralCatalog ints) (logCatalog logs))=true)
    (hu : ((boundRows rectOf es).map Row.upper).sum=charge) :
    GroupFacts (boundRows rectOf es) (original.map rectOf) charge :=
  groupFromChecks ints logs hI hL _ _ charge
    (sourceCheck_sound rectOf es original hs) hu hg hn

theorem boundGroup_join {B : Type}
    (rectOf : B → Rect) (xs ys : List (B × RowPayload))
    (a b : List B) (sx sy : ℤ)
    (hx : GroupFacts (boundRows rectOf xs) (a.map rectOf) sx)
    (hy : GroupFacts (boundRows rectOf ys) (b.map rectOf) sy) :
    GroupFacts (boundRows rectOf (xs++ys)) ((a++b).map rectOf) (sx+sy) := by
  simpa only [boundRows_append,List.map_append] using
    groupAppend _ _ _ _ sx sy hx hy

theorem boundGroup_source_transport {B : Type} (rectOf : B → Rect)
    (xs : List Row) (a b : List B) (u v : ℤ)
    (h : GroupFacts xs (a.map rectOf) u) (hs : a=b) (hu : u=v) :
    GroupFacts xs (b.map rectOf) v :=
  groupTransport xs _ _ u v h (congrArg (List.map rectOf) hs) hu

end F031V31
#print axioms F031V31.boundRows_map
#print axioms F031V31.boundRows_source
#print axioms F031V31.sourceCheck_sound
#print axioms F031V31.boundRows_append
#print axioms F031V31.source_append
#print axioms F031V31.source_drop_left
#print axioms F031V31.boundGroup_from_checks
#print axioms F031V31.boundGroup_join
#print axioms F031V31.boundGroup_source_transport
