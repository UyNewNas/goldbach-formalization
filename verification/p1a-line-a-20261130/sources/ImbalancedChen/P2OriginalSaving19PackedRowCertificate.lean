import ImbalancedChen.P2OriginalSaving19FiniteCheck

/-! Compact literal representation of the same checked row certificate.
All finite array dimensions and permutation bounds are checked explicitly.
This changes the storage representation, not the mathematical checks. -/
namespace ImbalancedChen.P2OriginalSaving19PackedRowCertificate
open P2OriginalSaving19Archive P2OriginalSaving19RowCertificate
structure PackedCertificate where
  geometry : GeometryRow
  perm : Array ℕ
  lower : Array (Array ℚ)
  upper : Array (Array ℚ)
  weights : Array ℕ
  weightDen : ℕ
  deviations : Array (Array ℕ)
  deviationDen : Array ℕ
  savedQ80 : Array ℤ
  savedQ96 : ℤ
  deriving Inhabited

def PackedShape (r : PackedCertificate) : Prop :=
  r.perm.size = 8 ∧ (∀ i : Fin 8, r.perm[i.val]! < 8) ∧
  r.lower.size = 8 ∧ (∀ i : Fin 8, (r.lower[i.val]!).size = 8) ∧
  r.upper.size = 8 ∧ (∀ i : Fin 8, (r.upper[i.val]!).size = 8) ∧
  r.weights.size = 9 ∧ r.deviations.size = 10 ∧
  (∀ j : Fin 10, (r.deviations[j.val]!).size = 9) ∧
  r.deviationDen.size = 10 ∧ r.savedQ80.size = 10
instance (r : PackedCertificate) : Decidable (PackedShape r) := by
  unfold PackedShape
  infer_instance

def decode (r : PackedCertificate) : Certificate where
  geometry := r.geometry
  perm := fun i => ⟨r.perm[i.val]! % 8, Nat.mod_lt _ (by decide)⟩
  lower := fun i j => (r.lower[i.val]!)[j.val]!
  upper := fun i j => (r.upper[i.val]!)[j.val]!
  weights := fun i => r.weights[i.val]!
  weightDen := r.weightDen
  deviations := fun j i => (r.deviations[j.val]!)[i.val]!
  deviationDen := fun j => r.deviationDen[j.val]!
  savedQ80 := fun j => r.savedQ80[j.val]!
  savedQ96 := r.savedQ96

theorem permutation_decode_exact (r : PackedCertificate) (h : PackedShape r) (i : Fin 8) :
    ((decode r).perm i).val = r.perm[i.val]! :=
  Nat.mod_eq_of_lt (h.2.1 i)

#print axioms permutation_decode_exact
end ImbalancedChen.P2OriginalSaving19PackedRowCertificate
