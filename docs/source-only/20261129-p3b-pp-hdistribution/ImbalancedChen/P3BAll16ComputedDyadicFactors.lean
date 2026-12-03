import ImbalancedChen.P3BAll16ComputedActiveEndpoints

/-!
Exact half-open dyadic factors of the original computed ALL16 signed PP
cell. The complete physical coefficient and its original beta are fixed
before the factor restriction.
-/

noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen

namespace ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors


def length (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)

def piece (f : ℕ → ℝ) (k n : ℕ) : ℝ :=
  if 0 < n ∧ Nat.log2 n = k then f n else 0

def indices (Q : ℝ) : Finset ℕ := Finset.range (Nat.log2 (Nat.floor Q) + 1)

theorem piece_nonzero {f : ℕ → ℝ} {k n : ℕ} (h : piece f k n ≠ 0) :
    f n ≠ 0 ∧ 0 < n ∧ Nat.log2 n = k := by
  by_cases hc : 0 < n ∧ Nat.log2 n = k
  · exact ⟨by simpa [piece, hc] using h, hc⟩
  · simp [piece, hc] at h

theorem half_open {n k : ℕ} (hn : 0 < n) :
    Nat.log2 n = k ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := Nat.log2_eq_iff hn.ne'

theorem piece_support {f : ℕ → ℝ} {k n : ℕ} (h : piece f k n ≠ 0) :
    n ∈ Part3.factorCarrier (length k) := by
  have hn := piece_nonzero h
  have hb := (half_open hn.2.1).mp hn.2.2
  have h2 : 2 * length k = ((2 ^ (k + 1) : ℕ) : ℝ) := by
    simp only [length, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  apply Finset.mem_Icc.mpr
  constructor
  · change Nat.ceil ((2 ^ k : ℕ) : ℝ) ≤ n
    simpa only [Nat.ceil_natCast] using hb.1
  · change n ≤ Nat.floor (2 * length k)
    rw [h2, Nat.floor_natCast]
    exact hb.2.le

theorem active_index_bound {Q : ℝ} {n k : ℕ} (hn : 0 < n)
    (hlog : Nat.log2 n = k) (hQ : (n : ℝ) ≤ Q) : k ∈ indices Q := by
  have hfloor : n ≤ Nat.floor Q := Nat.le_floor hQ
  have hfpos : Nat.floor Q ≠ 0 := by omega
  apply Finset.mem_range.mpr
  have hpower : 2 ^ k ≤ Nat.floor Q := by
    rw [← hlog]
    exact (Nat.log2_self_le hn.ne').trans hfloor
  exact Nat.lt_succ_of_le ((Nat.le_log2 hfpos).mpr hpower)

theorem active_length_le {f : ℕ → ℝ} {Q : ℝ} {k n : ℕ}
    (h : piece f k n ≠ 0) (hQ : (n : ℝ) ≤ Q) : length k ≤ Q := by
  have hb := (half_open (piece_nonzero h).2.1).mp (piece_nonzero h).2.2
  change ((2 ^ k : ℕ) : ℝ) ≤ Q
  exact (Nat.cast_le.mpr hb.1).trans hQ

/-- Exact finite FUNCTION identity, not merely a bound on its mass. -/
theorem reconstruct (f : ℕ → ℝ) (Q : ℝ) (hz : f 0 = 0)
    (hs : ∀ n, f n ≠ 0 → (n : ℝ) ≤ Q) (n : ℕ) :
    (∑ k ∈ indices Q, piece f k n) = f n := by
  by_cases hf : f n = 0
  · simp [piece, hf]
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    exact hf (by simpa [this] using hz)
  have hk := active_index_bound hn rfl (hs n hf)
  rw [Finset.sum_eq_single (Nat.log2 n)]
  · simp [piece, hn]
  · intro k hkm hne
    simp [piece, Ne.symm hne]
  · exact fun h => False.elim (h hk)

theorem piece_unit (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (k n : ℕ) :
    |piece f k n| ≤ 1 := by
  unfold piece
  split_ifs <;> simp_all

theorem piece_coprime (f : ℕ → ℝ) (N : ℕ)
    (hc : ∀ n, f n ≠ 0 → Nat.Coprime n N) (k n : ℕ)
    (h : piece f k n ≠ 0) : Nat.Coprime n N := hc n (piece_nonzero h).1

theorem length_one_le (k : ℕ) : 1 ≤ length k := by
  change (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
  exact_mod_cast (Nat.one_le_pow k 2 (by omega))

end ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors

namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

open Set Finset
open All16MarkedCommonFineSource PresievedRoughGateMeshReserve
open ActualInnerPerLabelGamma (gamma)
open SameWholeAssignmentPerLabel (attachedGamma)
open UniqueHalfOpenDyadicFactors

/-- The three coefficients in the original computed signed PP cell each
have their exact half-open dyadic decomposition. Every active block has
the unit bound, target coprimality and support required on its factor in
the Medium proposition. Its lower dyadic length is within the original
real endpoint, including the small beta on the third factor. -/
theorem whole_cell_computed_dyadic_factors {n N m r : ℕ} (hN : 1 < N)
    {η : ℚ} {ω βLevel : ℝ} {M : Set (ℝ × ℝ)}
    (key : Key n m r) (h : WholeCell η ω M key.1 key.2.1 key.2.2)
    (hω : ω ≤ cellZeta n η key.1) (A : ℝ) :
    let B := commonAlphabet N m
    let g := labelGroups n N m r η A key
    let licensed (f : ℕ → ℝ) (Z : ℝ) :=
      (∀ q, (∑ i ∈ indices Z, piece f i q) = f q) ∧
      (∀ i, 1 ≤ length i) ∧
      (∀ i q, |piece f i q| ≤ 1 ∧ (piece f i q ≠ 0 →
        q.Coprime N ∧ q ∈ Part3.factorCarrier (length i) ∧
          i ∈ indices Z ∧ length i ≤ Z))
    licensed (gamma B g.1) (labelEndpoint N m g.1) ∧
    licensed (gamma B g.2.1) (labelEndpoint N m g.2.1) ∧
    licensed (attachedGamma B g.2.2 N (cellCap n N η key.1) r
      ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel))
      ((N : ℝ) ^ βLevel * labelEndpoint N m g.2.2) := by
  intro B g licensed
  obtain ⟨hs₁, hs₂, hs₃⟩ := actual_computed_active_support hN (epsilon := βLevel) key h hω A
  obtain ⟨hc₁, hc₂, hc₃⟩ := whole_cell_computed_gamma_control
    hN (L := (N : ℝ) ^ βLevel) h hω A
  have hlic (f : ℕ → ℝ) (Z : ℝ)
      (hs : ∀ q, f q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ Z)
      (hc : ∀ q, |f q| ≤ 1 ∧ (f q ≠ 0 → q.Coprime N)) : licensed f Z := by
    refine ⟨reconstruct f Z (by_contra (fun hn => (Nat.lt_irrefl 0) (hs 0 hn).1))
      (fun q hq => (hs q hq).2), length_one_le, ?_⟩
    intro i q
    refine ⟨piece_unit f (fun q => (hc q).1) i q, ?_⟩
    intro hq
    obtain ⟨hn, hpos, hi⟩ := piece_nonzero hq
    have hZ := (hs q hn).2
    exact ⟨(hc q).2 hn, piece_support hq, active_index_bound hpos hi hZ, active_length_le hq hZ⟩
  exact ⟨hlic _ _ hs₁ hc₁, hlic _ _ hs₂ hc₂, hlic _ _ hs₃ hc₃⟩

end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

end
