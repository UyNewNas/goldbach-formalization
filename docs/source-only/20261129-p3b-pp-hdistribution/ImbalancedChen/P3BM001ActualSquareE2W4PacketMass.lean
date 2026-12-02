import ImbalancedChen.P3BM001ActualSquareE2W4Beta
import ImbalancedChen.P3BM001ActualSquareE2W4SmoothCoprime

/-!
F041: the actual coprime packet squared masses partition the actual beta
mass. This is the arithmetic step in the exceptional term of
`ana:spectral-polynomial`, following `ana:packet-coefficient`.
No spectral estimate or alternative coefficient is assumed.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- The literal sign, dyadic, and level-coprimality restriction of the
existing beta image. `negative = true` selects the negative first key. -/
def f041SignedDyadicBetaCarrier
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) (Y Z : ℝ) (negative : Bool) :
    Finset F041BetaKey :=
  (f041BetaImage a k S i y H p).filter (fun q =>
    q.1 ≠ 0 ∧ (if negative then q.1 < 0 else 0 < q.1) ∧
    Y ≤ (q.1.natAbs : ℝ) ∧ (q.1.natAbs : ℝ) < 2 * Y ∧
    Z ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) < 2 * Z ∧
    Nat.Coprime a.residue.natAbs q.2)

theorem f041SignedDyadicBetaCarrier_subset
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) (Y Z : ℝ) (negative : Bool) :
    f041SignedDyadicBetaCarrier a k S i y H p Y Z negative ⊆
      (f041BetaImage a k S i y H p).filter (fun q => q.1 ≠ 0) := by
  intro q hq
  exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩

/-- Only smooth positive divisors of actual nonzero beta keys can occur.
For nonzero `a.residue`, this prime-support condition is `ν ∣ |a|^∞`. -/
def f041CoprimePacketIndices (a : MediumAtom) (T : Finset F041BetaKey) : Finset ℕ :=
  (T.biUnion (fun q => q.1.natAbs.divisors)).filter
    (fun ν => ν.primeFactors ⊆ a.residue.natAbs.primeFactors)

/-- The quotient coprimality mask is retained; unrestricted divisor
fibres would overlap and would not partition the original squared mass. -/
def f041CoprimePacketFibre (a : MediumAtom) (T : Finset F041BetaKey) (ν : ℕ) :
    Finset F041BetaKey :=
  T.filter (fun q => ν ∣ q.1.natAbs ∧
    Nat.Coprime (q.1.natAbs / ν) a.residue.natAbs)

/-- Signed quotient keys retain the original sign as a label. Their
absolute first coordinate is the positive spectral packet index. -/
def f041CoprimePacketQuotientCarrier
    (a : MediumAtom) (T : Finset F041BetaKey) (ν : ℕ) : Finset F041BetaKey :=
  (f041CoprimePacketFibre a T ν).image (fun q => (q.1 / (ν : ℤ), q.2))

/-- The actual coefficient after the source's Fourier phases and coprime
packet phase. A negative original key retains its sign in beta; after
absorbing that sign into the residue, the spectral index is its absolute
value. The membership mask is the literal zero extension of the selected
actual carrier (in particular `f041SignedDyadicBetaCarrier`), retaining
the original sign, dyadic, and level restrictions. This definition does
not assert the external packet identity. -/
def f041ActualCoprimePacketBeta
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (T : Finset F041BetaKey) (ν : ℕ) (Y Z : ℝ) (k₂ k₃ : ℤ)
    (q : F041BetaKey) : ℂ :=
  if ((ν : ℤ) * q.1, q.2) ∈ T ∧ Nat.Coprime q.1.natAbs a.residue.natAbs then
    f041ActualBeta a k S i y p₁ t H p ((ν : ℤ) * q.1, q.2) *
      Complex.exp (((2 * Real.pi *
        ((k₂ : ℝ) * (ν : ℝ) * (q.1.natAbs : ℝ) / (4 * Y) +
          (k₃ : ℝ) * (q.2 : ℝ) / (4 * Z)) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * (-(q.1.natAbs : ℝ) / (q.2 : ℝ)) : ℝ) : ℂ) *
        Complex.I)
  else 0

private theorem f041PacketKey_reconstruct
    {a : MediumAtom} {T : Finset F041BetaKey} {ν : ℕ} {q : F041BetaKey}
    (hq : q ∈ f041CoprimePacketFibre a T ν) :
    ((ν : ℤ) * (q.1 / (ν : ℤ)), q.2) = q := by
  apply Prod.ext
  · exact Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (mem_filter.mp hq).2.1)
  · rfl

/-- The actual restricted packet coefficient is globally zero outside
its literal finite quotient carrier. Positivity holds for every packet
index drawn from a nonzero actual beta carrier. -/
theorem f041ActualCoprimePacketBeta_eq_zero_of_not_mem
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (T : Finset F041BetaKey) (ν : ℕ)
    (Y Z : ℝ) (k₂ k₃ : ℤ) (hν : 0 < ν) (q : F041BetaKey)
    (hq : q ∉ f041CoprimePacketQuotientCarrier a T ν) :
    f041ActualCoprimePacketBeta a k S i y p₁ t H p T ν Y Z k₂ k₃ q = 0 := by
  unfold f041ActualCoprimePacketBeta
  apply if_neg
  rintro ⟨hmem, hcop⟩
  apply hq
  apply mem_image.mpr
  refine ⟨((ν : ℤ) * q.1, q.2), ?_, ?_⟩
  · apply mem_filter.mpr
    refine ⟨hmem, ?_, ?_⟩
    · refine ⟨q.1.natAbs, ?_⟩
      simp [Int.natAbs_mul]
    · simpa [Int.natAbs_mul, Nat.mul_div_cancel_left q.1.natAbs hν] using hcop
  · apply Prod.ext
    · change (ν : ℤ) * q.1 / (ν : ℤ) = q.1
      rw [mul_comm (ν : ℤ) q.1,
        Int.mul_ediv_cancel q.1 (Int.natCast_ne_zero.mpr hν.ne')]
    · rfl

/-- Reindexing by the literal quotient and retaining the exact two unit
phases preserves the actual coprime fibre squared mass. -/
theorem f041ActualCoprimePacketBeta_mass_eq_fibre
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (T : Finset F041BetaKey) (ν : ℕ)
    (Y Z : ℝ) (k₂ k₃ : ℤ) :
    (∑ q ∈ f041CoprimePacketQuotientCarrier a T ν,
      ‖f041ActualCoprimePacketBeta a k S i y p₁ t H p T ν Y Z k₂ k₃ q‖ ^ 2) =
      ∑ q ∈ f041CoprimePacketFibre a T ν,
        ‖f041ActualBeta a k S i y p₁ t H p q‖ ^ 2 := by
  have hinj : Set.InjOn (fun q : F041BetaKey => (q.1 / (ν : ℤ), q.2))
      (f041CoprimePacketFibre a T ν) := by
    intro q hq r hr hqr
    calc
      q = ((ν : ℤ) * (q.1 / (ν : ℤ)), q.2) := (f041PacketKey_reconstruct hq).symm
      _ = ((ν : ℤ) * (r.1 / (ν : ℤ)), r.2) :=
        congrArg (fun w : F041BetaKey => ((ν : ℤ) * w.1, w.2)) hqr
      _ = r := f041PacketKey_reconstruct hr
  rw [f041CoprimePacketQuotientCarrier, sum_image hinj]
  apply sum_congr rfl
  intro q hq
  have hqdvd : ν ∣ q.1.natAbs := (mem_filter.mp hq).2.1
  have habs : (q.1 / (ν : ℤ)).natAbs = q.1.natAbs / ν := by
    simpa using Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hqdvd)
  have hcop : Nat.Coprime (q.1 / (ν : ℤ)).natAbs a.residue.natAbs := by
    rw [habs]
    exact (mem_filter.mp hq).2.2
  have hgate : ((ν : ℤ) * (q.1 / (ν : ℤ)), q.2) ∈ T ∧
      Nat.Coprime (q.1 / (ν : ℤ)).natAbs a.residue.natAbs := by
    refine ⟨?_, hcop⟩
    rw [f041PacketKey_reconstruct hq]
    exact (mem_filter.mp hq).1
  unfold f041ActualCoprimePacketBeta
  dsimp only
  rw [if_pos hgate]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [f041PacketKey_reconstruct hq]

/-- Exact partition of the existing actual beta squared mass. Applying
this to `f041SignedDyadicBetaCarrier` retains the manuscript restrictions.
All signs and all original beta-label multiplicities are preserved. -/
theorem f041ActualBeta_coprime_packet_mass_partition
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (T : Finset F041BetaKey)
    (ha : a.residue ≠ 0)
    (hT : T ⊆ (f041BetaImage a k S i y H p).filter (fun q => q.1 ≠ 0)) :
    (∑ ν ∈ f041CoprimePacketIndices a T,
      ∑ q ∈ f041CoprimePacketFibre a T ν,
        ‖f041ActualBeta a k S i y p₁ t H p q‖ ^ 2) =
      ∑ q ∈ T, ‖f041ActualBeta a k S i y p₁ t H p q‖ ^ 2 := by
  simp only [f041CoprimePacketFibre, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  have hq0 : q.1.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (mem_filter.mp (hT hq)).2
  obtain ⟨ν, hν, hνunique⟩ :=
    f041_existsUnique_smooth_coprime_divisor a.residue.natAbs q.1.natAbs
      (Int.natAbs_ne_zero.mpr ha) hq0
  have hνmem : ν ∈ f041CoprimePacketIndices a T := by
    exact mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨q, hq, Nat.mem_divisors.mpr ⟨hν.1, hq0⟩⟩, hν.2.1⟩
  calc
    _ = if ν ∣ q.1.natAbs ∧ Nat.Coprime (q.1.natAbs / ν) a.residue.natAbs
        then ‖f041ActualBeta a k S i y p₁ t H p q‖ ^ 2 else 0 := by
      apply sum_eq_single_of_mem ν hνmem
      intro μ hμ hμν
      apply if_neg
      intro hμq
      exact hμν (hνunique μ ⟨hμq.1, (mem_filter.mp hμ).2, hμq.2⟩)
    _ = _ := if_pos ⟨hν.1, hν.2.2⟩

/-- The literal actual packet coefficients, with quotient coprimality and
both source phases, have total squared mass equal to the original actual
beta squared mass. This supplies the mass in the second spectral term. -/
theorem f041ActualCoprimePacketBeta_total_mass
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (T : Finset F041BetaKey)
    (Y Z : ℝ) (k₂ k₃ : ℤ) (ha : a.residue ≠ 0)
    (hT : T ⊆ (f041BetaImage a k S i y H p).filter (fun q => q.1 ≠ 0)) :
    (∑ ν ∈ f041CoprimePacketIndices a T,
      ∑ q ∈ f041CoprimePacketQuotientCarrier a T ν,
        ‖f041ActualCoprimePacketBeta a k S i y p₁ t H p T ν Y Z k₂ k₃ q‖ ^ 2) =
      ∑ q ∈ T, ‖f041ActualBeta a k S i y p₁ t H p q‖ ^ 2 := by
  calc
    _ = ∑ ν ∈ f041CoprimePacketIndices a T,
        ∑ q ∈ f041CoprimePacketFibre a T ν,
          ‖f041ActualBeta a k S i y p₁ t H p q‖ ^ 2 := by
      apply sum_congr rfl
      intro ν _
      exact f041ActualCoprimePacketBeta_mass_eq_fibre
        a k S i y p₁ t H p T ν Y Z k₂ k₃
    _ = _ := f041ActualBeta_coprime_packet_mass_partition
      a k S i y p₁ t H p T ha hT

end
end ImbalancedChen.Part3.M001
