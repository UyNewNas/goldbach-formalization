import ImbalancedChen.F043V4MediumGammaOwners
import ImbalancedChen.P4BOriginalMediumComplementCoefficient

/-!
F043.11.rev1 / F043.6.roles. SOURCE CANDIDATE.
The existing HB head and complement suppliers are rank-parametric.
Instantiate them on the same ordered occurrence fibre, including each
individual real Mobius cutoff and Mellin frequency. The modulus side
uses the exact ALL16 computed labelGroups and attachedGamma.
The actual all-group atlas binding and uniform auxiliary SW are not
claimed by this local fibre receiver.
-/
namespace ImbalancedChen.P5Z.F043V4ActualHBMediumFibre
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open Part3 (MediumAtom factorCarrier MediumAdmissible)
open HBRightClosedDyadicRoles (Block Owns)
open ActualHBDyadicProductWindow (lower lower_pos owns_bounds)
open OrderedFactorTupleRectangleReindex (blockIntegers mem_blockIntegers)
open ActualRoughHeathBrownWords (Role)
open ActualHBPostModulusLogCutoff (completeProduct hbSlots)
open ActualAllRankOccurrenceFourierBridge (occurrenceMode)
open P4BUpperPairOrderedRowGeometry (blockScales)
open P4BOriginalHighRankComplementBlocks (fibre)
open P4BOriginalMediumHBHead (alpha alpha_one alpha_rough scalar)
open P4BOriginalMediumComplementCoefficient (beta otherWords other_mem beta_norm separated)
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment ActualInnerPerLabelGamma SameWholeAssignmentPerLabel
open F043V4MediumGammaOwners F043V4WholeCellBetaCapacity U1011OriginalFifteenMediumNumericGates

/-- All occurrence indices and the three actual modulus owner keys
are fixed before reading a summand. The selected head interval and the
complement interval are literal right-closed blocks. -/
def atom {t n N m r : ℕ} (eta : ℚ) (rho B A : ℝ)
    (k : Key n m r) (bs : Fin t → Block) (i : Fin t) (C : Block)
    (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ)
    (D E G : Block) : MediumAtom :=
  let out := labelGroups n N m r eta A k
  { U := lower (bs i)
    V := lower C
    Q1 := lower D
    Q2 := lower E
    Q3 := lower G
    residue := (N:ℤ)
    intervalLo := lower (bs i)
    intervalHi := 2*(lower (bs i):ℝ)
    alpha := alpha (bs i) Z (ys i) (rs i) (xi i)
    beta := beta bs i C Z ys rs xi
    gamma1 := ownerCut (support (commonAlphabet N m) out.1)
      (gamma (commonAlphabet N m) out.1) D
    gamma2 := ownerCut (support (commonAlphabet N m) out.2.1)
      (gamma (commonAlphabet N m) out.2.1) E
    gamma3 := ownerCut (attachedSupport (commonAlphabet N m) out.2.2 N
      (cellCap n N eta k.1) ((N:ℝ)^rho))
      (attachedGamma (commonAlphabet N m) out.2.2 N
        (cellCap n N eta k.1) r ((N:ℝ)^rho) B) G }

theorem beta_zero_outside_block {t : ℕ} (bs : Fin t → Block) (i : Fin t)
    (C : Block) (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
    (xi : Fin t → ℝ) {m : ℕ} (hm : m ∉ blockIntegers C) :
    beta bs i C Z ys rs xi m = 0 := by
  unfold beta
  apply Finset.sum_eq_zero
  intro y hy
  exact (hm ((Finset.mem_filter.mp hy).2 ▸ other_mem (Finset.mem_filter.mp hy).1)).elim

theorem block_subset_factorCarrier (C : Block) :
    blockIntegers C ⊆ factorCarrier (lower C:ℝ) := by
  intro n hn
  obtain ⟨hl,hu⟩ := owns_bounds ((mem_blockIntegers C n).mp hn)
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by exact_mod_cast hl),
    Nat.le_floor (by exact_mod_cast hu)⟩

/-- Medium head cannot be a unit block. Its precise carrier is the
original right-closed HB block, including the upper integer endpoint. -/
theorem head_carrier {t n N m r : ℕ} (eta : ℚ) (rho B A : ℝ)
    (k : Key n m r) (bs : Fin t → Block) (i : Fin t) (C : Block)
    (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ)
    (D E G : Block) (hu : 1 < lower (bs i)) :
    (atom (N := N) eta rho B A k bs i C Z ys rs xi D E G).alphaCarrier =
      blockIntegers (bs i) := by
  cases hb : bs i with
  | unit => simp [hb,lower] at hu
  | dyadic j =>
    ext p
    simp only [atom,MediumAtom.alphaCarrier,hb,Finset.mem_filter,Finset.mem_Icc,
      mem_blockIntegers,Owns,lower,Nat.ceil_natCast]
    have hfloor : Nat.floor (2*((2^j:ℕ):ℝ)) = 2^(j+1) := by
      rw [show 2*((2^j:ℕ):ℝ) = ((2^(j+1):ℕ):ℝ) by push_cast; ring]
      simp
    rw [hfloor]
    constructor
    · rintro ⟨⟨_,hh⟩,hl,_⟩
      exact ⟨by exact_mod_cast hl,hh⟩
    · rintro ⟨hl,hh⟩
      refine ⟨⟨hl.le,hh⟩,by exact_mod_cast hl,?_⟩
      exact_mod_cast (show p ≤ 2*2^j by simpa only [pow_succ,mul_comm] using hh)

def residueTest (N q v : ℕ) : ℂ :=
  (if ((v:ℤ) % (q:ℤ) = (N:ℤ) % (q:ℤ)) then 1 else 0) -
    (if Nat.Coprime v q then 1 else 0)/(q.totient:ℂ)

/-- Original ordered HB occurrence fibre, without dividing out its
permutations, becomes the same MediumAtom discrepancy. The only
scalar is the product of original logarithm normalizers. -/
theorem actual_fibre_eq_medium_discrepancy {t n N m r : ℕ}
    (eta : ℚ) (rho B A : ℝ) (k : Key n m r)
    (bs : Fin t → Block) (i : Fin t) (C : Block) (Z : ℝ)
    (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ)
    (D E G : Block) (hu : 1 < lower (bs i)) (q : ℕ) :
    (∑ y ∈ fibre bs i C,
      hbSlots Z ys rs y * occurrenceMode (blockScales bs) y xi *
        residueTest N q (completeProduct y)) =
      ((∏ j, scalar (bs j) (rs j):ℝ):ℂ) *
        (atom (N := N) eta rho B A k bs i C Z ys rs xi D E G).discrepancy q := by
  rw [separated bs i C Z ys rs xi (residueTest N q)]
  apply congrArg (fun z : ℂ => ((∏ j, scalar (bs j) (rs j):ℝ):ℂ)*z)
  unfold MediumAtom.discrepancy
  rw [head_carrier (N := N) eta rho B A k bs i C Z ys rs xi D E G hu]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_subset (block_subset_factorCarrier C)
  intro b hb hnot
  have hz := beta_zero_outside_block bs i C Z ys rs xi hnot
  simp [atom,hz]

/-- Actual normalized head, roughness and complement divisor bound.
The only analytic input here is the chart's original rough threshold
comparison, not a new SW estimate. -/
theorem actual_HB_coefficient_bounds {t n N m r : ℕ}
    (eta : ℚ) (rho B A : ℝ) (k : Key n m r)
    (bs : Fin t → Block) (i : Fin t) (C : Block) (Z : ℝ)
    (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ)
    (D E G : Block)
    (hrough : let x := (lower (bs i):ℝ)*(lower C:ℝ)
      x^(1/(Real.log (Real.log x))^3) ≤ Z) :
    let d := atom (N := N) eta rho B A k bs i C Z ys rs xi D E G
    (∀ a ∈ d.alphaCarrier, ‖d.alpha a‖ ≤ 1) ∧
    (∀ a ∈ d.alphaCarrier, d.alpha a ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ a →
      d.scale^(1/(Real.log (Real.log d.scale))^3) < (p:ℝ)) ∧
    (∀ b ∈ d.betaCarrier, ‖d.beta b‖ ≤ (b.divisors.card:ℝ)^t) := by
  refine ⟨fun a _ => alpha_one _ _ _ _ _ a, ?_, ?_⟩
  · intro a ha hn p hp hd
    exact hrough.trans_lt (alpha_rough hn p hp hd)
  · intro b hb
    have hb' : lower C ≤ b := by
      simpa only [atom,MediumAtom.betaCarrier,Nat.ceil_natCast] using
        (Finset.mem_Icc.mp hb).1
    exact beta_norm bs i C Z ys rs xi ((lower_pos C).trans_le hb')

/-- All literal numeric and coefficient gates of MediumAdmissible.
The original chart must still provide the scale window, actual first
medium U and common rough threshold. This theorem does not supply SW
or the missing signed estimate. -/
theorem actual_fibre_mediumAdmissible {t n N m r : ℕ}
    (hN : 1 < N) {eta : ℚ} {rho B : ℝ} {M : Set (ℝ × ℝ)}
    {k : Key n m r} (hk : k ∈ certifiedKeys n m r eta rho M)
    (hB : 0 ≤ B) (A : ℝ)
    (bs : Fin t → Block) (i : Fin t) (C : Block) (Z : ℝ)
    (ys : Fin t → ℝ) (rs : Fin t → Role) (xi : Fin t → ℝ)
    (D E G : Block) (s kappa c0 : ℝ)
    (hscale : Real.exp (Real.exp 1) < (lower (bs i):ℝ)*(lower C:ℝ))
    (hreslo : c0*((lower (bs i):ℝ)*(lower C:ℝ)) ≤ N)
    (hreshi : (N:ℝ) ≤ ((lower (bs i):ℝ)*(lower C:ℝ))^(1+kappa))
    (hrough : let x := (lower (bs i):ℝ)*(lower C:ℝ)
      x^(1/(Real.log (Real.log x))^3) ≤ Z)
    (hgate : let abc := cellFactors n N m r eta A k
      NumericGates N ((lower (bs i):ℝ)*(lower C:ℝ)) (lower (bs i):ℝ)
        abc.1 abc.2.1 (B*abc.2.2) s)
    (hD : ∃ q, (atom (N := N) eta rho B A k bs i C Z ys rs xi D E G).gamma1 q ≠ 0)
    (hE : ∃ q, (atom (N := N) eta rho B A k bs i C Z ys rs xi D E G).gamma2 q ≠ 0)
    (hG : ∃ q, (atom (N := N) eta rho B A k bs i C Z ys rs xi D E G).gamma3 q ≠ 0) :
    MediumAdmissible t s kappa c0
      (atom (N := N) eta rho B A k bs i C Z ys rs xi D E G) := by
  obtain ⟨hg,h1,h2,h3⟩ :=
    computed_owner_triple_numeric hN hk hB A
      ((lower (bs i):ℝ)*(lower C:ℝ)) (lower (bs i):ℝ) s
      (Nat.cast_nonneg _) D E G hgate hD hE hG
  obtain ⟨ha,hr,hb⟩ :=
    actual_HB_coefficient_bounds (N := N) eta rho B A k bs i C Z ys rs xi D E G hrough
  have hlen (b : Block) : (1:ℝ) ≤ lower b := by
    exact_mod_cast lower_pos b
  rcases hg with ⟨g1,g2,g3,g4⟩
  refine ⟨hlen _,hlen _,hlen _,hlen _,hlen _,hscale,?_,?_,g1,g2,?_,?_,
    ha,hr,hb,?_,?_,?_⟩
  · simpa only [atom,MediumAtom.scale,Int.natAbs_natCast] using hreslo
  · simpa only [atom,MediumAtom.scale,Int.natAbs_natCast] using hreshi
  · simpa only [atom,MediumAtom.scale,Int.natAbs_natCast] using g3
  · simpa only [atom,MediumAtom.scale,
      show 1+2*(7/32:ℝ)=23/16 by norm_num,
      show 5-2*(7/32:ℝ)=73/16 by norm_num,
      show 2+2*(7/32:ℝ)=39/16 by norm_num] using g4
  · intro q _
    simpa only [atom,Int.natAbs_natCast] using h1 q
  · intro q _
    simpa only [atom,Int.natAbs_natCast] using h2 q
  · intro q _
    simpa only [atom,Int.natAbs_natCast] using h3 q

#print axioms actual_fibre_mediumAdmissible
#print axioms beta_zero_outside_block
#print axioms block_subset_factorCarrier
#print axioms head_carrier
#print axioms actual_fibre_eq_medium_discrepancy
#print axioms actual_HB_coefficient_bounds
end
end ImbalancedChen.P5Z.F043V4ActualHBMediumFibre
