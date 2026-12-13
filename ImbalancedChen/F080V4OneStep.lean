import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Nat

/-! F080: finite W1 combinatorics, exact scale geometry, and signed
assembly. The three-factor switched mass and F045 actual product estimate
are inputs still to be bound; no continuous estimate is inferred here. -/
namespace ImbalancedChen.F080V4OneStep

/-- In an increasing band-prime list, removal of the two smaller primes
of a switched triple must leave no index below its second index.
This forces the first two positions. -/
theorem switched_first_two {a b : ℕ} (hab : a < b) :
    (∀ i : ℕ, i < b → i = a) ↔ a = 0 ∧ b = 1 := by
  constructor
  · intro h
    have ha : a = 0 := (h 0 (by omega)).symm
    have hb : b = 1 := by
      by_contra hb
      have h1 := h 1 (by omega)
      omega
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩ i hi
    omega

def switchedThirdIndices (k : ℕ) : Finset ℕ := Finset.Ico 2 k

theorem switched_count (k : ℕ) : (switchedThirdIndices k).card = k-2 := by
  simp [switchedThirdIndices, Nat.card_Ico]

/-- On the squarefree anchor-rough band, k is the number of band primes.
The first two slots are fixed and the third ranges over indices >=2. -/
theorem band_weight (k : ℕ) :
    (2 : ℤ)*(if k=0 then 1 else 0) ≤
      2 - (k : ℤ) + ((switchedThirdIndices k).card : ℤ) := by
  rw [switched_count]
  by_cases h : k = 0
  · subst k
    norm_num
  · rw [if_neg h]
    by_cases hk : 2 ≤ k
    · rw [Nat.cast_sub hk]
      omega
    · have hsub : k-2=0 := by omega
      rw [hsub]
      norm_num
      omega

/-- The actual W1 switched triple has positive exponents, a fixed
residual saving, and Buchstab argument strictly above one. -/
theorem switched_geometry {s s0 alpha u1 u2 u3 : ℝ}
    (hs : 2 ≤ s) (hs0 : s<s0) (h5 : s0≤5) (ha : 2≤alpha)
    (h1 : 1/s0<u1) (h12 : u1<u2) (h23 : u2<u3) (h3 : u3<1/s) :
    1/5<u1 ∧ 0<u2 ∧ u3<1/2 ∧
      1/2<alpha-u1-u2-u3 ∧
      1<(alpha-u1-u2-u3)/u2 := by
  have hspos : 0<s := by linarith
  have hs0pos : 0<s0 := by linarith
  have hl : (1/5:ℝ)≤1/s0 := one_div_le_one_div_of_le hs0pos h5
  have hu : 1/s≤(1/2:ℝ) := one_div_le_one_div_of_le (by norm_num) hs
  have hu1 : 1/5<u1 := hl.trans_lt h1
  have hu2 : 0<u2 := by linarith
  have hu3 : u3<1/2 := h3.trans_le hu
  have hr : 1/2<alpha-u1-u2-u3 := by linarith
  exact ⟨hu1,hu2,hu3,hr,(lt_div_iff₀ hu2).2 (by linarith)⟩

theorem switched_argument_mono {alpha u1 u2 u3 : ℝ}
    (ha : 2≤alpha) (hu : 0<u2) :
    (2-u1-u2-u3)/u2 ≤ (alpha-u1-u2-u3)/u2 := by
  exact div_le_div_of_nonneg_right (by linarith) hu.le

/-- K times the original mass I/4, followed by the outer weight 1/2. -/
theorem cost_factor {K I theta : ℝ} :
    (K*(I/4*theta))/2 = (K*I/8)*theta := by ring

/-- W1's positive singleton term enters with a minus in the count bound.
Every input uses the same absolute parent scale; no normalization division. -/
theorem weighted_w1 {Phi anchor single switched A As H lowerGain K I theta eA eL eS eW : ℝ}
    (hw : 2*Phi ≤ 2*anchor-single+switched+eW)
    (ha : anchor ≤ (As-H)*theta+eA)
    (hl : lowerGain*theta-eL ≤ single)
    (hs : switched ≤ K*(I/4*theta)+eS) :
    Phi ≤ (A-(A-As+H-K*I/8+lowerGain/2))*theta +
      eA+(eL+eS+eW)/2 := by
  nlinarith only [hw,ha,hl,hs]

/-- A larger directed switched cost weakens, never strengthens, W1. -/
theorem cost_envelope {Kstar K Istar I theta : ℝ}
    (hK : 0≤K) (hKK : K≤Kstar) (hI : 0≤I) (hII : I≤Istar)
    (ht : 0≤theta) :
    K*I/8*theta ≤ Kstar*Istar/8*theta := by
  have h := mul_le_mul hKK hII hI (hK.trans hKK)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by norm_num)) ht

#print axioms switched_first_two
#print axioms band_weight
#print axioms switched_geometry
#print axioms weighted_w1
#print axioms cost_envelope
end ImbalancedChen.F080V4OneStep
