import Init

namespace ImbalancedChen.Part3

/-- The same common-denominator Bezout relation supplies both inverses
modulo q and the pair's reciprocal phase numerator. Here B*x = B'*y = L
and q*t = 1+L*j. The chosen inverses are -x*j and -y*j. -/
theorem reciprocal_pair_common_denominator_int
    (q L t j B B' x y A : Int)
    (ht : q*t = 1+L*j)
    (hx : B*x = L) (hy : B'*y = L) :
    B * (-(x*j)) = 1-q*t ∧
    B' * (-(y*j)) = 1-q*t ∧
    A * (-(x*j) - -(y*j)) = -(A*(x-y)*j) ∧
    L * (-(A*(x-y)*j)) = A*(x-y) - q*(A*(x-y)*t) := by
  have hj : 1-q*t = -(L*j) := by
    rw [ht]
    omega
  have h1 : B * (-(x*j)) = 1-q*t := by
    rw [hj, Int.mul_neg, ← Int.mul_assoc, hx]
  have h2 : B' * (-(y*j)) = 1-q*t := by
    rw [hj, Int.mul_neg, ← Int.mul_assoc, hy]
  have h3 : A * (-(x*j) - -(y*j)) = -(A*(x-y)*j) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_assoc]
    omega
  have h4 : L * (-(A*(x-y)*j)) = A*(x-y) - q*(A*(x-y)*t) := by
    let C := A*(x-y)
    change L * (-(C*j)) = C - q*(C*t)
    have hL : -(L*j) = 1-q*t := hj.symm
    calc
      _ = C * (-(L*j)) := by
        simp only [Int.mul_neg, Int.mul_assoc, Int.mul_comm]
      _ = C * (1-q*t) := by rw [hL]
      _ = C - q*(C*t) := by
        rw [Int.mul_sub, Int.mul_one]
        simp only [Int.mul_assoc, Int.mul_comm]
  exact ⟨h1,h2,h3,h4⟩

end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_common_denominator_int
