import ImbalancedChen.F076V4Normalization

/-! F076.2: the literal common total level Q=N^lambda and the
normalized sum over the original finite marked labels. The same
label may carry the same product as another label; no deduplication
by modulus is made. Distinct prime slots within each label are
represented by its finite prime set, after paying repeated slots. -/
namespace ImbalancedChen.F076V4CommonLevel
open F076V4EulerBinding F076V4Normalization
open scoped BigOperators
noncomputable section

def residual (N B : ℕ) (lam : ℝ) : ℝ :=
  lam - Real.log (B:ℝ)/Real.log (N:ℝ)

theorem common_level_log (N B : ℕ) (lam : ℝ)
    (hN : 1<N) (hB : B ≠ 0) :
    Real.log ((N:ℝ)^lam/(B:ℝ)) =
      residual N B lam * Real.log (N:ℝ) := by
  have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hn : 0<(N:ℝ) := by linarith
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hB
  have hl := (Real.log_pos hNr).ne'
  unfold residual
  rw [Real.log_div (Real.rpow_pos_of_pos hn lam).ne' hb,
    Real.log_rpow hn, sub_mul, div_mul_cancel₀ _ hl]

/-- Original nonnegative marked sum, with common total Q and distinct
prime slots within each label. The finite index retains label weights
even if two different labels have identical selected prime products. -/
def theta {I : Type*} (N : ℕ) (lam : ℝ) (labels : Finset I)
    (S : I → Finset ℕ) (sigma : I → ℝ) : ℝ :=
  4*trueLi (N:ℝ) * ∑ i ∈ labels,
    sigma i * singularSeries (primeProduct (S i)*N) /
      ((Nat.totient (primeProduct (S i)):ℝ) *
        Real.log ((N:ℝ)^lam/(primeProduct (S i):ℝ)))

def markedMass {I : Type*} (N : ℕ) (lam : ℝ) (labels : Finset I)
    (S : I → Finset ℕ) (sigma : I → ℝ) : ℝ :=
  ∑ i ∈ labels, sigma i / residual N (primeProduct (S i)) lam *
    (∏ p ∈ S i, markedPrimeFactor N p)

theorem normalized_theta {I : Type*} (N : ℕ) (lam : ℝ) (labels : Finset I)
    (S : I → Finset ℕ) (sigma : I → ℝ) (hN : 1<N)
    (hL : ∀ i ∈ labels, 0<residual N (primeProduct (S i)) lam)
    (hp : ∀ i ∈ labels, ∀ p ∈ S i, Nat.Prime p)
    (ho : ∀ i ∈ labels, ∀ p ∈ S i, 2<p) :
    theta N lam labels S sigma / singularNormalization N =
      4*(trueLi (N:ℝ)*Real.log (N:ℝ)/(N:ℝ)) *
        markedMass N lam labels S sigma := by
  unfold theta markedMass
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [common_level_log N (primeProduct (S i)) lam hN
    (primeProduct_ne_zero (S i) (hp i hi))]
  exact normalized_marked_term N (S i) (sigma i)
    (residual N (primeProduct (S i)) lam) hN (hL i hi) (hp i hi) (ho i hi)

#print axioms common_level_log
#print axioms normalized_theta
end
end ImbalancedChen.F076V4CommonLevel
