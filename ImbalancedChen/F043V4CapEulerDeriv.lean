import ImbalancedChen.F043V4CapWeightedDeriv

/-! F043.9.rev1: finite Euler expansion. Each pair stores a natural
coefficient and a derivative order; repeated indices are permitted.
The recurrence is the product rule for x*d/dx, not a new analytic input. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open scoped ContDiff

def capEuler (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x

def capEulerIter : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n+1, f => capEuler (capEulerIter n f)

def capJetTerm (f : ℝ → ℝ) (p : ℕ × ℕ) (x : ℝ) : ℝ :=
  (p.1 : ℝ) * x^p.2 * iteratedDeriv p.2 f x

def capJetSum (f : ℝ → ℝ) (L : List (ℕ × ℕ)) (x : ℝ) : ℝ :=
  (L.map (fun p => capJetTerm f p x)).sum

def capJetStep (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(p.1*p.2,p.2),(p.1,p.2+1)]

def capEulerTerms : ℕ → List (ℕ × ℕ)
  | 0 => [(1,0)]
  | n+1 => (capEulerTerms n).flatMap capJetStep

theorem capJetTerm_differentiable (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (p : ℕ × ℕ) : Differentiable ℝ (capJetTerm f p) := by
  have hder : Differentiable ℝ (iteratedDeriv p.2 f) :=
    ContDiff.differentiable_iteratedDeriv' p.2 (by
      simpa only [Nat.cast_add, Nat.cast_one] using (contDiff_infty.mp hf) (p.2+1))
  intro x
  unfold capJetTerm
  exact (((hasDerivAt_id x).fun_pow p.2).const_mul (p.1:ℝ)).differentiableAt.mul (hder x)

theorem capEuler_jetTerm (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (p : ℕ × ℕ) (x : ℝ) :
    capEuler (capJetTerm f p) x = capJetSum f (capJetStep p) x := by
  obtain ⟨c,l⟩ := p
  have hpow : HasDerivAt (fun y : ℝ => y^l) ((l:ℝ)*x^(l-1)) x :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id x).fun_pow l
  have hder : HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l+1) f x) x := by
    rw [iteratedDeriv_succ]
    have hdiff : Differentiable ℝ (iteratedDeriv l f) :=
      ContDiff.differentiable_iteratedDeriv' l (by
        simpa only [Nat.cast_add, Nat.cast_one] using (contDiff_infty.mp hf) (l+1))
    exact (hdiff x).hasDerivAt
  have hjet := ((hpow.const_mul (c:ℝ)).mul hder).deriv
  change x * deriv ((fun y => (c:ℝ)*y^l) * iteratedDeriv l f) x = _
  rw [hjet]
  cases l with
  | zero => simp [capJetStep,capJetSum,capJetTerm]; ring
  | succ l =>
    simp only [capJetStep,capJetSum,capJetTerm,Prod.fst,Prod.snd,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel, pow_succ]
    ring

theorem capJetSum_hasDerivAt (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (L : List (ℕ × ℕ)) (x : ℝ) :
    HasDerivAt (capJetSum f L)
      (L.map (fun p => deriv (capJetTerm f p) x)).sum x := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x
    exact hasDerivAt_const x 0
  | cons p L ih =>
    change HasDerivAt (capJetTerm f p + capJetSum f L)
      (deriv (capJetTerm f p) x + (L.map (fun p => deriv (capJetTerm f p) x)).sum) x
    exact (capJetTerm_differentiable f hf p x).hasDerivAt.add ih

theorem capEuler_jetSum (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (L : List (ℕ × ℕ)) (x : ℝ) :
    capEuler (capJetSum f L) x = capJetSum f (L.flatMap capJetStep) x := by
  unfold capEuler
  rw [(capJetSum_hasDerivAt f hf L x).deriv]
  induction L with
  | nil => simp [capJetSum]
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,
      capJetSum,List.map_append,List.sum_append] at *
    rw [mul_add,ih]
    exact congrArg (fun z => z + ((L.flatMap capJetStep).map
      (fun p => capJetTerm f p x)).sum) (capEuler_jetTerm f hf p x)

theorem capEulerIter_eq_jetSum (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    capEulerIter n f = capJetSum f (capEulerTerms n) := by
  induction n with
  | zero => funext x; simp [capEulerIter,capEulerTerms,capJetSum,capJetTerm]
  | succ n ih =>
    funext x
    simp only [capEulerIter,capEulerTerms,ih]
    exact capEuler_jetSum f hf _ x

theorem capEulerTerms_order (n : ℕ) :
    ∀ p ∈ capEulerTerms n, p.2 ≤ n := by
  induction n with
  | zero => intro p hp; simp [capEulerTerms] at hp; subst p; simp
  | succ n ih =>
    intro p hp
    simp only [capEulerTerms,List.mem_flatMap] at hp
    obtain ⟨q,hq,hpq⟩ := hp
    have h := ih q hq
    simp only [capJetStep,List.mem_cons,List.not_mem_nil,or_false] at hpq
    rcases hpq with rfl|rfl <;> simp only [Prod.snd] <;> omega

/-- Bound the finite natural-coefficient expansion by one constant at
the largest occurring derivative order. -/
theorem capJetSum_weighted_bound (n : ℕ) (L : List (ℕ × ℕ))
    (hL : ∀ p ∈ L, p.2≤n) :
    ∃ C : ℝ, 0≤C ∧ ∀ R Δ x : ℝ, 0<R → 0<Δ → Δ≤1/2 →
      |capJetSum (capSmoothCut R (R*Δ)) L x| ≤ C/Δ^n := by
  induction L with
  | nil =>
    refine ⟨0,le_rfl,?_⟩
    intro R Δ x hR hΔ hhi
    simp [capJetSum]
  | cons p L ih =>
    have hp : p.2≤n := hL p (by simp)
    obtain ⟨D,hD,hD'⟩ := capSmoothCut_weightedDeriv_bound p.2
    obtain ⟨E,hE,hE'⟩ := ih (fun q hq => hL q (by simp [hq]))
    refine ⟨(p.1:ℝ)*D+E,by positivity,?_⟩
    intro R Δ x hR hΔ hhi
    have hpow : Δ^n ≤ Δ^p.2 := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hp
      rw [hd,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hΔ.le _) (pow_le_one₀ hΔ.le (by linarith))
    have hterm : |capJetTerm (capSmoothCut R (R*Δ)) p x| ≤ (p.1:ℝ)*D/Δ^n := by
      unfold capJetTerm
      rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (p.1:ℝ)*(D/Δ^p.2) :=
          mul_le_mul_of_nonneg_left (hD' R Δ x hR hΔ hhi) (Nat.cast_nonneg _)
        _ = (p.1:ℝ)*D/Δ^p.2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hΔ _) hpow
    change |capJetTerm (capSmoothCut R (R*Δ)) p x +
      capJetSum (capSmoothCut R (R*Δ)) L x| ≤ _
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (p.1:ℝ)*D/Δ^n + E/Δ^n := add_le_add hterm (hE' R Δ x hR hΔ hhi)
      _ = _ := by ring

theorem capSmoothCut_euler_bound (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ R Δ x : ℝ, 0<R → 0<Δ → Δ≤1/2 →
      |capEulerIter n (capSmoothCut R (R*Δ)) x| ≤ C/Δ^n := by
  obtain ⟨C,hC,h⟩ := capJetSum_weighted_bound n (capEulerTerms n) (capEulerTerms_order n)
  refine ⟨C,hC,?_⟩
  intro R Δ x hR hΔ hhi
  rw [capEulerIter_eq_jetSum _ (capSmoothCut_contDiff R (R*Δ))]
  exact h R Δ x hR hΔ hhi

#print axioms capJetTerm_differentiable
#print axioms capEuler_jetTerm
#print axioms capJetSum_hasDerivAt
#print axioms capEuler_jetSum
#print axioms capEulerIter_eq_jetSum
#print axioms capEulerTerms_order
#print axioms capJetSum_weighted_bound
#print axioms capSmoothCut_euler_bound
end
end ImbalancedChen.Part3.F043V4
