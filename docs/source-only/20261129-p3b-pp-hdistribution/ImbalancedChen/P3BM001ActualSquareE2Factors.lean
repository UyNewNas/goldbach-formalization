import ImbalancedChen.P3BM001ActualSquareE2Rectangles

/-! F041, ana:E3-bare-reduction: expand both actual Lambda factors without
losing either product interval or identifying their factorizations of d. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open private reciprocalAt from ImbalancedChen.Part3E3FixedDTransport
open private actualE3Coefficient from ImbalancedChen.P3BM001ActualSquareE2

private def f041Z (a : MediumAtom) : ℝ :=
  a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
private def f041Y (a : MediumAtom) : ℝ :=
  a.scale ^ (1 / Real.log (Real.log a.scale))
private def f041SmoothPairs (a : MediumAtom) : Finset (ℕ × ℕ) :=
  actualSmoothSupport (f041Z a) (f041Y a) a.Q2 ×ˢ
  actualSmoothSupport (f041Z a) (f041Y a) a.Q3
private def f041RoughPairs (a : MediumAtom) : Finset (ℕ × ℕ) :=
  actualRoughSupport (f041Z a) a.Q2 ×ˢ actualRoughSupport (f041Z a) a.Q3

private def f041Weight (a : MediumAtom) (d : ℕ) (I : Finset ℕ)
    (p z : ℕ × ℕ) : ℂ :=
  if p.1*p.2 = d ∧ z.1*z.2 ∈ I ∧
      z.1*p.1 ∈ factorCarrier a.Q2 ∧ z.2*p.2 ∈ factorCarrier a.Q3 then
    a.gamma2 (z.1*p.1) * a.gamma3 (z.2*p.2)
  else 0

private theorem f041_sum_lambda (a : MediumAtom) (d : ℕ)
    (I : Finset ℕ) (g : ℕ → ℂ) :
    (∑ w ∈ I, actualDispersionLambda a d w * g w) =
      ∑ p ∈ f041SmoothPairs a, ∑ z ∈ f041RoughPairs a,
        f041Weight a d I p z * g (z.1*z.2) := by
  let z := f041Z a
  let y := f041Y a
  have hs (Q : ℝ) : ∀ n ∈ actualSmoothSupport z y Q, 0 < n := by
    intro n hn
    exact (mem_Icc.mp (mem_filter.mp hn).1).1
  have hr (Q : ℝ) : ∀ n ∈ actualRoughSupport z Q, 0 < n := by
    intro n hn
    exact (mem_Icc.mp (mem_filter.mp hn).1).1
  have h := literalLambda_sum_reindex a {d} I
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)
    (hs _) (hs _) (hr _) (hr _) (fun _ w => g w)
  simp only [sum_singleton, mem_singleton] at h
  change (∑ w ∈ I, actualDispersionLambda a d w * g w) = _ at h
  rw [h]
  unfold f041SmoothPairs f041RoughPairs f041Weight
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro z _
  split_ifs <;> simp_all

private theorem f041_sum_star_lambda (a : MediumAtom) (d : ℕ)
    (I : Finset ℕ) (g : ℕ → ℂ) :
    (∑ w ∈ I, star (actualDispersionLambda a d w) * g w) =
      ∑ p ∈ f041SmoothPairs a, ∑ z ∈ f041RoughPairs a,
        star (f041Weight a d I p z) * g (z.1*z.2) := by
  have h := congrArg star (f041_sum_lambda a d I (fun w => star (g w)))
  simpa only [star_sum, star_mul, star_star, mul_comm] using h

/-- The actual signed-spacing kernel with only the two Lambda factors removed.
Every remaining factor and all original support conditions are retained. -/
private def f041Core (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y v : E2GridIndex → ℕ) : ℂ :=
  let lo := actualSquareE3CellLo a k i
  let n₁ := v (.inl 3)
  let r := v (.inl 1)
  let s := v (.inl 2)
  let h : ℤ := -(⌊H⌋₊:ℤ) + (v (.inr ()):ℤ)
  let F := ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊
  ∑ n₂ ∈ a.alphaCarrier, ∑ f ∈ (Icc (-(F:ℤ)) (F:ℤ)).erase 0,
    let qf := ((n₁:ℤ)-n₂).natAbs/(d*f.natAbs)
    if qf ∈ Icc (lo (.inl 0)) (y (.inl 0)) ∧
        ((qf*d:ℕ):ℤ)*f = (n₁:ℤ)-n₂ ∧
        E3Finite.cleanGate d a.residue H (a.U/(Real.log a.scale)^sep) qf r s n₁ n₂ h then
      if n₁ ∈ a.alphaCarrier then
        (a.alpha n₁ * star (a.alpha n₂) / ((qf*r*s:ℕ):ℂ)) *
          reciprocalAt (n₁*s) (n₂*r) (a.residue*h*f)
      else 0
    else 0

private theorem f041_factorized_two (a : MediumAtom) (d : ℕ)
    (I J : Finset ℕ) (g : ℕ → ℕ → ℂ) :
    (∑ s ∈ J, ∑ r ∈ I,
      actualDispersionLambda a d r * star (actualDispersionLambda a d s) * g r s) =
      ∑ p₂ ∈ f041SmoothPairs a, ∑ z₂ ∈ f041RoughPairs a,
        ∑ p₁ ∈ f041SmoothPairs a, ∑ z₁ ∈ f041RoughPairs a,
          f041Weight a d I p₁ z₁ * star (f041Weight a d J p₂ z₂) *
            g (z₁.1*z₁.2) (z₂.1*z₂.2) := by
  calc
    _ = ∑ s ∈ J, star (actualDispersionLambda a d s) *
          ∑ r ∈ I, actualDispersionLambda a d r * g r s := by
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ = ∑ p₂ ∈ f041SmoothPairs a, ∑ z₂ ∈ f041RoughPairs a,
          star (f041Weight a d J p₂ z₂) *
            ∑ r ∈ I, actualDispersionLambda a d r * g r (z₂.1*z₂.2) :=
      f041_sum_star_lambda a d J _
    _ = _ := by
      apply sum_congr rfl
      intro p₂ _
      apply sum_congr rfl
      intro z₂ _
      rw [f041_sum_lambda a d I, mul_sum]
      apply sum_congr rfl
      intro p₁ _
      rw [mul_sum]
      apply sum_congr rfl
      intro z₁ _
      ring

private theorem f041_sum_rectangle_coord
    (lo hi : E2GridIndex → ℕ) (t : E2GridIndex) (g : (E2GridIndex → ℕ) → ℂ) :
    (∑ x ∈ RectangularAbel.rectangle lo hi, g x) =
      ∑ v ∈ RectangularAbel.rectangle lo
          (Function.update hi t (lo t)),
        ∑ q ∈ Icc (lo t) (hi t),
          g (Function.update v t q) := by
  rw [← sum_product (f := fun p : (E2GridIndex → ℕ) × ℕ =>
    g (Function.update p.1 t p.2))]
  refine sum_bij' (fun x _ => (Function.update x t (lo t), x t))
    (fun p _ => Function.update p.1 t p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := RectangularAbel.mem_rectangle.mp hx
    refine mem_product.mpr ⟨RectangularAbel.mem_rectangle.mpr ⟨?_,?_⟩,
      mem_Icc.mpr ⟨hx'.1 t,hx'.2 t⟩⟩
    · intro z
      by_cases hz : z = t
      · subst z
        simp
      · simpa [Function.update,hz] using hx'.1 z
    · intro z
      by_cases hz : z = t
      · subst z
        simp
      · simpa [Function.update,hz] using hx'.2 z
  · intro p hp
    obtain ⟨hv,hq⟩ := mem_product.mp hp
    have hv' := RectangularAbel.mem_rectangle.mp hv
    have hq' := mem_Icc.mp hq
    apply RectangularAbel.mem_rectangle.mpr
    constructor <;> intro z <;> by_cases hz : z = t
    · subst z
      simpa using hq'.1
    · simpa [Function.update,hz] using hv'.1 z
    · subst z
      simpa using hq'.2
    · simpa [Function.update,hz] using hv'.2 z
  · intro x _
    funext z
    by_cases hz : z = t
    · subst z
      simp
    · simp [Function.update,hz]
  · intro p hp
    have hv' := RectangularAbel.mem_rectangle.mp (mem_product.mp hp).1
    have hfixed : p.1 t = lo t :=
      le_antisymm (by simpa using hv'.2 t) (hv'.1 t)
    apply Prod.ext
    · funext z
      by_cases hz : z = t
      · subst z
        simp [hfixed]
      · simp [Function.update,hz]
    · simp
  · intro x _
    congr 1
    funext z
    by_cases hz : z = t
    · subst z
      simp
    · simp [Function.update,hz]

/-- F041: exact independent expansion of both literal Lambda copies in
the original anchored bare prefix, after signed-spacing substitution.
The two product memberships are the original w endpoints, not new
one-variable coefficient bounds. -/
theorem actualSquareE3_prefix_eq_independentLambdaFactors
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    {j k d : ℕ} (hd : d ∈ dyadicCarrier j)
    (sep : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (hy : y ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i)
      (actualSquareE3CellHi a k (actualSquareE2Cutoff a j k) i)) :
    let H := actualSquareE2Cutoff a j k
    let T := a.U/(Real.log a.scale)^sep
    let lo := actualSquareE3CellLo a k i
    let t : E2GridIndex := .inl 0
    let t₁ : E2GridIndex := .inl 1
    let t₂ : E2GridIndex := .inl 2
    let y₀ := Function.update y t (lo t)
    let I := Icc (lo t₁) (y t₁)
    let J := Icc (lo t₂) (y t₂)
    (∑ x ∈ RectangularAbel.rectangle lo y,
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
        (actualSquareE3BoxCoefficient a d) x) =
    ∑ v ∈ RectangularAbel.rectangle lo
        (Function.update (Function.update y₀ t₁ (lo t₁)) t₂ (lo t₂)),
      ∑ p₂ ∈ f041SmoothPairs a, ∑ z₂ ∈ f041RoughPairs a,
        ∑ p₁ ∈ f041SmoothPairs a, ∑ z₁ ∈ f041RoughPairs a,
          f041Weight a d I p₁ z₁ * star (f041Weight a d J p₂ z₂) *
            f041Core a d k sep H i y
              (Function.update (Function.update v t₂ (z₂.1*z₂.2)) t₁ (z₁.1*z₁.2)) := by
  dsimp only
  rw [actualSquareE3_prefix_eq_signedSpacing hAdm hd sep i y hy]
  let H := actualSquareE2Cutoff a j k
  let lo := actualSquareE3CellLo a k i
  let t : E2GridIndex := .inl 0
  let t₁ : E2GridIndex := .inl 1
  let t₂ : E2GridIndex := .inl 2
  let y₀ := Function.update y t (lo t)
  let F := ⌊2*a.U/(actualSquareE3CellQScale a i*(d:ℝ))⌋₊
  have hpoint (v : E2GridIndex → ℕ) :
      (∑ n₂ ∈ a.alphaCarrier, ∑ f ∈ (Icc (-(F:ℤ)) (F:ℤ)).erase 0,
        let qf := ((v (.inl 3):ℤ)-n₂).natAbs/(d*f.natAbs)
        if qf ∈ Icc (lo t) (y t) ∧ ((qf*d:ℕ):ℤ)*f = (v (.inl 3):ℤ)-n₂ ∧
            E3Finite.cleanGate d a.residue H (a.U/(Real.log a.scale)^sep)
              qf (v t₁) (v t₂) (v (.inl 3)) n₂ (-(⌊H⌋₊:ℤ)+(v (.inr ()):ℤ)) then
          (actualSquareE3BoxCoefficient a d (Function.update v t qf) n₂ /
            ((qf*v t₁*v t₂:ℕ):ℂ)) *
            reciprocalAt (v (.inl 3)*v t₂) (n₂*v t₁)
              (a.residue*(-(⌊H⌋₊:ℤ)+(v (.inr ()):ℤ))*f)
        else 0) =
      actualDispersionLambda a d (v t₁) * star (actualDispersionLambda a d (v t₂)) *
        f041Core a d k sep H i y v := by
    unfold f041Core
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro n₂ _
    rw [mul_sum]
    apply sum_congr rfl
    intro f _
    dsimp [t,t₁,t₂,lo,H,F]
    split_ifs <;>
      simp_all [actualSquareE3BoxCoefficient, actualE3Coefficient, Function.update, star_mul,
        div_eq_mul_inv]; ring
  have heq : (∑ v ∈ RectangularAbel.rectangle lo y₀, _) =
      ∑ v ∈ RectangularAbel.rectangle lo y₀,
        actualDispersionLambda a d (v t₁) * star (actualDispersionLambda a d (v t₂)) *
          f041Core a d k sep H i y v := sum_congr rfl (fun v _ => hpoint v)
  dsimp only
  rw [heq]
  rw [f041_sum_rectangle_coord lo y₀ t₁]
  rw [f041_sum_rectangle_coord lo (Function.update y₀ t₁ (lo t₁)) t₂]
  have h21 : t₂ ≠ t₁ := by decide
  simp only [Function.update_of_ne h21, Function.update_self]
  apply sum_congr rfl
  intro v _
  exact f041_factorized_two a d _ _
    (fun r s => f041Core a d k sep H i y (Function.update (Function.update v t₂ s) t₁ r))

/-- The two physical gamma coefficients depend on their own rough factor
once the smooth decomposition of d has been fixed. No product cutoff is
absorbed into these coefficients. -/
private def f041Gamma2 (a : MediumAtom) (s u : ℕ) : ℂ :=
  if u*s ∈ factorCarrier a.Q2 then a.gamma2 (u*s) else 0

private def f041Gamma3 (a : MediumAtom) (t v : ℕ) : ℂ :=
  if v*t ∈ factorCarrier a.Q3 then a.gamma3 (v*t) else 0

private theorem f041Gamma2_norm_le_one
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (s u : ℕ) :
    ‖f041Gamma2 a s u‖ ≤ 1 := by
  rcases ha with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h₂,_⟩
  unfold f041Gamma2
  split_ifs with h
  · exact (h₂ _ h).1
  · simp

private theorem f041Gamma3_norm_le_one
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (ha : MediumAdmissible B sigma kappa c0 a) (t v : ℕ) :
    ‖f041Gamma3 a t v‖ ≤ 1 := by
  rcases ha with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h₃⟩
  unfold f041Gamma3
  split_ifs with h
  · exact (h₃ _ h).1
  · simp

private def f041UpperWeight (a : MediumAtom) (d b : ℕ)
    (p z : ℕ × ℕ) : ℂ :=
  if p.1*p.2 = d ∧ z.1*z.2 ≤ b then
    f041Gamma2 a p.1 z.1 * f041Gamma3 a p.2 z.2
  else 0

private theorem f041Weight_Icc_eq_sub_upper
    (a : MediumAtom) (d l b : ℕ) (hl : 0 < l) (hlb : l ≤ b)
    (p z : ℕ × ℕ) :
    f041Weight a d (Icc l b) p z =
      f041UpperWeight a d b p z - f041UpperWeight a d (l-1) p z := by
  let w := z.1*z.2
  have hw : f041Weight a d (Icc l b) p z =
      if w ∈ Icc l b then
        (if p.1*p.2 = d then f041Gamma2 a p.1 z.1 * f041Gamma3 a p.2 z.2 else 0)
      else 0 := by
    by_cases hp : p.1*p.2 = d <;>
      by_cases h₂ : z.1*p.1 ∈ factorCarrier a.Q2 <;>
      by_cases h₃ : z.2*p.2 ∈ factorCarrier a.Q3 <;>
      by_cases hz : w ∈ Icc l b <;>
      simp [f041Weight, f041Gamma2, f041Gamma3, hp, h₂, h₃, show (z.1*z.2 ∈ Icc l b) ↔ (w ∈ Icc l b) from Iff.rfl, hz]
  rw [hw]
  unfold f041UpperWeight
  change (if w ∈ Icc l b then _ else _) =
    (if p.1*p.2 = d ∧ w ≤ b then _ else _) -
    (if p.1*p.2 = d ∧ w ≤ l-1 then _ else _)
  by_cases hp : p.1*p.2 = d
  · by_cases ha : w ≤ l-1
    · have hb : w ≤ b := by omega
      have hn : ¬ w ∈ Icc l b := by rw [mem_Icc]; omega
      simp [hp, ha, hb, hn]
    · by_cases hb : w ≤ b
      · have hn : w ∈ Icc l b := by rw [mem_Icc]; omega
        simp [hp, ha, hb, hn]
      · have hn : ¬ w ∈ Icc l b := by rw [mem_Icc]; omega
        simp [hp, ha, hb, hn]
  · simp [hp]

/-- The exact signed-spacing prefix with one product upper cutoff for
each copy of Lambda. All other original conditions remain in f041Core. -/
private def f041UpperPrefix (a : MediumAtom) (d k sep : ℕ) (H : ℝ)
    (i : Fin 3) (y : E2GridIndex → ℕ) (b₁ b₂ : ℕ) : ℂ :=
  let lo := actualSquareE3CellLo a k i
  let t : E2GridIndex := .inl 0
  let t₁ : E2GridIndex := .inl 1
  let t₂ : E2GridIndex := .inl 2
  let y₀ := Function.update y t (lo t)
  ∑ v ∈ RectangularAbel.rectangle lo
      (Function.update (Function.update y₀ t₁ (lo t₁)) t₂ (lo t₂)),
    ∑ p₂ ∈ f041SmoothPairs a, ∑ z₂ ∈ f041RoughPairs a,
      ∑ p₁ ∈ f041SmoothPairs a, ∑ z₁ ∈ f041RoughPairs a,
        f041UpperWeight a d b₁ p₁ z₁ * star (f041UpperWeight a d b₂ p₂ z₂) *
          f041Core a d k sep H i y
            (Function.update (Function.update v t₂ (z₂.1*z₂.2)) t₁ (z₁.1*z₁.2))

/-- F041, ana:E3-bare-reduction. Exact four-corner endpoint subtraction
on the actual prefix, with one-variable physical coefficient masks.
No triangle inequality has yet been applied to the signed sum. -/
theorem actualSquareE3_prefix_eq_fourUpperCutoffs
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a)
    {j k d : ℕ} (hd : d ∈ dyadicCarrier j)
    (sep : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (hy : y ∈ RectangularAbel.rectangle (actualSquareE3CellLo a k i)
      (actualSquareE3CellHi a k (actualSquareE2Cutoff a j k) i)) :
    let H := actualSquareE2Cutoff a j k
    let lo := actualSquareE3CellLo a k i
    let t₁ : E2GridIndex := .inl 1
    let t₂ : E2GridIndex := .inl 2
    let A₁ := lo t₁ - 1
    let A₂ := lo t₂ - 1
    let B₁ := y t₁
    let B₂ := y t₂
    (∑ x ∈ RectangularAbel.rectangle lo y,
      E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H
        (a.U/(Real.log a.scale)^sep) (actualSquareE3BoxCoefficient a d) x) =
      (f041UpperPrefix a d k sep H i y B₁ B₂ -
       f041UpperPrefix a d k sep H i y A₁ B₂) -
      (f041UpperPrefix a d k sep H i y B₁ A₂ -
       f041UpperPrefix a d k sep H i y A₁ A₂) := by
  dsimp only
  rw [actualSquareE3_prefix_eq_independentLambdaFactors hAdm hd sep i y hy]
  let lo := actualSquareE3CellLo a k i
  let t₁ : E2GridIndex := .inl 1
  let t₂ : E2GridIndex := .inl 2
  have h1 : 0 < lo t₁ := by
    change 0 < (2:ℕ)^k
    positivity
  have h2 : 0 < lo t₂ := by
    change 0 < (2:ℕ)^k
    positivity
  have h1b := (RectangularAbel.mem_rectangle.mp hy).1 t₁
  have h2b := (RectangularAbel.mem_rectangle.mp hy).1 t₂
  simp only [f041UpperPrefix]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro p₂ _
  apply sum_congr rfl
  intro z₂ _
  apply sum_congr rfl
  intro p₁ _
  apply sum_congr rfl
  intro z₁ _
  rw [f041Weight_Icc_eq_sub_upper a d _ _ h1 h1b,
    f041Weight_Icc_eq_sub_upper a d _ _ h2 h2b, star_sub]
  ring

/-- The s1-dependent clean conditions are exactly the manuscript
coprimality with a*n1*r2*s2. The other conditions stay outside; the
cross-coprime class, if imposed later, is independent of s1. -/
theorem actualE3_cleanGate_factor_s1
    (d q r₁ r₂ s₁ s₂ n₁ n₂ : ℕ) (a h : ℤ) (H T : ℝ) :
    E3Finite.cleanGate d a H T q (r₁*s₁) (r₂*s₂) n₁ n₂ h ↔
      E3Finite.cleanGate d a H T q r₁ (r₂*s₂) n₁ n₂ h ∧
        s₁.Coprime (a.natAbs*n₁*r₂*s₂) := by
  simp only [E3Finite.cleanGate, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  constructor <;> intro hgate <;> aesop (add safe forward [Nat.Coprime.symm])

end
end ImbalancedChen.Part3.M001
