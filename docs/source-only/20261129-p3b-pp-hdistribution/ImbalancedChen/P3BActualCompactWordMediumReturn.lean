import ImbalancedChen.P3BActualCompactWeightedSlots
import ImbalancedChen.P3BActualCompactShortMedium

/-! The 1106 `eq:current-PP` compact word-box return uses the same
complex slot weights on the congruence count and the coprime mean.
Only the three modulus lengths and coefficients change on each HB atom. -/

namespace ImbalancedChen.P5Z.ActualCompactWordMediumReturn

noncomputable section
open Classical Filter Finset
open scoped BigOperators
open Part3 Part3.MarkedMediumSquarefreeReturn Part3.MarkedWholeBoxTensor
open U1011OriginalFifteenMediumNumericGates UniqueHalfOpenDyadicFactors
open HBRightClosedDyadicRoles P3BActualMediumFamily P3BActualMediumScale
open P3BActualSmoothFourierInsertion P3BActualSmoothNoMediumGeometry
open ActualCompactWeightedSlots
open ImbalancedChen.Part3.M001.F041Drappeau20261203
open MeasureTheory
open private card_indices_le from ImbalancedChen.P3BAll16ComputedWModeSum

private def band (f : ℕ → ℂ) (i q : ℕ) : ℂ :=
  if 0 < q ∧ Nat.log2 q = i then f q else 0

private theorem band_nonzero {f : ℕ → ℂ} {i q : ℕ} (h : band f i q ≠ 0) :
    f q ≠ 0 ∧ 0 < q ∧ Nat.log2 q = i := by
  by_cases hq : 0 < q ∧ Nat.log2 q = i
  · exact ⟨by simpa [band, hq] using h, hq⟩
  · simp [band, hq] at h

private theorem band_support {f : ℕ → ℂ} {i q : ℕ} (h : band f i q ≠ 0) :
    q ∈ factorCarrier (length i) := by
  obtain ⟨hf, hq⟩ := band_nonzero h
  apply piece_support (f := fun q => ‖f q‖)
  simp [piece, hq, hf]

private theorem band_reconstruct (f : ℕ → ℂ) (E : ℝ)
    (h : ∀ q, f q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ E) (q : ℕ) :
    (∑ i ∈ indices E, band f i q) = f q := by
  by_cases hf : f q = 0
  · simp [band, hf]
  obtain ⟨hq, hE⟩ := h q hf
  have hi := active_index_bound hq rfl hE
  rw [sum_eq_single (Nat.log2 q)]
  · simp [band, hq]
  · intro i _ hne
    simp [band, Ne.symm hne]
  · exact fun h => False.elim (h hi)

private theorem length_le_endpoint {E : ℝ} {i : ℕ} (hE : 1 ≤ E)
    (hi : i ∈ indices E) : length i ≤ E := by
  have he : 1 ≤ ⌊E⌋₊ := Nat.le_floor (by simpa using hE)
  have hi' : i ≤ Nat.log2 ⌊E⌋₊ := Nat.le_of_lt_succ (mem_range.mp hi)
  have hn := (Nat.le_log2 (by omega : ⌊E⌋₊ ≠ 0)).mp hi'
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by linarith))

private theorem sum_factor_eq_dyadic (S I : Finset ℕ) (f : ℕ → ℂ)
    (hs : ∀ q, f q ≠ 0 → q ∈ S)
    (hr : ∀ q, (∑ i ∈ I, band f i q) = f q) (H : ℕ → ℂ) :
    (∑ q ∈ S, f q * H q) =
      ∑ i ∈ I, ∑ q ∈ factorCarrier (length i), band f i q * H q := by
  calc
    _ = ∑ q ∈ S, ∑ i ∈ I, band f i q * H q := by
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_mul, hr]
    _ = ∑ i ∈ I, ∑ q ∈ S, band f i q * H q := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      let C := factorCarrier (length i)
      calc
        _ = ∑ q ∈ S ∩ C, band f i q * H q := by
          symm
          apply sum_subset inter_subset_left
          intro q hq hq'
          have hz : band f i q = 0 := by
            by_contra hn
            exact hq' (mem_inter.mpr ⟨hq, band_support hn⟩)
          simp only [hz, zero_mul]
        _ = _ := by
          apply sum_subset inter_subset_right
          intro q hq hq'
          have hz : band f i q = 0 := by
            by_contra hn
            exact hq' (mem_inter.mpr ⟨hs q (band_nonzero hn).1, hq⟩)
          simp only [hz, zero_mul]

set_option maxHeartbeats 1200000 in
private theorem dyadic_tensor_sum
    (S₁ S₂ S₃ I₁ I₂ I₃ : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℂ)
    (h₁ : ∀ q, f₁ q ≠ 0 → q ∈ S₁) (h₂ : ∀ q, f₂ q ≠ 0 → q ∈ S₂)
    (h₃ : ∀ q, f₃ q ≠ 0 → q ∈ S₃)
    (r₁ : ∀ q, (∑ i ∈ I₁, band f₁ i q) = f₁ q)
    (r₂ : ∀ q, (∑ i ∈ I₂, band f₂ i q) = f₂ q)
    (r₃ : ∀ q, (∑ i ∈ I₃, band f₃ i q) = f₃ q) (H : ℕ → ℂ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, f₁ a * f₂ b * f₃ c * H (a * b * c)) =
      ∑ i ∈ I₁, ∑ j ∈ I₂, ∑ k ∈ I₃,
        ∑ a ∈ factorCarrier (length i), ∑ b ∈ factorCarrier (length j),
          ∑ c ∈ factorCarrier (length k),
            band f₁ i a * band f₂ j b * band f₃ k c * H (a * b * c) := by
  let C (i : ℕ) := factorCarrier (length i)
  let F (i j k a b c : ℕ) :=
    band f₁ i a * band f₂ j b * band f₃ k c * H (a * b * c)
  calc
    _ = ∑ i ∈ I₁, ∑ a ∈ C i, ∑ b ∈ S₂, ∑ c ∈ S₃,
        band f₁ i a * f₂ b * f₃ c * H (a * b * c) := by
      simpa only [C, mul_sum, mul_assoc] using
        sum_factor_eq_dyadic S₁ I₁ f₁ h₁ r₁
          (fun a => ∑ b ∈ S₂, ∑ c ∈ S₃, f₂ b * f₃ c * H (a * b * c))
    _ = ∑ i ∈ I₁, ∑ a ∈ C i, ∑ j ∈ I₂, ∑ b ∈ C j, ∑ c ∈ S₃,
        band f₁ i a * band f₂ j b * f₃ c * H (a * b * c) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
      simpa only [C, mul_sum, mul_assoc] using
        congrArg (fun z : ℂ => band f₁ i a * z)
          (sum_factor_eq_dyadic S₂ I₂ f₂ h₂ r₂
            (fun b => ∑ c ∈ S₃, (f₃ c : ℂ) * H (a * b * c)))
    _ = ∑ i ∈ I₁, ∑ a ∈ C i, ∑ j ∈ I₂, ∑ b ∈ C j, ∑ k ∈ I₃, ∑ c ∈ C k, F i j k a b c := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
      simpa only [F, C, mul_sum, mul_assoc] using
        congrArg (fun z : ℂ => band f₁ i a * band f₂ j b * z)
          (sum_factor_eq_dyadic S₃ I₃ f₃ h₃ r₃ (fun c => H (a * b * c)))
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      calc
        _ = ∑ a ∈ C i, ∑ k ∈ I₃, ∑ b ∈ C j, ∑ c ∈ C k, F i j k a b c :=
          sum_congr rfl fun a _ => sum_comm
        _ = _ := sum_comm

private def withBands (d : MediumAtom) (i : Fin 3 → ℕ)
    (f : Fin 3 → ℕ → ℂ) : MediumAtom :=
  { d with
    Q1 := length (i 0)
    Q2 := length (i 1)
    Q3 := length (i 2)
    gamma1 := f 0
    gamma2 := f 1
    gamma3 := f 2 }

private structure BandedRow (K : ℕ) (b trim width ζ : ℝ) where
  source : Row K b trim width ζ
  i : Fin 3 → ℕ
  f : Fin 3 → ℕ → ℂ
  numeric : NumericGates source.N source.atom.scale source.atom.U
    (length (i 0)) (length (i 1)) (length (i 2)) (ζ / 2000)
  bounds : ∀ j q, ‖f j q‖ ≤ 1 ∧ (f j q ≠ 0 → q.Coprime source.N)

private abbrev BandedRow.atom {K : ℕ} {b trim width ζ : ℝ}
    (s : BandedRow K b trim width ζ) : MediumAtom := withBands s.source.atom s.i s.f

private theorem banded_family
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ} (hwidth : 0 < width)
    (hζ : 0 < ζ) (hκ : 0 < κ)
    (hgap : 1 / (1 + κ) < 1 - trim - width) :
    ∃ Nw : ℕ,
      let I := {s : BandedRow K b trim width ζ // Nw ≤ s.source.N}
      UniformAuxiliarySW (fun s : I => s.val.atom) 1 ∧
        ∀ s : I, MediumAdmissible 11 (ζ / 2000) κ
          (1 / (2048 * Real.exp width)) s.val.atom := by
  obtain ⟨Nw, hSW, hsrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  refine ⟨Nw, ?_, ?_⟩
  · intro A hA
    obtain ⟨D, hD, x0, hx0, hbound⟩ := hSW A hA
    refine ⟨D, hD, x0, hx0, ?_⟩
    intro s hs k q a hk hq ha
    exact hbound ⟨s.val.source, s.property⟩ hs k q a hk hq ha
  · intro row
    let s := row.val
    obtain ⟨hU,hV,hlarge,hlo,hhi,_,_,hα,hrough,hβ⟩ :=
      hsrc ⟨s.source, row.property⟩
    have hres : s.atom.residue.natAbs = s.source.N := by
      change s.source.atom.residue.natAbs = s.source.N
      rw [s.source.atom_residue, Int.natAbs_natCast]
    have hg := s.numeric
    refine ⟨hU,hV,length_one_le _,length_one_le _,length_one_le _,hlarge,hlo,hhi,
      hg.1,hg.2.1,?_,?_,hα,hrough,hβ,?_,?_,?_⟩
    · rw [hres]
      exact hg.2.2.1
    · norm_num [NumericGates] at hg ⊢
      exact hg.2.2.2
    · intro q _
      rw [hres]
      exact s.bounds 0 q
    · intro q _
      rw [hres]
      exact s.bounds 1 q
    · intro q _
      rw [hres]
      exact s.bounds 2 q

private theorem band_control {f : ℕ → ℂ} {N i q : ℕ}
    (hn : ∀ q, ‖f q‖ ≤ 1) (hc : ∀ q, f q ≠ 0 → q.Coprime N) :
    ‖band f i q‖ ≤ 1 ∧ (band f i q ≠ 0 → q.Coprime N) :=
  ⟨by unfold band; split_ifs <;> simp_all, fun h => hc q (band_nonzero h).1⟩

private theorem tensor_product_support {N : ℕ} {ω E₁ E₂ E₃ : ℝ}
    {f₁ f₂ f₃ : ℕ → ℂ} {a b c : ℕ}
    (hcap : E₁ * E₂ * E₃ < N)
    (h₁ : ∀ q, f₁ q ≠ 0 → RoughPrimeSupportedAt ((N : ℝ)^ω) q ∧ (q : ℝ) ≤ E₁)
    (h₂ : ∀ q, f₂ q ≠ 0 → RoughPrimeSupportedAt ((N : ℝ)^ω) q ∧ (q : ℝ) ≤ E₂)
    (h₃ : ∀ q, f₃ q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ E₃ ∧ ∃ t d : ℕ,
      q = t*d ∧ Squarefree t ∧ RoughPrimeSupportedAt ((N : ℝ)^ω) d)
    (hh : f₁ a * f₂ b * f₃ c ≠ 0) :
    a*b*c ∈ Icc 1 N ∧ ∃ t d : ℕ, a*b*c = t*d ∧ Squarefree t ∧
      ∀ p : ℕ, p.Prime → p ∣ d → (N : ℝ)^ω ≤ (p : ℝ) := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := mul_ne_zero_iff.mp hh |>.imp_left mul_ne_zero_iff.mp
  obtain ⟨hra,haE⟩ := h₁ a ha
  obtain ⟨hrb,hbE⟩ := h₂ b hb
  obtain ⟨hc₀,hcE,t,d,hcEq,ht,hrd⟩ := h₃ c hc
  have ha₀ := Nat.pos_of_ne_zero hra.1
  have hb₀ := Nat.pos_of_ne_zero hrb.1
  have hpos := Nat.mul_pos (Nat.mul_pos ha₀ hb₀) hc₀
  have hle : (a : ℝ) * b * c ≤ E₁ * E₂ * E₃ :=
    mul_le_mul (mul_le_mul haE hbE (Nat.cast_nonneg _) ((Nat.cast_nonneg a).trans haE))
      hcE (Nat.cast_nonneg _) (mul_nonneg ((Nat.cast_nonneg a).trans haE) ((Nat.cast_nonneg b).trans hbE))
  refine ⟨mem_Icc.mpr ⟨hpos, by exact_mod_cast (hle.trans hcap.le)⟩,
    t, a*b*d, by rw [hcEq]; ac_rfl, ht, ?_⟩
  intro p hp hpab
  rcases hp.dvd_mul.mp hpab with hab | hd
  · rcases hp.dvd_mul.mp hab with ha | hb
    · exact hra.2 p (hp.mem_primeFactors ha hra.1)
    · exact hrb.2 p (hp.mem_primeFactors hb hrb.1)
  · exact hrd.2 p (hp.mem_primeFactors hd hrd.1)

private def factorTest (S₁ S₂ S₃ : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℂ) (d : MediumAtom) : ℂ :=
  ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, f₁ a * f₂ b * f₃ c *
    (if Squarefree (a*b*c) then d.discrepancy (a*b*c) else 0)

set_option maxHeartbeats 1500000 in
/-- The existing F041 return of a legal tensor on an actual F040 owner.
Dyadic subdivision and the squarefree comparison preserve the original
slot weights and complete discrepancy. -/
theorem eventually_actual_squarefree_tensor_saving
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ / 2000) / 200)
    (hgap : 1 / (1 + κ) < 1 - trim - width) (hω : 0 < ω)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1 / 4 : ℝ) ((((ζ / 2000) / 280) / 8) / (44 * (κ + 120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s : Row K b trim width ζ, s.N = N →
      (∀ n ∈ s.atom.alphaCarrier, ∀ m ∈ s.atom.betaCarrier,
        s.atom.alpha n * s.atom.beta m ≠ 0 →
        n*m ∈ Icc 1 ⌈4096 * (Real.exp width * (N : ℝ))⌉₊) →
      ∀ (S₁ S₂ S₃ : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℂ) (E₁ E₂ E₃ : ℝ),
      1 ≤ E₁ → 1 ≤ E₂ → 1 ≤ E₃ → E₁*E₂*E₃ < N →
      NumericGates N s.atom.scale s.atom.U E₁ E₂ E₃ (ζ/2000) →
      (∀ q, ‖f₁ q‖ ≤ 1 ∧ ‖f₂ q‖ ≤ 1 ∧ ‖f₃ q‖ ≤ 1) →
      (∀ q, f₁ q ≠ 0 → q ∈ S₁ ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₁) →
      (∀ q, f₂ q ≠ 0 → q ∈ S₂ ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₂) →
      (∀ q, f₃ q ≠ 0 → q ∈ S₃ ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₃) →
      (∀ a b c, f₁ a * f₂ b * f₃ c ≠ 0 →
        a*b*c ∈ Icc 1 N ∧ ∃ t d : ℕ, a*b*c = t*d ∧ Squarefree t ∧
          ∀ p : ℕ, p.Prime → p ∣ d → (N : ℝ)^ω ≤ (p : ℝ)) →
      ‖factorTest S₁ S₂ S₃ f₁ f₂ f₃ s.atom‖ ≤ D * N / Real.log N ^ A := by
  obtain ⟨Nw,hSW,hAdm⟩ := banded_family K hK (b := b) hwidth hζ hκ hgap
  obtain ⟨B,hB,x0,hx0,hbound⟩ := (f041RestrictedMedium_of_classical_spectral_inputs _ 11 1 J hJ
    (by positivity : 0 < ζ/2000) (by linarith : ζ/2000 < 1/100)
    (c₀ := 1 / (2048 * Real.exp width)) hκ.le (by linarith) (by positivity)
    hAdm hSW t khol RM RH lambda RE inputs) ((A + 3 : ℕ) : ℝ) (by positivity)
  let C : ℝ := 2048 * Real.exp width
  let C₀ : ℝ := 4096 * Real.exp width + 1
  let Clog : ℝ := 1 / Real.log 2 + 1
  let B' : ℝ := B * C * (1 + κ) ^ ((A+3 : ℕ) : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hClog : 0 < Clog := by dsimp [Clog]; positivity
  have hB' : 0 < B' := by dsimp [B']; positivity
  refine ⟨Clog^3 * (B'+1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop Nw,
      eventually_ge_atTop ⌈x0 ^ (1 + κ)⌉₊, eventually_ge_atTop ⌈Real.exp 1⌉₊,
      eventually_squarefree_sub_medium_log_saving (A+3) 11 hω hC₀]
    with N hN hwN hxN hlogN hcollision
  intro s hNs hs S₁ S₂ S₃ f₁ f₂ f₃ E₁ E₂ E₃ hE₁ hE₂ hE₃ hcap hg hf h₁ h₂ h₃ hmod
  have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 1 ≤ Real.log N := by
    have hexp := (Nat.le_ceil (Real.exp 1)).trans (Nat.cast_le.mpr hlogN)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  let G (i j k : ℕ) : MediumAtom := withBands s.atom ![i,j,k] ![band f₁ i,band f₂ j,band f₃ k]
  have hOne (i j k : ℕ) (hi : i ∈ indices E₁) (hj : j ∈ indices E₂) (hk : k ∈ indices E₃) :
      ‖squarefreeSignedError (G i j k)‖ ≤ (B'+1) * N / Real.log N ^ (A+3) := by
    let d := G i j k
    have hU : 0 ≤ s.atom.U := by
      change 0 ≤ ((2 ^ s.k : ℕ) : ℝ)
      positivity
    have hsₙ := numeric_downward hU ((length_one_le i).trans' zero_le_one)
      ((length_one_le j).trans' zero_le_one) ((length_one_le k).trans' zero_le_one)
      (length_le_endpoint hE₁ hi) (length_le_endpoint hE₂ hj) (length_le_endpoint hE₃ hk) hg
    rw [← hNs] at hsₙ
    have hctrl (u : Fin 3) (q : ℕ) :
        ‖(![band f₁ i,band f₂ j,band f₃ k] : Fin 3 → ℕ → ℂ) u q‖ ≤ 1 ∧
        ((![band f₁ i,band f₂ j,band f₃ k] : Fin 3 → ℕ → ℂ) u q ≠ 0 → q.Coprime s.N) := by
      fin_cases u
      · exact band_control (fun x => (hf x).1) (fun x hx => hNs.symm ▸ (h₁ x hx).2.2.1)
      · exact band_control (fun x => (hf x).2.1) (fun x hx => hNs.symm ▸ (h₂ x hx).2.2.1)
      · exact band_control (fun x => (hf x).2.2) (fun x hx => hNs.symm ▸ (h₃ x hx).2.2.1)
    let row : BandedRow K b trim width ζ :=
      ⟨s, ![i,j,k], ![band f₁ i,band f₂ j,band f₃ k], hsₙ, hctrl⟩
    have hw : Nw ≤ row.source.N := hNs.symm ▸ hwN
    have hdata : MediumAdmissible 11 (ζ/2000) κ
        (1 / (2048 * Real.exp width)) d := hAdm ⟨row, hw⟩
    obtain ⟨_,_,_,_,_,hlarge,hlo,hhi,_,_,_,_,hα,_,hβ,hγ₁,hγ₂,hγ₃⟩ := hdata
    have hres : d.residue = (N : ℤ) := s.atom_residue.trans (by rw [hNs])
    have hresNat : d.residue.natAbs = N := by rw [hres, Int.natAbs_natCast]
    rw [hresNat] at hlo hhi
    have hx1 : 1 < d.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hlarge
    have hx₀ : x0 ≤ d.scale := by
      apply (Real.rpow_le_rpow_iff (zero_lt_one.trans hx0).le (zero_lt_one.trans hx1).le
        (by positivity : 0 < 1 + κ)).mp
      exact ((Nat.le_ceil _).trans (Nat.cast_le.mpr hxN)).trans hhi
    have hd : ‖d.signedError‖ ≤ B*d.scale / Real.log d.scale ^ ((A+3 : ℕ) : ℝ) :=
      hbound ⟨row, hw⟩ hx₀
    have hscale : d.scale ≤ C * N := by
      have hm := (div_le_iff₀ hC).mp (show d.scale / C ≤ (N : ℝ) by simpa [C, div_eq_mul_inv, mul_comm] using hlo)
      simpa only [mul_comm] using hm
    have hlogx := Real.log_pos hx1
    have hlogs : Real.log N ≤ (1 + κ) * Real.log d.scale := by
      have hl := Real.log_le_log (zero_lt_one.trans hN') hhi
      rwa [Real.log_rpow (zero_lt_one.trans hx1)] at hl
    have hpows := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log N) hlogs
      (by positivity : 0 ≤ ((A+3 : ℕ) : ℝ))
    rw [Real.mul_rpow (by positivity : 0 ≤ 1 + κ) hlogx.le] at hpows
    have hdPay : ‖d.signedError‖ ≤ B' * N / Real.log N ^ (A+3) := by
      rw [← Real.rpow_natCast]
      calc
        _ ≤ B*d.scale / Real.log d.scale ^ ((A+3 : ℕ) : ℝ) := hd
        _ ≤ B*(C*N) / Real.log d.scale ^ ((A+3 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hB.le) (by positivity)
        _ = B'*N / ((1 + κ) ^ ((A+3 : ℕ) : ℝ) * Real.log d.scale ^ ((A+3 : ℕ) : ℝ)) := by
          dsimp [B']
          rw [← mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by positivity : 0 < 1 + κ) _).ne']
          ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (by linarith : 0 < Real.log N) _) hpows
    let Y := ⌈4096 * (Real.exp width * (N : ℝ))⌉₊
    have hY : (Y : ℝ) ≤ C₀ * N := by
      have hc := Nat.ceil_lt_add_one
        (show 0 ≤ 4096 * (Real.exp width * (N : ℝ)) by positivity)
      change (Y : ℝ) < _ at hc
      dsimp only [C₀]
      nlinarith only [hc, hN']
    have hSq := hcollision d Y hres hY hα hβ
      (fun q hq => (hγ₁ q hq).1) (fun q hq => (hγ₂ q hq).1) (fun q hq => (hγ₃ q hq).1)
      hs (fun a _ b _ c _ habc => by
        change band f₁ i a * band f₂ j b * band f₃ k c ≠ 0 at habc
        obtain ⟨⟨ha,hb⟩,hc⟩ := mul_ne_zero_iff.mp habc |>.imp_left mul_ne_zero_iff.mp
        exact hmod a b c (mul_ne_zero (mul_ne_zero (band_nonzero ha).1 (band_nonzero hb).1)
          (band_nonzero hc).1))
    calc
      _ ≤ ‖d.signedError‖ + ‖d.signedError - squarefreeSignedError d‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le d.signedError (d.signedError - squarefreeSignedError d)
      _ ≤ B' * (N : ℝ) / Real.log N ^ (A+3) + (N : ℝ) / Real.log N ^ (A+3) :=
        add_le_add hdPay hSq
      _ = _ := by ring
  have hprod (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : a ≤ a*b*c := by
    calc
      a = a*1*1 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hb (zero_le_one.trans ha)) hc (by norm_num) (by positivity)
  have h₁N := (hprod E₁ E₂ E₃ hE₁ hE₂ hE₃).trans hcap.le
  have h₂N : E₂ ≤ N := (hprod E₂ E₁ E₃ hE₂ hE₁ hE₃).trans (by simpa [mul_comm E₂ E₁] using hcap.le)
  have h₃N : E₃ ≤ N := (hprod E₃ E₁ E₂ hE₃ hE₁ hE₂).trans (by
    rw [show E₃*E₁*E₂ = E₁*E₂*E₃ by ring]
    exact hcap.le)
  have hcard {E : ℝ} (hE : E ≤ N) : ((indices E).card : ℝ) ≤ Clog * Real.log N :=
    card_indices_le hN' hlog zero_le_one (by simpa only [Real.rpow_one] using hE)
  have hsum : factorTest S₁ S₂ S₃ f₁ f₂ f₃ s.atom =
      ∑ i ∈ indices E₁, ∑ j ∈ indices E₂, ∑ k ∈ indices E₃, squarefreeSignedError (G i j k) := by
    unfold factorTest
    rw [dyadic_tensor_sum S₁ S₂ S₃ (indices E₁) (indices E₂) (indices E₃) f₁ f₂ f₃
      (fun q hq => (h₁ q hq).1) (fun q hq => (h₂ q hq).1) (fun q hq => (h₃ q hq).1)
      (band_reconstruct f₁ E₁ (fun q hq => ⟨(h₁ q hq).2.1, (h₁ q hq).2.2.2⟩))
      (band_reconstruct f₂ E₂ (fun q hq => ⟨(h₂ q hq).2.1, (h₂ q hq).2.2.2⟩))
      (band_reconstruct f₃ E₃ (fun q hq => ⟨(h₃ q hq).2.1, (h₃ q hq).2.2.2⟩))
      (fun q => if Squarefree q then s.atom.discrepancy q else 0)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    by_cases hsq : Squarefree (a*b*c)
    · rw [if_pos hsq, if_pos hsq]
      rfl
    · rw [if_neg hsq, if_neg hsq, mul_zero]
  rw [hsum]
  let err := (B'+1) * (N : ℝ) / Real.log N ^ (A+3)
  have herr : 0 ≤ err := by dsimp only [err]; positivity
  have hpos : 0 ≤ Clog * Real.log N := by positivity
  calc
    _ ≤ ∑ i ∈ indices E₁, ∑ j ∈ indices E₂, ∑ k ∈ indices E₃, err :=
      (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
        (sum_le_sum fun j hj => (norm_sum_le _ _).trans (sum_le_sum fun k hk => hOne i j k hi hj hk)))
    _ = (((indices E₁).card : ℝ) * (indices E₂).card * (indices E₃).card) * err := by
      simp [mul_assoc]
    _ ≤ (Clog * Real.log N)^3 * err := by
      apply mul_le_mul_of_nonneg_right _ herr
      rw [show (Clog * Real.log N)^3 =
        (Clog * Real.log N)*(Clog * Real.log N)*(Clog * Real.log N) by ring]
      exact mul_le_mul (mul_le_mul (hcard h₁N) (hcard h₂N) (Nat.cast_nonneg _) hpos)
        (hcard h₃N) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      dsimp only [err]
      rw [pow_add, mul_pow]
      field_simp

open ActualCompactWordCoefficient ActualCompactWordFourier
open Part3.ActualWFineWordAdapter Part3.ActualWThreeCapacityRun
open private Row.atom_product_mem_widened from ImbalancedChen.P3BActualMediumAtomSum

private theorem coefficient_active {k : ℕ} {B : Fin k → Finset ℕ}
    {g : Fin k → ℕ → ℂ} {J : List (Fin k)} {q : ℕ}
    (h : coefficient B g J q ≠ 0) : q ∈ groupSupport B J := by
  by_contra hq
  apply h
  unfold coefficient finiteProductMass
  rw [sum_eq_zero]
  · simp
  · intro ps hps
    have hne : ps.prod ≠ q := fun he => hq (mem_image.mpr ⟨ps,hps,he⟩)
    simp [hne]

set_option maxHeartbeats 1500000 in
/-- The actual compact contribution to frozen `eq:current-PP`, uniformly
over each high-rank word box and each occupied original HB owner.
The F041 return uses the exact count-minus-coprime-mean discrepancy,
the original two source frequencies, and the moving residue `N`. -/
theorem eventually_signed_compact_word_box_owner_saving
    (K : ℕ) (hK : 2 ≤ K) (k : ℕ) (hk : 3 ≤ k)
    {b trim width e h mesh epsilon ζ κ : ℝ} {m : ℕ}
    (hwidth : 0 < width) (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1 / (1 + κ) < 1 - trim - width)
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hmesh₀ : 0 ≤ mesh) (hmesh : mesh ≤ e / 64) (hε₀ : 0 < epsilon) (hε : epsilon ≤ e / 128)
    (hζ : 0 < ζ) (hζmax : ζ ≤ e / 128)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1 / 4 : ℝ) ((((ζ / 2000) / 280) / 8) / (44 * (κ + 120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank, ∀ cap : ℕ,
      ∀ j ∈ actualExtendedThirdCompactCells e h m,
      ∀ (label : Fin k → ℕ) (B : Fin k → Finset ℕ),
      let w := (N : ℝ)^epsilon^2
      let L := (N : ℝ)^epsilon
      let carrier := roughPrimeUniverse N cap w ((N : ℝ)^thirdPrefixRho)
      let W := (cellWords m N carrier j).filter (fun ps => ps ∈ (Fintype.piFinset B).image List.ofFn)
      mesh * ((k : ℝ) + 1) ≤ e / 2 →
      (∀ i, B i ⊆ actualPrimeFineLabelFinset N mesh (label i)) →
      (∀ i, ∀ p ∈ B i, p ∈ carrier) →
      (∀ i : Fin 3, ∀ p ∈ B (Fin.castLE hk i),
        Real.log (p : ℝ) / Real.log N ∈
          Set.Ico (actualExtendedThirdDyadicLo m j i) (actualExtendedThirdDyadicHi m j i)) →
      ‖∑ a ∈ actualSmallRosserSupport N cap w, ∑ ps ∈ W,
        if wordFitsCell e m N j ps then
          signedSmall N cap w L ps.length a * (s.ownerAtom owner).discrepancy (a*ps.prod) else 0‖ ≤
        D * N / Real.log N ^ A := by
  let C : ℝ := 2048 * Real.exp width
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Ns,_,hsrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hκ hζ hgap
  obtain ⟨D,hD,hsave⟩ := eventually_actual_squarefree_tensor_saving K hK (b := b)
    hwidth hζ (by linarith) hκ hκmax hgap (sq_pos_of_pos hε₀)
    J hJ t khol RM RH lambda RE inputs (A+(2*k+1))
  obtain ⟨Cmode,hCmode,S,hbox⟩ := eventually_signed_compact_word_box_tensor k hk (h := h)
    he₀ he hm hmesh₀ hmesh hε₀.le hε hζ hζmax hC hκ.le hκmax
  let F : ℝ := (k.factorial : ℝ)^3
  let G : ℝ := (2*Cmode)^(2*k+1)
  have hF : 0 < F := by dsimp [F]; exact pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) _
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨F*G*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop Ns,
      eventually_ge_atTop ⌈Real.exp 1⌉₊, hsave,hbox] with N hN hNs hNlog hs hbox
  intro s hNs' owner ho cap j hj label B w L carrier W hwidths hB hf hfirst
  have hlog : 1 ≤ Real.log N := by
    have hexp := (Nat.le_ceil (Real.exp 1)).trans (Nat.cast_le.mpr hNlog)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hlog' : 0 < Real.log N := zero_lt_one.trans_le hlog
  by_cases hocc : (W.filter (wordFitsCell e m N j)).Nonempty
  · obtain ⟨v,hvN,hv⟩ := s.ownerAtom_in_family ho
    have hNv : v.N = N := hvN.trans hNs'
    obtain ⟨_,_,hlarge,hlo,hhi,hUlo,hUhi,_,_,_⟩ := hsrc ⟨v, hNv.symm ▸ hNs⟩
    have hres : v.atom.residue.natAbs = N := by
      rw [v.atom_residue,Int.natAbs_natCast,hNv]
    change (1/(2048*Real.exp width))*v.atom.scale ≤ (v.atom.residue.natAbs : ℝ) at hlo
    change (v.atom.residue.natAbs : ℝ) ≤ v.atom.scale^(1+κ) at hhi
    rw [hres] at hlo hhi
    have hx : 1 < v.atom.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hlarge
    have hxC : v.atom.scale ≤ C*N := by
      have hm := (div_le_iff₀ hC).mp (show v.atom.scale / C ≤ (N : ℝ) by
        simpa [C, div_eq_mul_inv, mul_comm] using hlo)
      simpa only [mul_comm] using hm
    have hsrcProd (n : ℕ) (hn : n ∈ v.atom.alphaCarrier) (m : ℕ) (hm : m ∈ v.atom.betaCarrier)
        (hprod : v.atom.alpha n * v.atom.beta m ≠ 0) :
        n*m ∈ Icc 1 ⌈4096 * (Real.exp width * (N : ℝ))⌉₊ := by
      rw [hv] at hn hm hprod
      rw [← hNs']
      exact Row.atom_product_mem_widened s (hNs'.symm ▸ hN) hwidth owner n m hn hm hprod
    obtain ⟨J₁,J₂,J₃,hparts,c,g,hc,hE₁,hE₂,hE₃,hnum,hcap,hnorm,h₁,h₂,h₃,heq⟩ :=
      hbox (cap := cap) hx hxC hhi hUlo hUhi j hj label B hwidths hB hf hfirst hocc
    let P₁ := groupSupport B J₁
    let P₂ := groupSupport B J₂
    let P₃ := attachedGroupSupport B J₃ N cap w
    let γ₁ r := coefficient B (g r) J₁
    let γ₂ r := coefficient B (g r) J₂
    let γ₃ r := attachedCoefficient B (g r) J₃ N cap w L k
    let Err := D * (N : ℝ) / Real.log N ^ (A+(2*k+1))
    have hErr : 0 ≤ Err := by dsimp [Err]; positivity
    have hFibre r : ‖factorTest P₁ P₂ P₃ (γ₁ r) (γ₂ r) (γ₃ r) v.atom‖ ≤ Err :=
      hs v hNv hsrcProd P₁ P₂ P₃ (γ₁ r) (γ₂ r) (γ₃ r) _ _ _
        hE₁ hE₂ hE₃ hcap hnum (hnorm r)
        (fun q hq => by
          obtain ⟨hr,hc,he⟩ := h₁ q (coefficient_active hq)
          exact ⟨coefficient_active hq,Nat.pos_of_ne_zero hr.1,hc,he⟩)
        (fun q hq => by
          obtain ⟨hr,hc,he⟩ := h₂ q (coefficient_active hq)
          exact ⟨coefficient_active hq,Nat.pos_of_ne_zero hr.1,hc,he⟩)
        (fun q hq => by
          obtain ⟨hm,hp,hc,he,_⟩ := h₃ r q hq
          exact ⟨hm,hp,hc,he⟩)
        (fun a b d habd => tensor_product_support hcap
          (fun q hq => ⟨(h₁ q (coefficient_active hq)).1, (h₁ q (coefficient_active hq)).2.2⟩)
          (fun q hq => ⟨(h₂ q (coefficient_active hq)).1, (h₂ q (coefficient_active hq)).2.2⟩)
          (fun q hq => ⟨(h₃ r q hq).2.1, (h₃ r q hq).2.2.2⟩) habd)
    have hlen := hparts.length_eq
    simp only [List.length_finRange, List.length_append] at hlen
    have hFact (J : List (Fin k)) (hJ : J.length ≤ k) :
        (J.length.factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hJ
    have hfac : ‖(J₁.length.factorial : ℂ) * J₂.length.factorial * J₃.length.factorial‖ ≤ F := by
      simp only [F,norm_mul,Complex.norm_natCast]
      rw [pow_succ, pow_two]
      exact mul_le_mul (mul_le_mul (hFact J₁ (by omega)) (hFact J₂ (by omega))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hFact J₃ (by omega)) (Nat.cast_nonneg _) (by positivity)
    have hCsum : (∑ r, ‖c r‖) ≤ G * Real.log N ^ (2*k+1) := by
      apply hc.trans
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [mul_nonneg (show 0 ≤ Cmode by linarith) (show 0 ≤ Real.log N-1 by linarith)]
    have hsum : ‖∑ r, c r * factorTest P₁ P₂ P₃ (γ₁ r) (γ₂ r) (γ₃ r) v.atom‖ ≤
        (G*Real.log N ^ (2*k+1)) * Err := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ r, ‖c r‖ * Err := by
          refine sum_le_sum fun r _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hFibre r) (norm_nonneg _)
        _ = (∑ r, ‖c r‖)*Err := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCsum hErr
    rw [← hv, heq v.atom.discrepancy, norm_mul]
    calc
      _ ≤ F * ((G*Real.log N ^ (2*k+1)) * Err) :=
        mul_le_mul hfac hsum (norm_nonneg _) hF.le
      _ = _ := by
        dsimp only [Err]
        rw [pow_add]
        calc
          _ = (Real.log N ^ (2*k+1) * (F*G*D*N)) /
              (Real.log N ^ (2*k+1) * Real.log N ^ A) := by ring
          _ = _ := mul_div_mul_left _ _ (pow_pos hlog' _).ne'
  · have hz : ∀ ps ∈ W, ¬ wordFitsCell e m N j ps := by
      intro ps hp hfit
      exact hocc ⟨ps, mem_filter.mpr ⟨hp,hfit⟩⟩
    have hzero : (∑ a ∈ actualSmallRosserSupport N cap w, ∑ ps ∈ W,
        if wordFitsCell e m N j ps then
          signedSmall N cap w L ps.length a * (s.ownerAtom owner).discrepancy (a*ps.prod) else 0) = 0 := by
      refine sum_eq_zero fun a _ => sum_eq_zero fun ps hp => ?_
      rw [if_neg (hz ps hp)]
    rw [hzero,norm_zero]
    positivity


end
end ImbalancedChen.P5Z.ActualCompactWordMediumReturn
