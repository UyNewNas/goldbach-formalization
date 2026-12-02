import ImbalancedChen.P5U6ManuscriptAdoptedIntegral
import ImbalancedChen.P5OriginalU5LowerSieveChord

/-! The weighted chord estimate on one rectangle of the original sixth
integral. The exact logarithmic moments preserve the original reciprocal
prime-coordinate density. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open Set MeasureTheory
open OriginalU2CoupledRecurrenceSourceOnly (L lower)
open Part5OriginalUpsilon5CausalDictionary (normalized_lower_sieve_chord adoptedH248Floor)

noncomputable section

private theorem integral_rectangle_mul (ul ur tl tr : ℝ) (f g : ℝ → ℝ) :
    (∫ x in logPrimeBox ![ul, tl] ![ur, tr], f (x 0) * g (x 1)) =
      (∫ u in Ico ul ur, f u) * ∫ t in Ico tl tr, g t := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he : MeasurePreserving e := volume_preserving_piFinTwo _
  have hbox : logPrimeBox ![ul, tl] ![ur, tr] = e ⁻¹' (Ico ul ur ×ˢ Ico tl tr) := by
    ext x
    rw [mem_logPrimeBox]
    change (∀ i : Fin 2, ![ul, tl] i ≤ x i ∧ x i < ![ur, tr] i) ↔
      x 0 ∈ Ico ul ur ∧ x 1 ∈ Ico tl tr
    constructor
    · intro hx
      exact ⟨hx 0, hx 1⟩
    · rintro ⟨hu, ht⟩ i
      fin_cases i
      · exact hu
      · exact ht
  rw [hbox]
  change (∫ x in e ⁻¹' (Ico ul ur ×ˢ Ico tl tr),
    (fun p : ℝ × ℝ => f p.1 * g p.2) (e x)) = _
  calc
    _ = ∫ p : ℝ × ℝ in Ico ul ur ×ˢ Ico tl tr, f p.1 * g p.2 :=
      he.setIntegral_preimage_emb e.measurableEmbedding (fun p => f p.1 * g p.2) _
    _ = _ := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul f g _ _

theorem integral_shift_reciprocal {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    (∫ s in Ico l r, (r - s) * (1 / s)) = r * Real.log (r / l) - (r - l) := by
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico l r) :=
    integrableOn_const (by simp [Real.volume_Ico])
  calc
    _ = ∫ s in Ico l r, r * (1 / s) - 1 := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro s hs
      field_simp [(hl.trans_le hs.1).ne']
    _ = _ := by
      rw [integral_sub ((integrableOn_one_div_Ico r hl).const_mul r) hconst,
        integral_const_mul, integral_one_div_Ico hl hlr]
      have hone : (∫ _ : ℝ in Ico l r, (1 : ℝ)) = r - l := by
        rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
        simp
      rw [hone]

private def reciprocalDensity (x : Point) : ℝ := (1 / x 0) * (1 / x 1)

private theorem integrableOn_mul_reciprocal {ul ur tl tr : ℝ} (hu : 0 < ul) (ht : 0 < tl)
    {f : Point → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => f x * reciprocalDensity x) (logPrimeBox ![ul, tl] ![ur, tr]) := by
  let K : Set Point := Icc ![ul, tl] ![ur, tr]
  have hsub : logPrimeBox ![ul, tl] ![ur, tr] ⊆ K := by
    intro x hx
    have hcoords := mem_logPrimeBox.mp hx
    exact ⟨fun i => (hcoords i).1, fun i => (hcoords i).2.le⟩
  have hw : ContinuousOn reciprocalDensity K := by
    unfold reciprocalDensity
    exact (continuousOn_const.div (continuous_apply 0).continuousOn
      (fun x hx => (hu.trans_le (hx.1 0)).ne')).mul
      (continuousOn_const.div (continuous_apply 1).continuousOn
        (fun x hx => (ht.trans_le (hx.1 1)).ne'))
  exact ((hf.continuousOn.mul hw).integrableOn_compact isCompact_Icc).mono_set hsub

private theorem integrate_affine_chord {ul ur tl tr : ℝ} (hu : 0 < ul) (ht : 0 < tl)
    (hu' : ul ≤ ur) (ht' : tl ≤ tr) (b cu ct : ℝ) :
    let mu := Real.log (ur / ul)
    let mt := Real.log (tr / tl)
    (∫ x in logPrimeBox ![ul, tl] ![ur, tr],
      (b + cu * (ur - x 0) + ct * (tr - x 1)) * reciprocalDensity x) =
      b * (mu * mt) + cu * ((ur * mu - (ur - ul)) * mt) +
        ct * (mu * (tr * mt - (tr - tl))) := by
  dsimp only
  let S := logPrimeBox ![ul, tl] ![ur, tr]
  have h0 : IntegrableOn (fun x => b * reciprocalDensity x) S :=
    integrableOn_mul_reciprocal hu ht continuous_const
  have h1 := integrableOn_mul_reciprocal (ur := ur) (tr := tr) hu ht
    (f := fun x => cu * (ur - x 0)) (by fun_prop)
  have h2 := integrableOn_mul_reciprocal (ur := ur) (tr := tr) hu ht
    (f := fun x => ct * (tr - x 1)) (by fun_prop)
  have hsplit : (∫ x in S, (b + cu * (ur - x 0) + ct * (tr - x 1)) * reciprocalDensity x) =
      ∫ x in S, (b * reciprocalDensity x + cu * ((ur - x 0) * reciprocalDensity x)) +
        ct * ((tr - x 1) * reciprocalDensity x) := by
    apply setIntegral_congr_fun (measurableSet_logPrimeBox _ _)
    intro x _
    ring
  have h1' : IntegrableOn (fun x => cu * ((ur - x 0) * reciprocalDensity x)) S := by
    simpa only [mul_assoc] using h1
  have h2' : IntegrableOn (fun x => ct * ((tr - x 1) * reciprocalDensity x)) S := by
    simpa only [mul_assoc] using h2
  have huMom : (∫ x in S, (ur - x 0) * reciprocalDensity x) =
      (ur * Real.log (ur / ul) - (ur - ul)) * Real.log (tr / tl) := by
    simp only [reciprocalDensity, ← mul_assoc]
    rw [show S = logPrimeBox ![ul, tl] ![ur, tr] from rfl,
      integral_rectangle_mul ul ur tl tr (fun u => (ur - u) * (1 / u)) (fun t => 1 / t),
      integral_shift_reciprocal hu hu', integral_one_div_Ico ht ht']
  have htMom : (∫ x in S, (tr - x 1) * reciprocalDensity x) =
      Real.log (ur / ul) * (tr * Real.log (tr / tl) - (tr - tl)) := by
    simp only [reciprocalDensity, mul_left_comm (tr - _)]
    rw [show S = logPrimeBox ![ul, tl] ![ur, tr] from rfl,
      integral_rectangle_mul ul ur tl tr (fun u => 1 / u) (fun t => (tr - t) * (1 / t)),
      integral_shift_reciprocal ht ht', integral_one_div_Ico hu hu']
  have hmass : (∫ x in S, reciprocalDensity x) = Real.log (ur / ul) * Real.log (tr / tl) := by
    unfold reciprocalDensity
    rw [show S = logPrimeBox ![ul, tl] ![ur, tr] from rfl, integral_rectangle_mul,
      integral_one_div_Ico hu hu', integral_one_div_Ico ht ht']
  rw [hsplit]
  calc
    _ = (∫ x in S, b * reciprocalDensity x + cu * ((ur - x 0) * reciprocalDensity x)) +
        ∫ x in S, ct * ((tr - x 1) * reciprocalDensity x) := integral_add (h0.add h1') h2'
    _ = ((∫ x in S, b * reciprocalDensity x) +
        ∫ x in S, cu * ((ur - x 0) * reciprocalDensity x)) +
        ∫ x in S, ct * ((tr - x 1) * reciprocalDensity x) := by
      rw [← integral_add h0 h1']
    _ = _ := by
      rw [integral_const_mul, integral_const_mul, integral_const_mul, hmass, huMom, htMom]

/-- The chord at the genuine residual corners and the installed H248
floor lower bound integrate to an explicit harmonic rectangle credit. -/
theorem manuscript_cell_chord_le {ul ur tl tr c k fl fh v : ℝ}
    (hu : 0 < ul) (ht : 0 < tl) (hu' : ul < ur) (ht' : tl < tr) (hk : 0 ≤ k)
    (hsub : logPrimeBox ![ul, tl] ![ur, tr] ⊆ manuscriptAdoptedDomain)
    (haff : ∀ x ∈ logPrimeBox ![ul, tl] ![ur, tr], residual x = c - k * x 1 - x 0)
    (hfl : fl ≤ lower ((c - k * tr - ur) / a))
    (hfh : fh ≤ lower ((c - k * tl - ul) / a))
    (hv : 0 ≤ v)
    (hfloor : ∀ x ∈ logPrimeBox ![ul, tl] ![ur, tr], v ≤ adoptedH248Floor (argument x))
    (hl : 2 * a ≤ c - k * tr - ur) :
    let lo := c - k * tr - ur
    let hi := c - k * tl - ul
    let mu := Real.log (ur / ul)
    let mt := Real.log (tr / tl)
    let slope := (4 / a) * (fh - fl) / (hi - lo)
    ((4 / a) * fl + 4 * v / hi) * (mu * mt) +
      slope * ((ur * mu - (ur - ul)) * mt) +
      (slope * k) * (mu * (tr * mt - (tr - tl))) ≤
        ∫ x in logPrimeBox ![ul, tl] ![ur, tr], manuscriptAdoptedKernel x := by
  let lo := c - k * tr - ur
  let hi := c - k * tl - ul
  let b := (4 / a) * fl + 4 * v / hi
  let slope := (4 / a) * (fh - fl) / (hi - lo)
  have ha : 0 < a := by norm_num [a]
  have hl : 2 * a ≤ lo := hl
  have hr : lo < hi := by
    have hm := mul_le_mul_of_nonneg_left ht'.le hk
    dsimp [lo, hi]
    linarith only [hu', hm]
  have hlpos : 0 < lo := (mul_pos (by norm_num) ha).trans_le hl
  have hi' : 0 < hi := hlpos.trans hr
  change b * (Real.log (ur / ul) * Real.log (tr / tl)) +
      slope * ((ur * Real.log (ur / ul) - (ur - ul)) * Real.log (tr / tl)) +
      (slope * k) * (Real.log (ur / ul) * (tr * Real.log (tr / tl) - (tr - tl))) ≤ _
  rw [← integrate_affine_chord hu ht hu'.le ht'.le b slope (slope * k)]
  have hiK := integrableOn_manuscriptAdoptedKernel.mono_set hsub
  have hiL := integrableOn_mul_reciprocal (ur := ur) (tr := tr) hu ht
    (f := fun x => b + slope * (ur - x 0) + slope * k * (tr - x 1)) (by fun_prop)
  apply setIntegral_mono_on hiL hiK (measurableSet_logPrimeBox _ _)
  intro x hx
  have hb := mem_logPrimeBox.mp hx
  have hxu : ul ≤ x 0 ∧ x 0 < ur := hb 0
  have hxt : tl ≤ x 1 ∧ x 1 < tr := hb 1
  have hRu : lo ≤ residual x := by
    rw [haff x hx]
    have htM := mul_le_mul_of_nonneg_left hxt.2.le hk
    dsimp [lo]
    linarith only [hxu.2, htM]
  have hRt : residual x ≤ hi := by
    rw [haff x hx]
    have htM := mul_le_mul_of_nonneg_left hxt.1 hk
    dsimp [hi]
    linarith only [hxu.1, htM]
  have hR := hlpos.trans_le hRu
  have hux := hu.trans_le hxu.1
  have htx := ht.trans_le hxt.1
  have hchord := normalized_lower_sieve_chord ((le_div_iff₀ ha).mpr hl)
    (div_lt_div_of_pos_right hr ha)
    (show argument x ∈ Icc (lo/a) (hi/a) from
      ⟨div_le_div_of_nonneg_right hRu ha.le, div_le_div_of_nonneg_right hRt ha.le⟩) hfl hfh
  have hD := hfloor x hx
  have htop : 4 * v / hi ≤ 4 * adoptedH248Floor (argument x) / residual x :=
    div_le_div₀ (mul_nonneg (by norm_num) (hv.trans hD))
      (mul_le_mul_of_nonneg_left hD (by norm_num)) hR hRt
  have hm := add_le_add (mul_le_mul_of_nonneg_left hchord (by positivity : 0 ≤ 4/a)) htop
  have hlin : b + slope * (ur - x 0) + slope * k * (tr - x 1) =
      (4/a) * (fl + (argument x - lo/a) / (hi/a - lo/a) * (fh - fl)) + 4*v/hi := by
    have hs : argument x - lo / a = ((ur - x 0) + k * (tr - x 1)) / a := by
      unfold argument
      rw [haff x hx]
      dsimp [lo]
      ring
    rw [hs, ← sub_div]
    dsimp [b, slope]
    field_simp [ha.ne', sub_ne_zero.mpr hr.ne', hi'.ne']
    ring
  rw [hlin]
  calc
    _ ≤ ((4/a) * lower (argument x) + 4 * adoptedH248Floor (argument x) / residual x) *
        reciprocalDensity x := mul_le_mul_of_nonneg_right hm (by unfold reciprocalDensity; positivity)
    _ = _ := by
      unfold manuscriptAdoptedKernel L reciprocalDensity
      have harg : argument x = residual x / a := rfl
      rw [harg]
      field_simp [ha.ne', hR.ne', hux.ne', htx.ne']

end
end ImbalancedChen.P5U6CausalLevelGeometry
