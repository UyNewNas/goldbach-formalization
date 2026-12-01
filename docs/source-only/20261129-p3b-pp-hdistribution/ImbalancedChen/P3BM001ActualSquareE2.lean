import ImbalancedChen.P3BM001ActualSquareCRT
import ImbalancedChen.P3BM001ActualSquareCRTPhase
import ImbalancedChen.Part3E3FixedDTransport
import Batteries.Tactic.OpenPrivate

/-!
The retained actual signed CRT sum in the normalization of the native E3
source. The full original coefficient, both frequency signs and the
square clean predicate are retained. There is no extra q coefficient.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset Filter
open scoped BigOperators FourierTransform SchwartzMap
open E1Finite
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (stdAddChar_norm)
open private reciprocalAt reciprocalAt_eq signedFrequency from ImbalancedChen.Part3E3FixedDTransport
open private mem_e1NonzeroFrequencies_floor from ImbalancedChen.Part3E1SameCutoffTail

private def actualE3Coefficient (a : MediumAtom) (d r s n₁ n₂ : ℕ) : ℂ :=
  actualDispersionLambda a d r * a.alpha n₁ *
    star (actualDispersionLambda a d s * a.alpha n₂)

private theorem actualE3_cleanGate_iff
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a) {q d r s n₁ n₂ : ℕ}
    (hq : q.Coprime a.residue.natAbs)
    (hr : actualDispersionLambda a d r ≠ 0) (hs : actualDispersionLambda a d s ≠ 0)
    {T H : ℝ} {h : ℤ} (hh0 : h ≠ 0) (hhH : |(h : ℝ)| ≤ H) :
    squareCRTActive T (q*d) r s n₁ n₂ ↔
      E3Finite.cleanGate d a.residue H T q r s n₁ n₂ h := by
  constructor
  · rintro ⟨⟨hRs,hα,hnear⟩,hn₁,hn₂,hmod⟩
    have hR := mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d r hr
    have hS := mediumAdmissible_literalLambda_coprime hAdm _ _ _ _ d s hs
    have hRa := hR.of_dvd_left (dvd_mul_left r d)
    have hSa := hS.of_dvd_left (dvd_mul_left s d)
    have hrs := (Nat.coprime_mul_iff_left.mp hRs).2
    have hScomp : s.Coprime (a.residue.natAbs*q*d*r) := by
      simpa only [Nat.mul_assoc] using hSa.mul_right hRs.symm
    refine ⟨hq,hRa.mul_right hrs,hScomp,hmod,?_,?_,?_,hh0,hhH⟩
    · simpa only [Nat.mul_assoc] using hα.mul_right hn₁
    · simpa only [Nat.mul_assoc] using hα.symm.mul_right hn₂
    · simpa only [nearBad,not_lt,abs_sub_comm] using hnear
  · rintro ⟨_,_,hs',hmod,hn₁,hn₂,hnear,_,_⟩
    have hScomp : s.Coprime (a.residue.natAbs*(q*d*r)) := by
      simpa only [Nat.mul_assoc] using hs'
    have h₁ : n₁.Coprime (n₂*(q*d*r)) := by simpa only [Nat.mul_assoc] using hn₁
    have h₂ : n₂.Coprime (n₁*(q*d*s)) := by simpa only [Nat.mul_assoc] using hn₂
    obtain ⟨hn₁₂,hn₁'⟩ := Nat.coprime_mul_iff_right.mp h₁
    refine ⟨⟨(Nat.coprime_mul_iff_right.mp hScomp).2.symm,hn₁₂,?_⟩,
      hn₁',(Nat.coprime_mul_iff_right.mp h₂).2,hmod⟩
    simpa only [nearBad,not_lt,abs_sub_comm] using hnear

private def actualE3PhysicalTerm (a : MediumAtom) (d q r s n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  (actualE3Coefficient a d r s n₁ n₂ / ((q*r*s : ℕ) : ℂ)) *
    (GevreyCutoff.cutoff ((q:ℝ)/a.Q1) : ℂ) *
    (𝓕 GevreyCutoff.cutoffSchwartz) ((h:ℝ)*a.V/((q:ℝ)*d*r*s)) *
    (reciprocalAt (q*d*r) (n₁*s) (a.residue*h) *
      reciprocalAt s (n₂*q*d*r) (a.residue*h))

private theorem actualSquareCRTMode_eq_E3PhysicalTerm
    (a : MediumAtom) {T : ℝ} {q d r s n₁ n₂ : ℕ} (h : ℤ)
    (hq : 0 < q) (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (hact : squareCRTActive T (q*d) r s n₁ n₂) :
    squareWeight a q d r s n₁ n₂ GevreyCutoff.cutoff *
      squareCRTMode a.V (q*d*r*s)
        (ComplexCRT.residue (q*d*r) (q*d*s) n₁ n₂ a.residue) h =
      (((a.V/(d:ℝ)) : ℝ) : ℂ) * actualE3PhysicalTerm a d q r s n₁ n₂ h := by
  have hM : 0 < q*d*r := Nat.mul_pos (Nat.mul_pos hq hd) hr
  have hL : 0 < q*d*r*s := Nat.mul_pos hM hs
  let _ : NeZero (q*d*r) := ⟨hM.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  have harg : a.V / ((q*d*r*s : ℕ):ℝ) * (h:ℝ) =
      (h:ℝ)*a.V/((q:ℝ)*d*r*s) := by
    push_cast
    ring
  rw [squareCRTMode,dif_pos hL]
  rw [squareCRT_stdAddChar_eq_reciprocal (q*d) r s n₁ n₂ a.residue h
    hact.1.1 hact.2.1 hact.2.2.1 hact.2.2.2]
  rw [harg]
  simp only [actualE3PhysicalTerm, actualE3Coefficient, squareWeight, reciprocalAt_eq]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_mul, Nat.mul_assoc]
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp [hq0,hd0,hr0,hs0]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- The actual signed nonzero finite CRT sum at a cutoff H, on the original
clean rows, using the established signed frequency carrier. -/
def actualSquareRetainedCRT (a : MediumAtom) (j k : ℕ) (T H : ℝ) : ℂ :=
  actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff T (fun L b =>
    ∑ h ∈ e1NonzeroFrequencies ⌊H⌋₊, squareCRTMode a.V L b h)

/-- The fixed-d E3 expression on the explicit original carriers, with the
native clean gate and the manuscript denominator q*r*s. -/
def actualSquareRetainedE3FixedD (a : MediumAtom) (d k : ℕ) (T H : ℝ) : ℂ :=
  ∑ q ∈ primitiveSmoothMajorantCarrier a,
    ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
        ∑ h ∈ e1NonzeroFrequencies ⌊H⌋₊,
          if E3Finite.cleanGate d a.residue H T q r s n₁ n₂ h then
            actualE3PhysicalTerm a d q r s n₁ n₂ h else 0

/-- Exact retained E2 normalization. The outer factor is V, and the
fixed-d contribution carries precisely the separate reciprocal d. -/
theorem actualSquareRetainedCRT_eq_E3FixedD
    (a : MediumAtom) (j k : ℕ) (T H : ℝ) (hH : 0 ≤ H)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    actualSquareRetainedCRT a j k T H =
      ∑ d ∈ dyadicCarrier j,
        (((a.V/(d:ℝ)) : ℝ) : ℂ) * actualSquareRetainedE3FixedD a d k T H := by
  unfold actualSquareRetainedCRT actualDyadicSquareCRTRows actualSquareRetainedE3FixedD
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun d hd => sum_congr rfl fun q hq =>
    sum_congr rfl fun r hr => sum_congr rfl fun s hs =>
    sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  by_cases hLamR : actualDispersionLambda a d r = 0
  · simp [squareWeight,actualE3PhysicalTerm,actualE3Coefficient,hLamR]
  by_cases hLamS : actualDispersionLambda a d s = 0
  · simp [squareWeight,actualE3PhysicalTerm,actualE3Coefficient,hLamS]
  have hqcop := (mem_filter.mp hq).2
  by_cases hact : squareCRTActive T (q*d) r s n₁ n₂
  · simp only [if_pos hact]
    apply sum_congr rfl
    intro h hh
    obtain ⟨hh0,hhH⟩ := (mem_e1NonzeroFrequencies_floor hH).mp hh
    rw [if_pos ((actualE3_cleanGate_iff hAdm hqcop hLamR hLamS hh0 hhH).mp hact)]
    exact actualSquareCRTMode_eq_E3PhysicalTerm a h
      (smoothMajorantCarrier_pos hAdm.2.2.1 (mem_filter.mp hq).1)
      (dyadicCarrier_pos hd) (dyadicCarrier_pos hr) (dyadicCarrier_pos hs) hact
  · rw [if_neg hact]
    symm
    apply sum_eq_zero
    intro h hh
    obtain ⟨hh0,hhH⟩ := (mem_e1NonzeroFrequencies_floor hH).mp hh
    rw [if_neg (fun hg => hact ((actualE3_cleanGate_iff hAdm hqcop hLamR hLamS hh0 hhH).mpr hg)),mul_zero]

/-- The complete nonzero CRT series before its absolute Fourier tail is paid. -/
def actualSquareFullCRTNonzero (a : MediumAtom) (j k : ℕ) (T : ℝ) : ℂ :=
  actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff T (fun L b =>
    ∑' h : ℤ, if h = 0 then 0 else squareCRTMode a.V L b h)

/-- The retained cutoff uses the actual fixed block widths, including the
uniform upper factor twenty for every physical CRT modulus. -/
def actualSquareE2Cutoff (a : MediumAtom) (j k : ℕ) : ℝ :=
  20*a.Q1*(2:ℝ)^j*((2:ℝ)^k)^2*(Real.log a.scale)^5/a.V

/-- The absolute mass of the actual clean CRT row weights. -/
def actualSquareCRTWeightMass (a : MediumAtom) (j k : ℕ) (T : ℝ) : ℝ :=
  ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
    ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier,
        if squareCRTActive T (q*d) r s n₁ n₂ then
          ‖squareWeight a q d r s n₁ n₂ GevreyCutoff.cutoff‖ else 0

private theorem squareCRTMode_sameCutoff_tail (K : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (V H : ℝ) (L : ℕ) (b : ℤ),
      0 < V → 0 < L → 0 ≤ H → Real.log X ^5 ≤ (V/(L:ℝ))*H →
      ‖(∑' h : ℤ, if h = 0 then 0 else squareCRTMode V L b h) -
        ∑ h ∈ e1NonzeroFrequencies ⌊H⌋₊, squareCRTMode V L b h‖ ≤
        8*X^(-(K:ℝ)) := by
  filter_upwards [sameCutoffMode_tail K] with X hX
  intro V H L b hV hL hH hwidth
  let _ : NeZero L := ⟨hL.ne'⟩
  let phase (h : ℤ) := ZMod.stdAddChar ((h : ZMod L) * (b : ZMod L))
  have hp (h : ℤ) : ‖phase h‖ ≤ 1 := (stdAddChar_norm _).le
  have hh := (hX (V/(L:ℝ)) H (div_pos hV (by exact_mod_cast hL)) hH
    hwidth phase hp).2
  have hmode (h : ℤ) :
      sameCutoffMode (V/(L:ℝ)) phase h = if h = 0 then 0 else squareCRTMode V L b h := by
    simp only [sameCutoffMode,squareCRTMode,dif_pos hL,phase]
  have hsum :
      (∑ h ∈ e1NonzeroFrequencies ⌊H⌋₊, if h = 0 then 0 else squareCRTMode V L b h) =
        ∑ h ∈ e1NonzeroFrequencies ⌊H⌋₊, squareCRTMode V L b h := by
    apply sum_congr rfl
    intro h hh
    exact if_neg ((mem_e1NonzeroFrequencies_floor hH).mp hh).1
  simp_rw [hmode] at hh
  rwa [hsum] at hh

private theorem actualSquareE2_cutoff_mesh
    (a : MediumAtom) {j k q d r s : ℕ}
    (hQ : 1 ≤ a.Q1) (hV : 0 < a.V) (hl : 0 ≤ Real.log a.scale)
    (hq : q ∈ primitiveSmoothMajorantCarrier a) (hd : d ∈ dyadicCarrier j)
    (hr : r ∈ dyadicCarrier k) (hs : s ∈ dyadicCarrier k) :
    Real.log a.scale ^5 ≤ (a.V/((q*d*r*s : ℕ):ℝ))*actualSquareE2Cutoff a j k := by
  have hq' := (mem_filter.mp hq).1
  have hq0 := smoothMajorantCarrier_pos hQ hq'
  have hL := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq0 (dyadicCarrier_pos hd))
    (dyadicCarrier_pos hr)) (dyadicCarrier_pos hs)
  have hL0 : 0 < ((q*d*r*s : ℕ):ℝ) := by exact_mod_cast hL
  have hqU : (q:ℝ) ≤ 5*a.Q1/2 := (smoothMajorantCarrier_bounds hQ hq').2
  have hdU : (d:ℝ) ≤ 2*(2:ℝ)^j := by
    simpa only [pow_succ,mul_comm] using (dyadicCarrier_real_bounds hd).2.le
  have hrU : (r:ℝ) ≤ 2*(2:ℝ)^k := by
    simpa only [pow_succ,mul_comm] using (dyadicCarrier_real_bounds hr).2.le
  have hsU : (s:ℝ) ≤ 2*(2:ℝ)^k := by
    simpa only [pow_succ,mul_comm] using (dyadicCarrier_real_bounds hs).2.le
  have hUpper : ((q*d*r*s : ℕ):ℝ) ≤ 20*a.Q1*(2:ℝ)^j*((2:ℝ)^k)^2 := by
    push_cast
    calc
      _ ≤ (5*a.Q1/2)*(2*(2:ℝ)^j)*(2*(2:ℝ)^k)*(2*(2:ℝ)^k) := by gcongr
      _ = _ := by ring
  calc
    _ = (a.V/((q*d*r*s : ℕ):ℝ)) *
        (((q*d*r*s : ℕ):ℝ)*(Real.log a.scale)^5/a.V) := by
      field_simp [hV.ne',hL0.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold actualSquareE2Cutoff
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hUpper (pow_nonneg hl _)) hV.le

/-- Uniform truncation of the entire actual CRT nonzero sum. The scalar
tail is paid at the physical modulus in every row, before taking the
absolute row-weight mass. -/
theorem exists_actualSquareFullCRTNonzero_retained_tail (K : ℕ) :
    ∃ X₀ : ℝ, ∀ {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom},
      MediumAdmissible B sigma kappa c0 a → X₀ ≤ a.scale →
      ∀ (j k : ℕ) (T : ℝ),
        ‖actualSquareFullCRTNonzero a j k T -
          actualSquareRetainedCRT a j k T (actualSquareE2Cutoff a j k)‖ ≤
          8*a.scale^(-(K:ℝ))*actualSquareCRTWeightMass a j k T := by
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp (squareCRTMode_sameCutoff_tail K)
  refine ⟨X₀,?_⟩
  intro B sigma kappa c0 a ha hscale j k T
  have hV := zero_lt_one.trans_le ha.2.1
  have hQ := ha.2.2.1
  have hx₁ : 1 ≤ a.scale := by
    unfold MediumAtom.scale
    exact one_le_mul_of_one_le_of_one_le ha.1 ha.2.1
  have hlog := Real.log_nonneg hx₁
  have hh0 : 0 ≤ actualSquareE2Cutoff a j k := by unfold actualSquareE2Cutoff; positivity
  unfold actualSquareFullCRTNonzero actualSquareRetainedCRT
    actualDyadicSquareCRTRows actualSquareCRTWeightMass
  simp only [←sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun n₁ _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun n₂ _ => ?_)
  by_cases hact : squareCRTActive T (q*d) r s n₁ n₂
  · let L := q*d*r*s
    have hL : 0 < L := Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (smoothMajorantCarrier_pos hQ (mem_filter.mp hq).1) (dyadicCarrier_pos hd))
      (dyadicCarrier_pos hr)) (dyadicCarrier_pos hs)
    have hm := actualSquareE2_cutoff_mesh a hQ hV hlog hq hd hr hs
    have ht := hX₀ a.scale hscale a.V (actualSquareE2Cutoff a j k) L
      (ComplexCRT.residue (q*d*r) (q*d*s) n₁ n₂ a.residue) hV hL hh0 hm
    rw [if_pos hact,if_pos hact,if_pos hact,←mul_sum,←mul_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (mul_comm _ _)
  · simp [hact]

/-- Positive coordinate endpoints for the native E3 rectangle. The last
coordinate is the natural offset of the signed frequency. -/
def actualSquareE3BoxLo (a : MediumAtom) (k : ℕ) : E2GridIndex → ℕ :=
  Sum.elim ![⌈a.Q1/2⌉₊,2^k,2^k,⌈a.U⌉₊] (fun _ => 0)

/-- The rectangle keeps all natural positions before the original q,
alpha, clean and signed-frequency gates are applied. -/
def actualSquareE3BoxHi (a : MediumAtom) (k : ℕ) (H : ℝ) : E2GridIndex → ℕ :=
  Sum.elim ![⌊5*a.Q1/2⌋₊,2^(k+1)-1,2^(k+1)-1,⌊2*a.U⌋₊] (fun _ => 2*⌊H⌋₊)

private abbrev squareE3Tuple := ℕ × ℕ × ℕ × ℕ × ℕ

private def squareE3Index (v : squareE3Tuple) : E2GridIndex → ℕ :=
  Sum.elim ![v.1,v.2.1,v.2.2.1,v.2.2.2.1] (fun _ => v.2.2.2.2)

private theorem squareE3_dyadicCarrier_Icc (k : ℕ) :
    dyadicCarrier k = Icc (2^k) (2^(k+1)-1) := by
  ext n
  simp only [dyadicCarrier, mem_Icc, mem_Ico]
  have : 0 < (2:ℕ)^(k+1) := by positivity
  omega

private theorem actualSquareE3_rectangle_sum
    (a : MediumAtom) (k : ℕ) (H : ℝ) (f : (E2GridIndex → ℕ) → ℂ) :
    (∑ x ∈ RectangularAbel.rectangle (actualSquareE3BoxLo a k) (actualSquareE3BoxHi a k H),
      f x) =
      ∑ q ∈ smoothMajorantCarrier a.Q1, ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
        ∑ n ∈ factorCarrier a.U, ∑ i ∈ Icc 0 (2*⌊H⌋₊),
          f (squareE3Index (q,r,s,n,i)) := by
  let G : Finset squareE3Tuple := smoothMajorantCarrier a.Q1 ×ˢ
    (dyadicCarrier k ×ˢ (dyadicCarrier k ×ˢ (factorCarrier a.U ×ˢ Icc 0 (2*⌊H⌋₊))))
  have himage : G.image squareE3Index =
      RectangularAbel.rectangle (actualSquareE3BoxLo a k) (actualSquareE3BoxHi a k H) := by
    ext x
    rw [mem_image,RectangularAbel.mem_rectangle]
    constructor
    · rintro ⟨⟨q,r,s,n,j⟩,ht,rfl⟩
      simp only [G,mem_product] at ht
      obtain ⟨hq,hr,hs,hn,hj⟩ := ht
      rw [squareE3_dyadicCarrier_Icc] at hr hs
      have hcoord (i : E2GridIndex) :
          squareE3Index (q,r,s,n,j) i ∈ Icc (actualSquareE3BoxLo a k i) (actualSquareE3BoxHi a k H i) := by
        rcases i with i | i
        · fin_cases i
          · simpa [squareE3Index,actualSquareE3BoxLo,actualSquareE3BoxHi,smoothMajorantCarrier] using hq
          · simpa [squareE3Index,actualSquareE3BoxLo,actualSquareE3BoxHi] using hr
          · simpa [squareE3Index,actualSquareE3BoxLo,actualSquareE3BoxHi] using hs
          · simpa [squareE3Index,actualSquareE3BoxLo,actualSquareE3BoxHi,factorCarrier] using hn
        · simpa [squareE3Index,actualSquareE3BoxLo,actualSquareE3BoxHi] using hj
      exact ⟨fun i => (mem_Icc.mp (hcoord i)).1, fun i => (mem_Icc.mp (hcoord i)).2⟩
    · intro hx
      have hcoord (i : E2GridIndex) :
          x i ∈ Icc (actualSquareE3BoxLo a k i) (actualSquareE3BoxHi a k H i) :=
        mem_Icc.mpr ⟨hx.1 i,hx.2 i⟩
      let t : squareE3Tuple :=
        (x (.inl 0),x (.inl 1),x (.inl 2),x (.inl 3),x (.inr ()))
      refine ⟨t, ?_, ?_⟩
      · simp only [G,mem_product,t,squareE3_dyadicCarrier_Icc]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simpa [actualSquareE3BoxLo,actualSquareE3BoxHi,smoothMajorantCarrier] using hcoord (.inl 0)
        · simpa [actualSquareE3BoxLo,actualSquareE3BoxHi] using hcoord (.inl 1)
        · simpa [actualSquareE3BoxLo,actualSquareE3BoxHi] using hcoord (.inl 2)
        · simpa [actualSquareE3BoxLo,actualSquareE3BoxHi,factorCarrier] using hcoord (.inl 3)
        · simpa [actualSquareE3BoxLo,actualSquareE3BoxHi] using hcoord (.inr ())
      · funext i
        rcases i with i | ⟨⟩
        · fin_cases i <;> rfl
        · rfl
  rw [←himage,sum_image]
  · simp only [G,sum_product]
  · intro v _ w _ he
    exact Prod.ext (congrArg (fun f => f (.inl 0)) he)
      (Prod.ext (congrArg (fun f => f (.inl 1)) he)
        (Prod.ext (congrArg (fun f => f (.inl 2)) he)
          (Prod.ext (congrArg (fun f => f (.inl 3)) he)
            (congrArg (fun f => f (.inr ())) he))))

/-- The native coefficient on the actual rectangle has just the original
two Lambda and alpha slots. The original interval test remains a mask. -/
def actualSquareE3BoxCoefficient
    (a : MediumAtom) (d : ℕ) (x : E2GridIndex → ℕ) (n₂ : ℕ) : ℂ :=
  if x (.inl 3) ∈ a.alphaCarrier then
    actualE3Coefficient a d (x (.inl 1)) (x (.inl 2)) (x (.inl 3)) n₂
  else 0

private def actualE3GatedTerm
    (a : MediumAtom) (d q r s n₁ n₂ : ℕ) (T H : ℝ) (h : ℤ) : ℂ :=
  if E3Finite.cleanGate d a.residue H T q r s n₁ n₂ h then
    actualE3PhysicalTerm a d q r s n₁ n₂ h else 0

private theorem actualE3GatedTerm_signed_offsets
    (a : MediumAtom) (d q r s n₁ n₂ : ℕ) (T H : ℝ) :
    (∑ h ∈ e1NonzeroFrequencies ⌊H⌋₊, actualE3GatedTerm a d q r s n₁ n₂ T H h) =
      ∑ i ∈ Icc 0 (2*⌊H⌋₊),
        actualE3GatedTerm a d q r s n₁ n₂ T H (-(⌊H⌋₊:ℤ)+(i:ℤ)) := by
  let J := ⌊H⌋₊
  let F := actualE3GatedTerm a d q r s n₁ n₂ T H
  have hhi : -(J:ℤ)+((2*J:ℕ):ℤ) = (J:ℤ) := by push_cast; ring
  have hs := E3Finite.sum_offset_eq_signed_Icc (-(J:ℤ)) 0 (2*J) F
  have hs' : (∑ i ∈ Icc 0 (2*J), F (-(J:ℤ)+(i:ℤ))) =
      ∑ h ∈ Icc (-(J:ℤ)) (J:ℤ), F h := by
    simpa only [Int.natCast_zero,add_zero,hhi] using hs
  change (∑ h ∈ e1NonzeroFrequencies J, F h) = _
  rw [hs']
  unfold e1NonzeroFrequencies
  refine sum_subset (erase_subset _ _) ?_
  intro h hh hnot
  have hh0 : h = 0 := by
    by_contra hn
    exact hnot (mem_erase.mpr ⟨hn,hh⟩)
  subst h
  simp [F,actualE3GatedTerm,E3Finite.cleanGate]

/-- The retained fixed-d sum is literally the existing native E3 source.
The second alpha sum remains inside each five-coordinate cell. -/
theorem actualSquareRetainedE3FixedD_eq_nativeSource
    (a : MediumAtom) (d k : ℕ) (T H : ℝ) :
    actualSquareRetainedE3FixedD a d k T H =
      E3Finite.source (actualSquareE3BoxLo a k) (actualSquareE3BoxHi a k H)
        a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) a.Q1 a.V H T
        (⇑GevreyCutoff.cutoffSchwartz) (⇑(𝓕 GevreyCutoff.cutoffSchwartz : 𝓢(ℝ, ℂ)))
        (actualSquareE3BoxCoefficient a d) := by
  let J := ⌊H⌋₊
  have hsource :
      E3Finite.source (actualSquareE3BoxLo a k) (actualSquareE3BoxHi a k H)
        a.alphaCarrier d a.residue (-(J:ℤ)) a.Q1 a.V H T
        (⇑GevreyCutoff.cutoffSchwartz) (⇑(𝓕 GevreyCutoff.cutoffSchwartz : 𝓢(ℝ, ℂ)))
        (actualSquareE3BoxCoefficient a d) =
      ∑ q ∈ smoothMajorantCarrier a.Q1, ∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
        ∑ n₁ ∈ factorCarrier a.U, ∑ i ∈ Icc 0 (2*J), ∑ n₂ ∈ a.alphaCarrier,
          if n₁ ∈ a.alphaCarrier then
            actualE3GatedTerm a d q r s n₁ n₂ T H (-(J:ℤ)+(i:ℤ)) else 0 := by
    rw [E3Finite.source, actualSquareE3_rectangle_sum]
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
      sum_congr rfl fun n₁ _ => sum_congr rfl fun i _ => sum_congr rfl fun n₂ _ => ?_
    let h : ℤ := -(J:ℤ)+(i:ℤ)
    change
      (if E3Finite.cleanGate d a.residue H T q r s n₁ n₂ h then
        ((if n₁ ∈ a.alphaCarrier then actualE3Coefficient a d r s n₁ n₂ else 0) /
          ((q*r*s:ℕ):ℂ)) *
          GevreyCutoff.cutoffSchwartz ((q:ℝ)/a.Q1) *
          (𝓕 GevreyCutoff.cutoffSchwartz) ((h:ℝ)*a.V/((q:ℝ)*d*r*s)) *
          (reciprocalAt (q*d*r) (n₁*s) (a.residue*h) *
            reciprocalAt s (n₂*q*d*r) (a.residue*h))
        else 0) =
        if n₁ ∈ a.alphaCarrier then actualE3GatedTerm a d q r s n₁ n₂ T H h else 0
    by_cases hn : n₁ ∈ a.alphaCarrier
    · simp only [if_pos hn,actualE3GatedTerm,actualE3PhysicalTerm]
      rfl
    · simp [hn]
  rw [hsource]
  unfold actualSquareRetainedE3FixedD primitiveSmoothMajorantCarrier
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hq : q.Coprime a.residue.natAbs
  · rw [if_pos hq]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    let F (n₁ : ℕ) := ∑ n₂ ∈ a.alphaCarrier, ∑ h ∈ e1NonzeroFrequencies J,
      actualE3GatedTerm a d q r s n₁ n₂ T H h
    have hsub : a.alphaCarrier ⊆ factorCarrier a.U := filter_subset _ _
    have hF : (∑ n₁ ∈ a.alphaCarrier, F n₁) =
        ∑ n₁ ∈ factorCarrier a.U, if n₁ ∈ a.alphaCarrier then F n₁ else 0 := by
      rw [←sum_filter]
      have hf : (factorCarrier a.U).filter (fun n => n ∈ a.alphaCarrier) = a.alphaCarrier := by
        ext n
        exact mem_filter.trans ⟨And.right,fun hn => ⟨hsub hn,hn⟩⟩
      rw [hf]
    change (∑ n₁ ∈ a.alphaCarrier, F n₁) = _
    rw [hF]
    apply sum_congr rfl
    intro n₁ _
    by_cases hn : n₁ ∈ a.alphaCarrier
    · simp only [if_pos hn,F]
      rw [sum_comm (s := Icc 0 (2*J)) (t := a.alphaCarrier)]
      exact sum_congr rfl fun n₂ _ => actualE3GatedTerm_signed_offsets a d q r s n₁ n₂ T H
    · simp [hn]
  · simp [hq,actualE3GatedTerm,E3Finite.cleanGate]

/-- The retained signed CRT sum after the native reciprocity and exact
rectangular transport. Its inner finite objects are the existing bare
coefficient and its physical smooth weight. -/
theorem actualSquareRetainedCRT_eq_nativeWeightedRectangles
    (a : MediumAtom) (j k : ℕ) (T H : ℝ) (hH : 0 ≤ H)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    actualSquareRetainedCRT a j k T H =
      ∑ d ∈ dyadicCarrier j, (((a.V/(d:ℝ)) : ℝ) : ℂ) *
        ∑ x ∈ RectangularAbel.rectangle (actualSquareE3BoxLo a k) (actualSquareE3BoxHi a k H),
          E3Finite.bareCoefficient a.alphaCarrier d a.residue (-(⌊H⌋₊:ℤ)) H T
              (actualSquareE3BoxCoefficient a d) x *
            e2PhysicalGridWeight (⇑GevreyCutoff.cutoffSchwartz)
              (⇑(𝓕 GevreyCutoff.cutoffSchwartz : 𝓢(ℝ, ℂ))) a.Q1 a.V d a.residue (-(⌊H⌋₊:ℤ)) x := by
  rw [actualSquareRetainedCRT_eq_E3FixedD a j k T H hH hAdm]
  have hQ := hAdm.2.2.1
  have hU := hAdm.1
  have hlo : ∀ i : Fin 4, 0 < actualSquareE3BoxLo a k (.inl i) := by
    intro i
    fin_cases i
    · change 0 < ⌈a.Q1/2⌉₊
      have h := Nat.le_ceil (a.Q1/2)
      exact_mod_cast (show (0:ℝ) < (⌈a.Q1/2⌉₊ : ℝ) by linarith)
    · change 0 < (2:ℕ)^k
      positivity
    · change 0 < (2:ℕ)^k
      positivity
    · change 0 < ⌈a.U⌉₊
      have h := Nat.le_ceil a.U
      exact_mod_cast (show (0:ℝ) < (⌈a.U⌉₊ : ℝ) by linarith)
  apply sum_congr rfl
  intro d hd
  rw [actualSquareRetainedE3FixedD_eq_nativeSource]
  rw [E3Finite.source_eq_weighted_rectangle _ _ _ _ _ _ _ _ _ _ _ _ _
    (dyadicCarrier_pos hd) hlo]

end
end ImbalancedChen.Part3.M001
