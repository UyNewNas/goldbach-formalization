import ImbalancedChen.P3BM001BDHHighWeight

/-! ana:filtered-BDH low-conductor sum. The local finite auxiliary SW
expression is precisely MediumAtom.auxSWError on its original alpha
carrier. The finite character descent from the existing shared-first-
factor SW proof is specialized here to the manuscript's common ell;
the full nonunit sieve r*ell remains in the auxiliary parameter. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def finiteAuxSWError (S : Finset ℕ) (alpha : ℕ→ℂ) (k f b : ℕ) : ℂ :=
  (∑ n∈S,if Nat.ModEq f n b ∧ n.Coprime k then alpha n else 0) -
  (∑ n∈S,if n.Coprime (k*f) then alpha n else 0)/(f.totient:ℂ)

private theorem bdhAmplitude_changeLevel_absorb
    (S : Finset ℕ) (alpha : ℕ→ℂ) (k : ℕ) {f delta : ℕ} (hfd : f ∣ delta)
    (psi : DirichletCharacter ℂ f) :
    bdhAmplitude S alpha k delta
        (DirichletCharacter.changeLevel hfd psi) =
      ∑ n ∈ S,
        if n.Coprime (k * delta) then alpha n * star (psi (n : ZMod f)) else 0 := by
  unfold bdhAmplitude
  apply Finset.sum_congr rfl
  intro n _
  by_cases hnd : n.Coprime delta
  · have he : (DirichletCharacter.changeLevel hfd psi) (n : ZMod delta) =
        psi (n : ZMod f) := by
      simpa only [Int.cast_natCast] using
        (DirichletCharacter.changeLevel_eq_cast_of_dvd' psi hfd
          (Nat.isCoprime_iff_coprime.mpr hnd))
    rw [he]
    by_cases hnk : n.Coprime k
    · rw [if_pos hnk, if_pos (hnk.mul_right hnd)]
    · have hnK : ¬n.Coprime (k * delta) :=
        fun h => hnk (Nat.coprime_mul_iff_right.mp h).1
      rw [if_neg hnk, if_neg hnK]
  · have hnu : ¬IsUnit (n : ZMod delta) :=
      fun h => hnd ((ZMod.isUnit_iff_coprime n delta).mp h)
    have hnK : ¬n.Coprime (k * delta) :=
      fun h => hnd (Nat.coprime_mul_iff_right.mp h).2
    rw [MulChar.map_nonunit _ hnu, star_zero, mul_zero, if_neg hnK]
    exact ite_self 0

/-- The principal AP center cancels against a nonprincipal character. -/
private theorem character_auxSW_expansion
    (S : Finset ℕ) (alpha : ℕ→ℂ) (K : ℕ) {f : ℕ} [NeZero f]
    (psi : DirichletCharacter ℂ f) (hpsi : psi ≠ 1) :
    (∑ n ∈ S,
      if n.Coprime K then alpha n * star (psi (n : ZMod f)) else 0) =
        ∑ b : ZMod f, star (psi b) * finiteAuxSWError S alpha K f b.val := by
  have hsum : (∑ b : ZMod f, star (psi b)) = 0 := by
    rw [← star_sum, MulChar.sum_eq_zero_of_ne_one hpsi, star_zero]
  let center : ℂ := (∑ n ∈ S,
    if n.Coprime (K * f) then alpha n else 0) / (f.totient : ℂ)
  have hcenter : (∑ b : ZMod f, star (psi b) * center) = 0 := by
    rw [← Finset.sum_mul, hsum, zero_mul]
  symm
  change (∑ b : ZMod f, star (psi b) *
    ((∑ n ∈ S,
      if Nat.ModEq f n b.val ∧ n.Coprime K then alpha n else 0) - center)) = _
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hcenter, sub_zero]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Coprime K
  · rw [if_pos hn]
    calc
      _ = star (psi (n : ZMod f)) * alpha n := by
        rw [Finset.sum_eq_single (n : ZMod f)]
        · have hm : Nat.ModEq f n (n : ZMod f).val := by
            apply (ZMod.natCast_eq_natCast_iff n (n : ZMod f).val f).mp
            exact (ZMod.natCast_zmod_val (n : ZMod f)).symm
          have hgate : Nat.ModEq f n (n : ZMod f).val ∧ n.Coprime K := ⟨hm, hn⟩
          rw [if_pos hgate]
        · intro b _ hne
          have hm : ¬Nat.ModEq f n b.val := by
            intro h
            have he := (ZMod.natCast_eq_natCast_iff n b.val f).mpr h
            rw [ZMod.natCast_zmod_val] at he
            exact hne he.symm
          have hgate : ¬(Nat.ModEq f n b.val ∧ n.Coprime K) := fun h => hm h.1
          rw [if_neg hgate, mul_zero]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      _ = _ := mul_comm _ _
  · simp only [hn, and_false, if_false, mul_zero, Finset.sum_const_zero]

private theorem bdhAmplitude_changeLevel_eq_auxSW
    (S : Finset ℕ) (alpha : ℕ→ℂ) (k : ℕ) {f delta : ℕ} [NeZero f]
    (hfd : f ∣ delta) (psi : DirichletCharacter ℂ f) (hpsi : psi ≠ 1) :
    bdhAmplitude S alpha k delta
        (DirichletCharacter.changeLevel hfd psi) =
      ∑ b : ZMod f, star (psi b) * finiteAuxSWError S alpha (k * delta) f b.val := by
  rw [bdhAmplitude_changeLevel_absorb S alpha k hfd psi]
  exact character_auxSW_expansion S alpha (k * delta) psi hpsi

/-- A finite norm budget, retaining the full level inside the SW parameter. -/
private theorem bdhAmplitude_norm_le_conductor
    (S : Finset ℕ) (alpha : ℕ→ℂ) (k : ℕ) {delta : ℕ} (hdelta : 0 < delta)
    (chi : DirichletCharacter ℂ delta) (hchi : chi ≠ 1)
    {E : ℝ} (hE : 0 ≤ E)
    (herr : ∀ b : ℕ, b.Coprime chi.conductor →
      ‖finiteAuxSWError S alpha (k * delta) chi.conductor b‖ ≤ E) :
    ‖bdhAmplitude S alpha k delta chi‖ ≤
      (chi.conductor : ℝ) * E := by
  let : NeZero delta := ⟨hdelta.ne'⟩
  let : NeZero chi.conductor := ⟨chi.conductor_ne_zero⟩
  have hpsi : chi.primitiveCharacter ≠ 1 := by
    intro he
    apply hchi
    rw [← chi.changeLevel_primitiveCharacter, he, map_one]
  have heq : bdhAmplitude S alpha k delta chi =
      ∑ b : ZMod chi.conductor,
        star (chi.primitiveCharacter b) * finiteAuxSWError S alpha (k * delta) chi.conductor b.val := by
    simpa only [chi.changeLevel_primitiveCharacter] using
      bdhAmplitude_changeLevel_eq_auxSW S alpha k chi.conductor_dvd_level
        chi.primitiveCharacter hpsi
  rw [heq]
  calc
    _ ≤ ∑ b : ZMod chi.conductor,
        ‖star (chi.primitiveCharacter b) * finiteAuxSWError S alpha (k * delta) chi.conductor b.val‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _b : ZMod chi.conductor, E := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : IsUnit b
      · have hb' : b.val.Coprime chi.conductor := by
          apply (ZMod.isUnit_iff_coprime b.val chi.conductor).mp
          simpa only [ZMod.natCast_zmod_val] using hb
        calc
          _ = ‖chi.primitiveCharacter b‖ *
              ‖finiteAuxSWError S alpha (k * delta) chi.conductor b.val‖ := by
            rw [norm_mul, norm_star]
          _ ≤ 1 * E := mul_le_mul (chi.primitiveCharacter.norm_le_one b)
            (herr b.val hb') (norm_nonneg _) (by norm_num)
          _ = E := one_mul E
      · rw [chi.primitiveCharacter.map_nonunit hb, star_zero, zero_mul, norm_zero]
        exact hE
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card]


private theorem card_low_conductor_le {delta r : ℕ} (hdelta : 0 < delta) :
    ((Finset.univ : Finset (DirichletCharacter ℂ delta)).filter
      (fun chi => chi.conductor ≤ r)).card ≤ r * r := by
  classical
  let : NeZero delta := ⟨hdelta.ne'⟩
  let low : Finset (DirichletCharacter ℂ delta) :=
    Finset.univ.filter (fun chi => chi.conductor ≤ r)
  let lifted : ℕ → Finset (DirichletCharacter ℂ delta) := fun f =>
    if hfd : f ∣ delta then
      (Finset.univ : Finset (DirichletCharacter ℂ f)).image
        (fun psi => DirichletCharacter.changeLevel hfd psi)
    else ∅
  have hcover : low ⊆ (Finset.Icc 1 r).biUnion lifted := by
    intro chi hchi
    have hbound : chi.conductor ≤ r := (Finset.mem_filter.mp hchi).2
    apply Finset.mem_biUnion.mpr
    refine ⟨chi.conductor, Finset.mem_Icc.mpr ⟨?_, hbound⟩, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr chi.conductor_ne_zero
    · dsimp only [lifted]
      rw [dif_pos chi.conductor_dvd_level]
      exact Finset.mem_image.mpr
        ⟨chi.primitiveCharacter, Finset.mem_univ _, chi.changeLevel_primitiveCharacter⟩
  have hlifted : ∀ f ∈ Finset.Icc 1 r, (lifted f).card ≤ r := by
    intro f hf
    obtain ⟨hfpos, hfr⟩ := Finset.mem_Icc.mp hf
    let : NeZero f := ⟨by omega⟩
    have hexp : Monoid.exponent (ZMod f)ˣ ≠ 0 := Monoid.exponent_ne_zero.mpr
      (Monoid.ExponentExists.of_finite (G := (ZMod f)ˣ))
    let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod f)ˣ) := by
      let : NeZero (Monoid.exponent (ZMod f)ˣ) := ⟨hexp⟩
      refine { prim := ?_, cyc := ?_ }
      · exact ⟨Complex.exp (2 * Real.pi * Complex.I /
          (Monoid.exponent (ZMod f)ˣ : ℂ)),
          Complex.isPrimitiveRoot_exp (Monoid.exponent (ZMod f)ˣ) hexp⟩
      · infer_instance
    by_cases hfd : f ∣ delta
    · dsimp only [lifted]
      rw [dif_pos hfd]
      calc
        _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ f)).card :=
          Finset.card_image_le
        _ = Nat.card (DirichletCharacter ℂ f) := by
          rw [Finset.card_univ, Nat.card_eq_fintype_card]
        _ = f.totient :=
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
        _ ≤ f := Nat.totient_le f
        _ ≤ r := hfr
    · dsimp only [lifted]
      rw [dif_neg hfd, Finset.card_empty]
      exact Nat.zero_le r
  calc
    _ = low.card := rfl
    _ ≤ ((Finset.Icc 1 r).biUnion lifted).card := Finset.card_le_card hcover
    _ ≤ ∑ f ∈ Finset.Icc 1 r, (lifted f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ Finset.Icc 1 r, r := Finset.sum_le_sum hlifted
    _ = (Finset.Icc 1 r).card * r := Finset.sum_const_nat (fun _ _ => rfl)
    _ = r * r := by simp only [Nat.card_Icc, Nat.add_sub_cancel]


end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private abbrev tauL (n : ℕ) : ℝ := (n.divisors.card:ℝ)

def bdhLowEnergy (S : Finset ℕ) (alpha : ℕ→ℂ) (r ell R : ℕ) : ℝ :=
  (∑ chi∈((univ : Finset (DirichletCharacter ℂ ell)).erase 1).filter
      (fun chi=>chi.conductor≤R),‖bdhAmplitude S alpha r ell chi‖^2)/(ell.totient:ℝ)

private theorem tauL_mul (r ell : ℕ) : tauL (r*ell)≤tauL r*tauL ell := by
  unfold tauL
  rw [Nat.divisors_mul]
  exact_mod_cast (Finset.card_mul_le (s:=r.divisors) (t:=ell.divisors))

/-- Pointwise bound from auxiliary SW at precisely the full inducing
sieve r*ell. The SW error must be uniform over the reduced classes,
including the auxiliary nonunit mask. -/
theorem bdhAmplitude_lowConductor_le (S : Finset ℕ) (alpha : ℕ→ℂ)
    (r ell R C0 : ℕ) (hell : 0<ell) (hr : 0<r) (E : ℝ) (hE : 0≤E)
    (hSW : ∀ k f b : ℕ,0<k → 0<f → f≤R → b.Coprime f →
      ‖finiteAuxSWError S alpha k f b‖≤E*tauL k^C0)
    (chi : DirichletCharacter ℂ ell) (hchi : chi≠1) (hc : chi.conductor≤R) :
    ‖bdhAmplitude S alpha r ell chi‖≤
      (R:ℝ)*E*tauL r^C0*tauL ell^C0 := by
  let : NeZero ell := ⟨hell.ne'⟩
  have hh := bdhAmplitude_norm_le_conductor S alpha r hell chi hchi
    (E:=E*tauL (r*ell)^C0) (by positivity)
    (fun b hb=>hSW (r*ell) chi.conductor b (Nat.mul_pos hr hell)
      (Nat.pos_of_ne_zero chi.conductor_ne_zero) hc hb)
  have hτ := pow_le_pow_left₀ (by positivity : 0≤tauL (r*ell)) (tauL_mul r ell) C0
  rw [mul_pow] at hτ
  calc
    _ ≤ (chi.conductor:ℝ)*(E*tauL (r*ell)^C0) := hh
    _ ≤ (R:ℝ)*(E*(tauL r^C0*tauL ell^C0)) := by
      gcongr
    _ = _ := by ring

/-- Sum the actual low conductor energy, retaining phi(ell)^(-1).
The entire auxiliary divisor cost is averaged with a fixed moment.
The bound is deliberately polynomial in the logarithmic cutoff R;
the SW exponent can be chosen after R's exponent. -/
theorem bdhLowEnergy_sum_le (S : Finset ℕ) (alpha : ℕ→ℂ)
    (r H R C0 : ℕ) (hr : 0<r) (hH : 0<H) (E : ℝ) (hE : 0≤E)
    (hSW : ∀ k f b : ℕ,0<k → 0<f → f≤R → b.Coprime f →
      ‖finiteAuxSWError S alpha k f b‖≤E*tauL k^C0) :
    (∑ ell∈Icc 1 H,bdhLowEnergy S alpha r ell R)≤
      (R:ℝ)^4*E^2*tauL r^(2*C0)*(1+Real.log (H:ℝ))^(2^(2*C0+1)) := by
  let K := (R:ℝ)^4*E^2*tauL r^(2*C0)
  have hK : 0≤K := by dsimp [K]; positivity
  have hpoint (ell : ℕ) (hell : 0<ell) :
      bdhLowEnergy S alpha r ell R≤K*(tauL ell^(2*C0+1)/(ell:ℝ)) := by
    let C := ((univ : Finset (DirichletCharacter ℂ ell)).erase 1).filter (fun chi=>chi.conductor≤R)
    have hc : C.card≤R*R := (card_le_card (by
      intro chi hchi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hchi).2⟩)).trans
        (card_low_conductor_le hell)
    have hcR : (C.card:ℝ)≤(R:ℝ)^2 := by exact_mod_cast (show C.card≤R^2 by simpa only [pow_two] using hc)
    let M := (R:ℝ)*E*tauL r^C0*tauL ell^C0
    have hM : 0≤M := by dsimp [M]; positivity
    have hs : (∑ chi∈C,‖bdhAmplitude S alpha r ell chi‖^2)≤(R:ℝ)^2*M^2 := by
      calc
        _ ≤ ∑ chi∈C,M^2 := by
          apply sum_le_sum
          intro chi hchi
          exact pow_le_pow_left₀ (norm_nonneg _)
            (bdhAmplitude_lowConductor_le S alpha r ell R C0 hell hr E hE hSW chi
              (mem_erase.mp (mem_filter.mp hchi).1).1 (mem_filter.mp hchi).2) 2
        _ = (C.card:ℝ)*M^2 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcR (sq_nonneg _)
    have he : (0:ℝ)<ell := by exact_mod_cast hell
    have hp : (0:ℝ)<ell.totient := by exact_mod_cast Nat.totient_pos.mpr hell
    have ht : (ell:ℝ)≤(ell.totient:ℝ)*tauL ell := by
      have hh := le_totient_mul_fouvryTau_two ell
      rw [fouvryTau_two] at hh
      exact_mod_cast hh
    have hrec : 1/(ell.totient:ℝ)≤tauL ell/(ell:ℝ) := by
      apply (div_le_div_iff₀ hp he).mpr
      nlinarith only [ht]
    change (∑ chi∈C,‖bdhAmplitude S alpha r ell chi‖^2)/(ell.totient:ℝ)≤_
    calc
      _ ≤ ((R:ℝ)^2*M^2)/(ell.totient:ℝ) := div_le_div_of_nonneg_right hs hp.le
      _ = ((R:ℝ)^2*M^2)*(1/(ell.totient:ℝ)) := by ring
      _ ≤ ((R:ℝ)^2*M^2)*(tauL ell/(ell:ℝ)) := mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = _ := by
        dsimp [M,K]
        rw [pow_add,pow_one,pow_mul,pow_mul]
        ring
  calc
    _ ≤ ∑ ell∈Icc 1 H,K*(tauL ell^(2*C0+1)/(ell:ℝ)) :=
      sum_le_sum (fun ell he=>hpoint ell (mem_Icc.mp he).1)
    _ = K*∑ ell∈Icc 1 H,tauL ell^(2*C0+1)/(ell:ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      have hI : Icc 1 H=Ioc 0 H := by ext n; simp only [mem_Icc,mem_Ioc]; omega
      rw [hI]
      calc
        _ ≤ ∑ ell∈Ioc 0 H,(fouvryTau (2^(2*C0+1)) ell:ℝ)/(ell:ℝ) := by
          apply sum_le_sum
          intro ell he
          have hh := fouvryTau_pow_le 2 (2*C0+1) (mem_Ioc.mp he).1.ne'
          rw [fouvryTau_two] at hh
          exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (Nat.cast_nonneg _)
        _ ≤ _ := by
          simpa only [Nat.floor_natCast] using
            (sum_fouvryTau_div_le_real (2^(2*C0+1)) (x:=(H:ℝ)) (by exact_mod_cast hH))

/-- No character is lost when the original nonprincipal sum is split
at a positive conductor cutoff. The principal conductor is 1. -/
theorem centeredEnergy_eq_low_add_high (S : Finset ℕ) (alpha : ℕ→ℂ)
    (r ell R : ℕ) (hell : 0<ell) (hR : 0<R) :
    centeredEnergy S alpha ell r=bdhLowEnergy S alpha r ell R+bdhHighEnergy S alpha r ell R := by
  let : NeZero ell := ⟨hell.ne'⟩
  rw [centeredEnergy_eq_characterSum S alpha r ell hell]
  unfold bdhLowEnergy bdhHighEnergy
  rw [←add_div]
  congr 1
  let C := (univ : Finset (DirichletCharacter ℂ ell)).erase 1
  let low := C.filter (fun chi=>chi.conductor≤R)
  let high := (univ : Finset (DirichletCharacter ℂ ell)).filter (fun chi=>R<chi.conductor)
  have hh : high=C.filter (fun chi=>¬chi.conductor≤R) := by
    ext chi
    simp only [high,C,mem_filter,mem_erase,mem_univ,and_true,true_and,not_le]
    constructor
    · intro hc
      refine ⟨?_,hc⟩
      intro he
      subst chi
      rw [DirichletCharacter.conductor_one] at hc
      omega
    · exact And.right
  change (∑ chi∈C,‖bdhAmplitude S alpha r ell chi‖^2)=
    (∑ chi∈low,‖bdhAmplitude S alpha r ell chi‖^2)+∑ chi∈high,‖bdhAmplitude S alpha r ell chi‖^2
  rw [hh]
  exact (sum_filter_add_sum_filter_not C (fun chi=>chi.conductor≤R)
    (fun chi=>‖bdhAmplitude S alpha r ell chi‖^2)).symm

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Choose the SW precision after the conductor cutoff exponent, as
required in ana:filtered-BDH. No uniformity in the auxiliary integer r
is obtained by hiding its divisor cost in a constant. -/
theorem bdhLowEnergy_logAccuracy (S : Finset ℕ) (alpha : ℕ→ℂ)
    (r H R C0 A b : ℕ) (hr : 0<r) (hH : 0<H)
    (U x C : ℝ) (hU : 0≤U) (hlog : 1≤Real.log x) (hHx : (H:ℝ)≤x)
    (hR : (R:ℝ)≤(Real.log x)^b) (hC : 0≤C)
    (hSW : ∀ k f a : ℕ,0<k → 0<f → f≤R → a.Coprime f →
      ‖finiteAuxSWError S alpha k f a‖≤
        (C*U/(Real.log x)^(A+2*b+2^(2*C0+1)))*tauL k^C0) :
    (∑ ell∈Icc 1 H,bdhLowEnergy S alpha r ell R)≤
      C^2*2^(2^(2*C0+1):ℕ)*tauL r^(2*C0)*U^2/(Real.log x)^A := by
  let l := Real.log x
  let j : ℕ := 2^(2*C0+1)
  let B := A+2*b+j
  have hl : 0<l := by dsimp [l]; linarith
  have hlogH : 0≤Real.log (H:ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hlogH' : 1+Real.log (H:ℝ)≤2*l := by
    have h := Real.log_le_log (by positivity : 0<(H:ℝ)) hHx
    dsimp [l]
    linarith
  have hE : 0≤C*U/l^B := by positivity
  have h := bdhLowEnergy_sum_le S alpha r H R C0 hr hH (C*U/l^B) hE hSW
  refine h.trans ?_
  calc
    _ ≤ (l^b)^4*(C*U/l^B)^2*tauL r^(2*C0)*(2*l)^j := by
      gcongr
    _ = (C^2*2^j*tauL r^(2*C0)*U^2)/l^(2*A+j) := by
      have hpowB : (l^B)^2=l^(2*B) := by rw [←pow_mul,Nat.mul_comm]
      have hpowb : (l^b)^4=l^(4*b) := by rw [←pow_mul,Nat.mul_comm]
      have hexp : 2*B=4*b+j+(2*A+j) := by dsimp [B]; omega
      rw [hpowb,div_pow,hpowB,mul_pow,hexp,pow_add l (4*b+j) (2*A+j),
        pow_add l (4*b) j]
      field_simp [hl.ne'] <;> ring
    _ ≤ _ := by
      change (C^2*2^j*tauL r^(2*C0)*U^2)/l^(2*A+j)≤
        (C^2*2^j*tauL r^(2*C0)*U^2)/l^A
      have hA : A≤2*A+j := (show A≤2*A by omega).trans (Nat.le_add_right _ _)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hl _)
        (pow_le_pow_right₀ (show 1≤l from hlog) hA)

end
end ImbalancedChen.Part3.M001
