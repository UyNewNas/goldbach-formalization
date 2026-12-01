import ImbalancedChen.P3BM001AlphaGramPayment

/-! 1106 analytic appendix ana:gram / ana:principal-variance / M-001.
Use the literal common modulus ell=q*d, not gcd(ell*r,ell*s).
The full Gram sum is exactly M+P. Cleaning is an additional
finite deletion on these same ordered indices, not a replacement
of the main term or of its complex coefficients. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

namespace M001
def unitClasses (ell : ℕ) : Finset ℕ :=
  (range ell).filter (fun b => Nat.Coprime b ell)

theorem card_unitClasses (ell : ℕ) : (unitClasses ell).card=ell.totient := by
  simp only [unitClasses,Nat.totient_eq_card_coprime,Nat.coprime_comm]

def mass (S : Finset ℕ) (alpha : ℕ→ℂ) (ell r : ℕ) : ℂ :=
  ∑ n∈S,if Nat.Coprime n (ell*r) then alpha n else 0

def classMass (S : Finset ℕ) (alpha : ℕ→ℂ) (ell r b : ℕ) : ℂ :=
  ∑ n∈S,if Nat.Coprime n (ell*r) ∧ Nat.ModEq ell n b then alpha n else 0

def centeredMass (S : Finset ℕ) (alpha : ℕ→ℂ) (ell r b : ℕ) : ℂ :=
  classMass S alpha ell r b - mass S alpha ell r/(ell.totient:ℂ)

private theorem sum_unit_indicator {ell n : ℕ} (hell : 0<ell)
    (hn : n.Coprime ell) (z : ℂ) :
    (∑ b∈unitClasses ell,if Nat.ModEq ell n b then z else 0)=z := by
  have hm : n%ell∈unitClasses ell := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hell),?_⟩
    change (n%ell).gcd ell=1
    rw [(Nat.mod_modEq n ell).gcd_eq,hn.gcd_eq_one]
  rw [sum_eq_single (n%ell)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply if_neg
    intro he
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have he' : n%ell=b := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h => (h hm).elim

theorem sum_classMass (S : Finset ℕ) (alpha : ℕ→ℂ)
    {ell : ℕ} (hell : 0<ell) (r : ℕ) :
    (∑ b∈unitClasses ell,classMass S alpha ell r b)=mass S alpha ell r := by
  unfold classMass mass
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases hc : Nat.Coprime n (ell*r)
  · have hne : n.Coprime ell := hc.of_dvd_right (dvd_mul_right _ _)
    change n.gcd (ell*r)=1 at hc
    simp only [Nat.Coprime,hc,true_and,if_true]
    exact sum_unit_indicator hell hne (alpha n)
  · change ¬n.gcd (ell*r)=1 at hc
    simp only [Nat.Coprime,hc,false_and,if_false,sum_const_zero]

def pairMass (S : Finset ℕ) (alpha : ℕ→ℂ) (ell r s : ℕ)
    (keep : ℕ→ℕ→Prop) : ℂ :=
  ∑ n∈S,∑ m∈S,if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧
      Nat.Coprime m (ell*s) ∧ keep n m
    then alpha n*star (alpha m) else 0

private theorem pair_class_indicator {ell r s n m : ℕ} (hell : 0<ell) (z w : ℂ) :
    (∑ b∈unitClasses ell,
      (if Nat.Coprime n (ell*r) ∧ Nat.ModEq ell n b then z else 0) *
        star (if Nat.Coprime m (ell*s) ∧ Nat.ModEq ell m b then w else 0)) =
    if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s)
    then z*star w else 0 := by
  by_cases hn : Nat.Coprime n (ell*r)
  · by_cases hm : Nat.Coprime m (ell*s)
    · have hn' := hn
      change n.gcd (ell*r)=1 at hn
      change m.gcd (ell*s)=1 at hm
      simp only [Nat.Coprime,hn,hm,true_and,and_true]
      by_cases he : Nat.ModEq ell n m
      · rw [if_pos he]
        have hh (b : ℕ) : Nat.ModEq ell n b ↔ Nat.ModEq ell m b :=
          ⟨fun h=>he.symm.trans h,fun h=>he.trans h⟩
        simp_rw [←hh]
        have hterm (b : ℕ) :
            (if Nat.ModEq ell n b then z else 0) *
            star (if Nat.ModEq ell n b then w else 0) =
            if Nat.ModEq ell n b then z*star w else 0 := by
          by_cases hb : Nat.ModEq ell n b <;> simp [hb]
        simp_rw [hterm]
        exact sum_unit_indicator hell (hn'.of_dvd_right (dvd_mul_right _ _)) _
      · rw [if_neg he]
        apply sum_eq_zero
        intro b _
        by_cases hb : Nat.ModEq ell n b
        · have hb' : ¬Nat.ModEq ell m b := fun h=>he (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · change ¬m.gcd (ell*s)=1 at hm
      simp [Nat.Coprime,hm]
  · change ¬n.gcd (ell*r)=1 at hn
    simp [Nat.Coprime,hn]

/-- The full zero-mode pair mass with both original primitive filters,
expanded over exactly the reduced classes modulo ell. -/
theorem pairMass_eq_classProducts (S : Finset ℕ) (alpha : ℕ→ℂ)
    {ell : ℕ} (hell : 0<ell) (r s : ℕ) :
    pairMass S alpha ell r s (fun _ _=>True) =
      ∑ b∈unitClasses ell,classMass S alpha ell r b*star (classMass S alpha ell s b) := by
  unfold pairMass classMass
  simp only [and_true,star_sum,sum_mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro m _
  exact (pair_class_indicator hell (alpha n) (alpha m)).symm

/-- The centering identity holds BEFORE imposing any clean-set restriction. -/
theorem full_pairMass_eq_main_add_centered (S : Finset ℕ) (alpha : ℕ→ℂ)
    {ell : ℕ} (hell : 0<ell) (r s : ℕ) :
    pairMass S alpha ell r s (fun _ _=>True) =
      mass S alpha ell r*star (mass S alpha ell s)/(ell.totient:ℂ) +
      ∑ b∈unitClasses ell,centeredMass S alpha ell r b*star (centeredMass S alpha ell s b) := by
  have hφ : (ell.totient:ℂ)≠0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hell).ne'
  rw [pairMass_eq_classProducts S alpha hell r s]
  unfold centeredMass
  simp only [star_sub,star_div₀,star_natCast,sub_mul,mul_sub,
    sum_sub_distrib,←sum_mul,←mul_sum,←star_sum,sum_const,nsmul_eq_mul,
    card_unitClasses,sum_classMass S alpha hell]
  field_simp
  ring

def gram (ell r s : ℕ) : ℝ :=
  (Nat.totient ell:ℝ)*(Nat.totient (ell*r*s):ℝ)/
    ((ell:ℝ)*(r:ℝ)*(s:ℝ)*(Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ))

def gramCenter (ell r s : ℕ) : ℝ :=
  (Nat.totient (ell*r*s):ℝ)/
    ((ell:ℝ)*(r:ℝ)*(s:ℝ)*(Nat.totient (ell*r):ℝ)*(Nat.totient (ell*s):ℝ))

theorem gram_eq_clean {ell r s : ℕ} (hell : 0<ell) (hr : 0<r) (hs : 0<s)
    (hcop : Nat.Coprime (ell*r) s) :
    gram ell r s=1/((ell:ℝ)*(r:ℝ)*(s:ℝ)) := by
  have hc : Nat.Coprime ell s := hcop.of_dvd_left (dvd_mul_right _ _)
  have h1 : (Nat.totient (ell*r):ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hell hr)).ne'
  have h2 : (Nat.totient s:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hs).ne'
  have h3 : (Nat.totient ell:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hell).ne'
  unfold gram
  rw [Nat.totient_mul hcop,Nat.totient_mul hc]
  push_cast
  field_simp [h1,h2,h3]
  <;> ring

/-- Literal per-(ell,r,s) M+P identity; the fixed q,d weights and
outer common factor may subsequently be summed without alteration. -/
theorem gram_full_eq_main_add_variance (S : Finset ℕ) (alpha : ℕ→ℂ)
    {ell : ℕ} (hell : 0<ell) (r s : ℕ) :
    (gram ell r s:ℂ)*pairMass S alpha ell r s (fun _ _=>True) =
      (gramCenter ell r s:ℂ)*mass S alpha ell r*star (mass S alpha ell s) +
      (gram ell r s:ℂ)*
        (∑ b∈unitClasses ell,centeredMass S alpha ell r b*star (centeredMass S alpha ell s b)) := by
  rw [full_pairMass_eq_main_add_centered S alpha hell r s,mul_add]
  congr 1
  have hφ : (ell.totient:ℂ)≠0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hell).ne'
  have h : (gram ell r s:ℂ)=(ell.totient:ℂ)*(gramCenter ell r s:ℂ) := by
    unfold gram gramCenter
    push_cast
    ring
  rw [h]
  field_simp

def commonPrime (L n m : ℕ) : Prop :=
  ∃ p : ℕ,p.Prime ∧ L≤p ∧ p∣n ∧ p∣m

def modulusBad (L ell r s : ℕ) : Prop :=
  commonPrime L r s ∨ commonPrime L ell s

def nearBad (T : ℝ) (n m : ℕ) : Prop :=
  |(m:ℝ)-(n:ℝ)|≤T

/-- Exact disjoint partition of the literal pair mass into retained,
modulus deletion, alpha-common deletion and near deletion. The priority
is significant only to avoid charging the same signed term twice. -/
theorem pairMass_clean_partition (S : Finset ℕ) (alpha : ℕ→ℂ)
    (ell r s L : ℕ) (T : ℝ) :
    pairMass S alpha ell r s (fun _ _=>True) =
      pairMass S alpha ell r s (fun n m=>¬modulusBad L ell r s ∧ ¬commonPrime L n m ∧ ¬nearBad T n m) +
      pairMass S alpha ell r s (fun _ _=>modulusBad L ell r s) +
      pairMass S alpha ell r s (fun n m=>¬modulusBad L ell r s ∧ commonPrime L n m) +
      pairMass S alpha ell r s (fun n m=>¬modulusBad L ell r s ∧ ¬commonPrime L n m ∧ nearBad T n m) := by
  unfold pairMass
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  by_cases h : Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s)
  · rcases h with ⟨h₁,h₂,h₃⟩
    simp only [h₁,h₂,h₃,true_and]
    by_cases hb : modulusBad L ell r s <;> by_cases hc : commonPrime L n m <;>
      by_cases ht : nearBad T n m <;> simp only [hb,hc,ht,not_true_eq_false,not_false_eq_true,
        true_and,false_and,and_true,and_false,if_true,if_false,zero_add,add_zero]
  · have hh (P : Prop) :
        ¬(Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧ P) :=
      fun hp=>h ⟨hp.1,hp.2.1,hp.2.2.1⟩
    simp only [if_neg (hh _),add_zero]

/-- On nonzero rough supports the large-prime modulus mask is exactly
the required two coprimality conditions. -/
theorem modulusBad_iff_not_coprime {L ell r s : ℕ} (hs : 0<s)
    (hrough : ∀ p : ℕ,p.Prime → p∣s → L≤p) :
    modulusBad L ell r s ↔ ¬Nat.Coprime (ell*r) s := by
  constructor
  · intro h hc
    rcases h with ⟨p,hp,_,hpr,hps⟩ | ⟨p,hp,_,hpe,hps⟩
    · have hpp := (hc.of_dvd_left (dvd_mul_of_dvd_right hpr _)).of_dvd_left (dvd_refl p)
      exact hp.not_dvd_one (by
        have hh : p∣Nat.gcd p s := Nat.dvd_gcd (dvd_refl p) hps
        rwa [hpp.gcd_eq_one] at hh)
    · have hpp := hc.of_dvd_left (dvd_mul_of_dvd_left hpe _)
      exact hp.not_dvd_one (by
        have hh : p∣Nat.gcd p s := Nat.dvd_gcd (dvd_refl p) hps
        rwa [hpp.gcd_eq_one] at hh)
  · intro h
    obtain ⟨p,hp,hpdiv⟩ := Nat.exists_prime_and_dvd (show (ell*r).gcd s≠1 from h)
    have hps := hpdiv.trans (Nat.gcd_dvd_right (ell*r) s)
    have hpr := hpdiv.trans (Nat.gcd_dvd_left (ell*r) s)
    exact (hp.dvd_mul.mp hpr).elim
      (fun he=>Or.inr ⟨p,hp,hrough p hp hps,he,hps⟩)
      (fun hr=>Or.inl ⟨p,hp,hrough p hp hps,hr,hps⟩)

end M001
end
end ImbalancedChen.Part3

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- The literal Gram quadratic form. The common finite carriers and
the same signed modulus coefficient are shared by all four pieces. -/
def block (S Q D R : Finset ℕ) (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ)
    (psi : ℕ→ℝ) (keep : ℕ→ℕ→ℕ→ℕ→ℕ→Prop) : ℂ :=
  ∑ q∈Q,∑ d∈D,∑ r∈R,∑ s∈R,
    (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
    pairMass S alpha (q*d) r s (keep (q*d) r s)

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

def mainBlock (S Q D R : Finset ℕ) (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ)
    (psi : ℕ→ℝ) : ℂ :=
  ∑ q∈Q,∑ d∈D,∑ r∈R,∑ s∈R,
    (psi q:ℂ)*eta d r*star (eta d s)*(gramCenter (q*d) r s:ℂ)*
      mass S alpha (q*d) r*star (mass S alpha (q*d) s)

def varianceBlock (S Q D R : Finset ℕ) (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ)
    (psi : ℕ→ℝ) : ℂ :=
  ∑ q∈Q,∑ d∈D,∑ r∈R,∑ s∈R,
    (psi q:ℂ)*eta d r*star (eta d s)*(gram (q*d) r s:ℂ)*
      (∑ b∈unitClasses (q*d),centeredMass S alpha (q*d) r b*
        star (centeredMass S alpha (q*d) s b))

theorem block_full_eq_main_add_variance (S Q D R : Finset ℕ)
    (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ)
    (hQ : ∀ q∈Q,0<q) (hD : ∀ d∈D,0<d) :
    block S Q D R alpha eta psi (fun _ _ _ _ _=>True) =
      mainBlock S Q D R alpha eta psi + varianceBlock S Q D R alpha eta psi := by
  unfold block mainBlock varianceBlock
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  let w := (psi q:ℂ)*eta d r*star (eta d s)
  change w*(gram (q*d) r s:ℂ)*pairMass S alpha (q*d) r s (fun _ _=>True)=_
  calc
    _ = w*((gram (q*d) r s:ℂ)*pairMass S alpha (q*d) r s (fun _ _=>True)) := by ring
    _ = _ := by
      rw [gram_full_eq_main_add_variance S alpha (Nat.mul_pos (hQ q hq) (hD d hd)) r s]
      dsimp [w]
      ring

def cleanMask (L : ℕ) (T : ℝ) (ell r s n m : ℕ) : Prop :=
  ¬modulusBad L ell r s ∧ ¬commonPrime L n m ∧ ¬nearBad T n m

def modMask (L : ℕ) (ell r s _n _m : ℕ) : Prop :=
  modulusBad L ell r s

def alphaMask (L : ℕ) (ell r s n m : ℕ) : Prop :=
  ¬modulusBad L ell r s ∧ commonPrime L n m

def nearMask (L : ℕ) (T : ℝ) (ell r s n m : ℕ) : Prop :=
  ¬modulusBad L ell r s ∧ ¬commonPrime L n m ∧ nearBad T n m

/-- Exact signed identity at the block level. Each deletion is charged
once. No bound for an unmasked signed sum is applied to a masked sum. -/
theorem block_clean_restoration_identity (S Q D R : Finset ℕ)
    (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ)
    (hQ : ∀ q∈Q,0<q) (hD : ∀ d∈D,0<d)
    (L : ℕ) (T : ℝ) :
    mainBlock S Q D R alpha eta psi + varianceBlock S Q D R alpha eta psi =
      block S Q D R alpha eta psi (cleanMask L T) +
      block S Q D R alpha eta psi (modMask L) +
      block S Q D R alpha eta psi (alphaMask L) +
      block S Q D R alpha eta psi (nearMask L T) := by
  rw [←block_full_eq_main_add_variance S Q D R alpha eta psi hQ hD]
  unfold block
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  rw [pairMass_clean_partition S alpha (q*d) r s L T]
  unfold cleanMask modMask alphaMask nearMask
  ring

/-- If the actual alpha and tail supports are rough, the retained
sum is precisely the clean-set expression in the manuscript, with
the original inverse product kernel rather than the full Gram kernel.
Nonzero support rather than roughness of zero-weight labels is used. -/
theorem block_clean_eq_literal (S Q D R : Finset ℕ)
    (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ)
    (hQ : ∀ q∈Q,0<q) (hD : ∀ d∈D,0<d) (hR : ∀ r∈R,0<r)
    (L : ℕ) (T : ℝ)
    (ha : ∀ n∈S,alpha n≠0 → ∀ p : ℕ,p.Prime → p∣n → L≤p)
    (heta : ∀ d∈D,∀ s∈R,eta d s≠0 → ∀ p : ℕ,p.Prime → p∣s → L≤p) :
    block S Q D R alpha eta psi (cleanMask L T) =
      ∑ q∈Q,∑ d∈D,∑ r∈R,∑ s∈R,
        (psi q:ℂ)*eta d r*star (eta d s)*
          ((1/(((q*d:ℕ):ℝ)*(r:ℝ)*(s:ℝ))):ℂ)*
          pairMass S alpha (q*d) r s
            (fun n m=>Nat.Coprime (q*d*r) s ∧ Nat.Coprime n m ∧ ¬nearBad T n m) := by
  unfold block
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  by_cases hzero : eta d s=0
  · simp [hzero]
  have hmod := modulusBad_iff_not_coprime (ell:=q*d) (r:=r) (hR s hs) (heta d hd s hs hzero)
  by_cases hcop : Nat.Coprime (q*d*r) s
  · rw [gram_eq_clean (Nat.mul_pos (hQ q hq) (hD d hd)) (hR r hr) (hR s hs) hcop]
    push_cast
    congr 1
    unfold pairMass cleanMask
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro m hm
    by_cases hnz : alpha n=0
    · simp [hnz]
    by_cases hmz : alpha m=0
    · simp [hmz]
    have hc : ¬commonPrime L n m ↔ Nat.Coprime n m := by
      constructor
      · intro hh
        by_contra hnc
        obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n.gcd m≠1 from hnc)
        have hpn := hpd.trans (Nat.gcd_dvd_left n m)
        exact hh ⟨p,hp,ha n hn hnz p hp hpn,hpn,hpd.trans (Nat.gcd_dvd_right n m)⟩
      · intro hh hc
        obtain ⟨p,hp,_,hpn,hpm⟩ := hc
        have hh' := Nat.dvd_gcd hpn hpm
        rw [hh.gcd_eq_one] at hh'
        exact hp.not_dvd_one hh'
    have hm' : ¬modulusBad L (q*d) r s := fun hb=>hmod.mp hb hcop
    have hcop' : (q*d*r).gcd s=1 := hcop
    simp only [hm',hc,not_false_eq_true,Nat.Coprime,hcop',true_and]
  · have hm' : modulusBad L (q*d) r s := hmod.mpr hcop
    have hz1 : pairMass S alpha (q*d) r s (cleanMask L T (q*d) r s)=0 := by
      unfold pairMass cleanMask
      apply sum_eq_zero
      intro n _
      apply sum_eq_zero
      intro m _
      simp [hm']
    have hz2 : pairMass S alpha (q*d) r s
        (fun n m=>Nat.Coprime (q*d*r) s ∧ Nat.Coprime n m ∧ ¬nearBad T n m)=0 := by
      unfold pairMass
      apply sum_eq_zero
      intro n _
      apply sum_eq_zero
      intro m _
      simp [hcop,Nat.Coprime] at *
    rw [hz1,hz2,mul_zero,mul_zero]

end
end ImbalancedChen.Part3.M001

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- An additional deletion mask can only be dominated by the larger
sum AFTER absolute values are taken on every original coefficient.
This is the exact comparison needed to reuse the unmasked near bound
without relying on cancellation. -/
theorem block_norm_le_abs_supermask
    (S Q D R : Finset ℕ) (alpha : ℕ→ℂ) (eta : ℕ→ℕ→ℂ) (psi : ℕ→ℝ)
    (keep keep' : ℕ→ℕ→ℕ→ℕ→ℕ→Prop)
    (hkeep : ∀ ell r s n m, keep ell r s n m → keep' ell r s n m) :
    ‖block S Q D R alpha eta psi keep‖ ≤
      ‖block S Q D R (fun n=>(‖alpha n‖:ℂ))
        (fun d r=>(‖eta d r‖:ℂ)) (fun q=>|psi q|) keep'‖ := by
  let H := fun (ell r s : ℕ) =>
    ∑ n∈S,∑ m∈S,
      if Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧ keep' ell r s n m
      then ‖alpha n‖*‖alpha m‖ else 0
  let W := fun (q d r s : ℕ) =>
    |psi q| *‖eta d r‖*‖eta d s‖*gram (q*d) r s
  let E := ∑ q∈Q,∑ d∈D,∑ r∈R,∑ s∈R,W q d r s*H (q*d) r s
  have hG (ell r s : ℕ) : 0≤gram ell r s := by unfold gram; positivity
  have hW (q d r s : ℕ) : 0≤W q d r s := by
    dsimp [W]
    exact mul_nonneg (by positivity) (hG _ _ _)
  have hH (ell r s : ℕ) : 0≤H ell r s := by
    dsimp [H]
    exact sum_nonneg (fun n _=>sum_nonneg (fun m _=>by split_ifs <;> positivity))
  have hE : 0≤E := by
    exact sum_nonneg (fun q _=>sum_nonneg (fun d _=>sum_nonneg (fun r _=>sum_nonneg (fun s _=>
      mul_nonneg (hW q d r s) (hH (q*d) r s)))))
  have hpair (ell r s : ℕ) : ‖pairMass S alpha ell r s (keep ell r s)‖≤H ell r s := by
    unfold pairMass
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _=>?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _=>?_)
    by_cases h : Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧ keep ell r s n m
    · rw [if_pos h,norm_mul,norm_star]
      have h' : Nat.ModEq ell n m ∧ Nat.Coprime n (ell*r) ∧ Nat.Coprime m (ell*s) ∧ keep' ell r s n m :=
        ⟨h.1,h.2.1,h.2.2.1,hkeep _ _ _ _ _ h.2.2.2⟩
      exact le_of_eq (if_pos h').symm
    · rw [if_neg h,norm_zero]
      split_ifs <;> positivity
  have hbound : ‖block S Q D R alpha eta psi keep‖≤E := by
    unfold block
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _=>?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _=>?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _=>?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _=>?_)
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hG _ _ _)]
    exact mul_le_mul_of_nonneg_left (hpair (q*d) r s) (hW q d r s)
  have hcast : block S Q D R (fun n=>(‖alpha n‖:ℂ))
        (fun d r=>(‖eta d r‖:ℂ)) (fun q=>|psi q|) keep'=(E:ℂ) := by
    unfold block pairMass E W H
    push_cast
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    simp only [Complex.conj_ofReal,Complex.star_def]
    congr 1
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    split_ifs <;> simp [Complex.conj_ofReal,Complex.star_def]
  rw [hcast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hE]
  exact hbound

end
end ImbalancedChen.Part3.M001
