import ImbalancedChen.P3BSubhalfLowBox
import ImbalancedChen.P3BSubhalfExactCharacter

/-! All low conductors of the original curved rank-two source, followed
by the exact signed sub-half PP bound. The constants and thresholds
are chosen before Q and the physical signed coefficients. -/
namespace ImbalancedChen.P3BSubhalfLowGlobal
noncomputable section
open Classical Finset Filter AnalyticNumberTheory.LargeSieve
open scoped BigOperators Topology
open P3BSubhalfHighGlobal P3BSubhalfPrimeIntervalBV P3BSubhalfLowBox
open P3BSubhalfExactCharacter Part3 P4BLabelledPairDictionary

def lowChars (q R : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (nonprincipalCharacters q).filter (fun χ=>χ.conductor ≤ R)

def lowMoment (b : ℝ) (N : ℕ) (T : ℝ) (Q R : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
    ∑ χ ∈ lowChars q R,‖∑ p ∈ realHalfProductPairs b N T,χ ((p.1*p.2:ℕ):ZMod q)‖

private def boxLowMoment (b : ℝ) (N : ℕ) (T : ℝ) (Q R : ℕ) (i : ℕ×ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
    ∑ χ ∈ lowChars q R,‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖

theorem lowMoment_le_sum_boxes (b : ℝ) (N : ℕ) (T : ℝ) (Q R : ℕ) :
    lowMoment b N T Q R ≤ ∑ i ∈ boxBank b N T,boxLowMoment b N T Q R i := by
  unfold lowMoment
  calc
    _ ≤ ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
        ∑ χ ∈ lowChars q R,∑ i ∈ boxBank b N T,
          ‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖ := by
      apply sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ _
      rw [sum_pairs_eq_sum_boxes]
      exact norm_sum_le _ _
    _ = _ := by
      unfold boxLowMoment
      simp only [mul_sum]
      calc
        _ = ∑ q ∈ Icc 1 Q,∑ i ∈ boxBank b N T,∑ χ ∈ lowChars q R,
            (q.totient:ℝ)⁻¹*‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖ := by
          apply sum_congr rfl
          intro q _
          rw [sum_comm]
        _ = _ := sum_comm

private theorem inv_totient_pool_le (N Q : ℕ) (hq : Q ≤ N) (hl : 1 ≤ Real.log (N:ℝ)) :
    (∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹) ≤ 4*Real.log (N:ℝ)^2 := by
  have hH : conductorHarmonicFactor Q ≤ 2*Real.log (N:ℝ) := by
    by_cases he : Q=0
    · subst Q
      simp [conductorHarmonicFactor]
      linarith
    · have hp : (0:ℝ)<Q := by exact_mod_cast Nat.pos_of_ne_zero he
      have hlog := Real.log_le_log hp (show (Q:ℝ) ≤ N by exact_mod_cast hq)
      linarith [conductorHarmonicFactor_le Q]
  calc
    _ ≤ conductorHarmonicFactor Q^2 := sum_inv_totient_le_harmonic_sq Q
    _ ≤ (2*Real.log (N:ℝ))^2 := pow_le_pow_left₀ (conductorHarmonicFactor_nonneg _) hH _
    _ = _ := by ring

private theorem highCut_le (A N : ℕ) (hl : 1 ≤ Real.log (N:ℝ)) :
    (highCut A N:ℝ) ≤ 2*Real.log (N:ℝ)^(A+8) := by
  have hpow : 1 ≤ Real.log (N:ℝ)^(A+8) := one_le_pow₀ hl
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.log (N:ℝ)^(A+8) by positivity)
  unfold highCut
  push_cast
  exact max_le (by linarith) (by linarith)

private theorem boxLowMoment_le (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (T : ℝ)
    (Q R : ℕ) (i : ℕ×ℕ) (C : ℝ) (hC : 0 ≤ C) (E : ℝ) (hE : 0 ≤ E)
    (hQ : Q ≤ N) (hl : 1 ≤ Real.log (N:ℝ))
    (hAP : ∀ d : ℕ,0<d → d ≤ R → ∀ Y ≤ 2*dyadic i.2,∀ c<d,c.Coprime d →
      |part3PrimeAPError Y c d| ≤ E) :
    boxLowMoment b N T Q R i ≤ 4*Real.log (N:ℝ)^2*(R:ℝ)^2*((dyadic i.1:ℝ)*(2*(R:ℝ)*E+2*Real.log (N:ℝ))) := by
  let U := dyadic i.1
  let V := dyadic i.2
  let L := Real.log (N:ℝ)
  let M := (U:ℝ)*(2*(R:ℝ)*E+2*L)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  unfold boxLowMoment
  calc
    _ ≤ ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹*((R:ℝ)^2*M) := by
      apply sum_le_sum
      intro q hq
      have hq0 := (mem_Icc.mp hq).1
      have hqn := (mem_Icc.mp hq).2.trans hQ
      have hlogq : (q.log2:ℝ) ≤ 2*L := by
        have hm : q.log2 ≤ N.log2 := by
          simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hqn
        have hn : 2 ≤ N := by
          by_contra h
          have hN : N=1 := by omega
          subst N
          norm_num at hl
        exact (show (q.log2:ℝ) ≤ N.log2 by exact_mod_cast hm).trans (natLog2_cast_le_two_log hn)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ χ ∈ lowChars q R,M := by
          apply sum_le_sum
          intro χ hχ
          have hχ' := mem_filter.mp hχ
          have hd0 := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq0
          have hbound := actual_box_low_character_le b hb N T U V q hq0 χ hχ'.1 E hE
            (hAP χ.conductor hd0 hχ'.2)
          have hdR : (χ.conductor:ℝ) ≤ R := by exact_mod_cast hχ'.2
          refine hbound.trans ?_
          unfold M
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by norm_num)) hE) hlogq)
            (by positivity)
        _ = ((lowChars q R).card:ℝ)*M := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast low_char_card_le q R hq0) hM
    _ = (∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹)*((R:ℝ)^2*M) := (sum_mul _ _ _).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (inv_totient_pool_le N Q hQ hl)
        (show 0 ≤ (R:ℝ)^2*M by positivity)
      exact hh.trans_eq (by unfold M; ring)

/-- All low conductors are paid at the actual second-prime scale.
The same highCut is used in the high and low moments. -/
theorem exists_lowMoment_le (A : ℕ) (b kappa : ℝ) (hb : 0<b) (hk : kappa<1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q ≤ N,
      lowMoment b N (manuscriptHalfProductCutoff kappa N) Q (highCut A N) ≤ C*(N:ℝ)/Real.log (N:ℝ)^A := by
  let a := (1-kappa)*(b/(1+b))/2
  let B0 := A+8
  let K := A+3*B0+4
  have ha : 0<a := by dsimp [a]; exact half_pos (mul_pos (sub_pos.mpr hk) (div_pos hb (by linarith)))
  obtain ⟨C,hC,hAP⟩ := exists_low_AP_uniform K B0 a ha
  refine ⟨576*C+288,by positivity,?_⟩
  have hgrow : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hdecay := (tendsto_nat_log_pow_div_rpow (A+2*B0+5) ha).eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hAP,hgrow,hlog,hdecay,eventually_ge_atTop (2:ℕ)]
    with N hAPN hpow hl hd hn
  intro Q hQ
  let T := manuscriptHalfProductCutoff kappa N
  let R := highCut A N
  let L := Real.log (N:ℝ)
  have hL0 : 0<L := by linarith
  have hn0 : (0:ℝ)<N := by positivity
  have hT : 0<T := mul_pos (by norm_num) (Real.rpow_pos_of_pos hn0 _)
  have hfloor : 2*(N:ℝ)^a ≤ T^(b/(1+b)) := by
    have he : 0 ≤ b/(1+b) := (div_pos hb (by linarith)).le
    have hT0 : (N:ℝ)^(1-kappa) ≤ T := by
      dsimp [T,manuscriptHalfProductCutoff]
      linarith [Real.rpow_nonneg hn0.le (1-kappa)]
    calc
      _ ≤ (N:ℝ)^a*(N:ℝ)^a := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (N:ℝ)^((1-kappa)*(b/(1+b))) := by
        rw [←Real.rpow_add hn0]
        congr 1
        dsimp [a]
        ring
      _ = ((N:ℝ)^(1-kappa))^(b/(1+b)) := Real.rpow_mul hn0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hT0 he
  have hR := highCut_le A N hl
  change (R:ℝ) ≤ 2*L^B0 at hR
  let Ebox := 16*L^(2*B0+2)*(4*C*(N:ℝ)*L^B0/L^K+2*L*(N:ℝ)^(1-a))
  have hEbox : 0 ≤ Ebox := by dsimp [Ebox]; positivity
  have hbox (i : ℕ×ℕ) (hi : i ∈ boxBank b N T) :
      boxLowMoment b N T Q R i ≤ Ebox := by
    obtain ⟨hu,hv,huv,huN,hvN⟩ := boxBank_geometry hb hT hfloor hi
    let U := dyadic i.1
    let V := dyadic i.2
    let E := C*(V:ℝ)/L^K
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hh := boxLowMoment_le b hb.le N T Q R i C hC.le E hE hQ hl (by
      intro d hd hdR Y hY c hc hcop
      exact hAPN V hv hvN d hd ((show (d:ℝ) ≤ R by exact_mod_cast hdR).trans hR) Y hY c hcop)
    have huPow : (U:ℝ) ≤ (N:ℝ)^(1-a) := by
      rw [Real.rpow_sub hn0,Real.rpow_one]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).mpr
      exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans huv
    have huvTerm : (U:ℝ)*(2*(R:ℝ)*E) ≤ 4*C*(N:ℝ)*L^B0/L^K := by
      unfold E
      have hnum := mul_le_mul hR huv (show 0 ≤ (U:ℝ)*(V:ℝ) by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 2*C by positivity)
      calc
        _ = 2*C*((R:ℝ)*((U:ℝ)*(V:ℝ)))/L^K := by ring
        _ ≤ (2*C*((2*L^B0)*(N:ℝ)))/L^K := div_le_div_of_nonneg_right hmul (by positivity)
        _ = _ := by ring
    have huTerm : (U:ℝ)*(2*L) ≤ 2*L*(N:ℝ)^(1-a) := by
      rw [mul_comm (U:ℝ)]
      exact mul_le_mul_of_nonneg_left huPow (by positivity)
    have hR2 : (R:ℝ)^2 ≤ (2*L^B0)^2 := pow_le_pow_left₀ (by positivity) hR _
    apply hh.trans
    change 4*L^2*(R:ℝ)^2*((U:ℝ)*(2*(R:ℝ)*E+2*L)) ≤ Ebox
    rw [mul_add]
    calc
      _ ≤ 4*L^2*(2*L^B0)^2*(4*C*(N:ℝ)*L^B0/L^K+2*L*(N:ℝ)^(1-a)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hR2 (by positivity))
          (add_le_add huvTerm huTerm) (by positivity) (by positivity)
      _ = _ := by
        unfold Ebox
        rw [show 2*B0+2=B0+B0+2 by omega,pow_add,pow_add]
        ring
  have hcard : ((boxBank b N T).card:ℝ) ≤ 9*L^2 := by
    have hlog2 := natLog2_cast_le_two_log hn
    have hh : ((N.log2+1:ℕ):ℝ) ≤ 3*L := by push_cast; linarith
    calc
      _ ≤ ((N.log2+1:ℕ):ℝ)^2 := by exact_mod_cast boxBank_card_le b N T
      _ ≤ (3*L)^2 := pow_le_pow_left₀ (by positivity) hh _
      _ = _ := by ring
  have hd' : L^(A+2*B0+5) ≤ (N:ℝ)^a := by
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hn0 _)).mp hd).le.trans_eq (one_mul _)
  have hpay : L^(2*B0+5)*(N:ℝ)^(1-a) ≤ (N:ℝ)/L^A := by
    apply (le_div_iff₀ (pow_pos hL0 A)).mpr
    calc
      _ = L^(A+2*B0+5)*(N:ℝ)^(1-a) := by
        rw [show A+2*B0+5=A+(2*B0+5) by omega,pow_add]
        ring
      _ ≤ (N:ℝ)^a*(N:ℝ)^(1-a) := mul_le_mul_of_nonneg_right hd' (by positivity)
      _ = _ := by rw [←Real.rpow_add hn0,show a+(1-a)=1 by ring,Real.rpow_one]
  apply (lowMoment_le_sum_boxes b N T Q R).trans
  calc
    _ ≤ ∑ i ∈ boxBank b N T,Ebox := sum_le_sum hbox
    _ = ((boxBank b N T).card:ℝ)*Ebox := by simp [nsmul_eq_mul]
    _ ≤ (9*L^2)*Ebox := mul_le_mul_of_nonneg_right hcard hEbox
    _ = 576*C*((N:ℝ)/L^A)+288*(L^(2*B0+5)*(N:ℝ)^(1-a)) := by
      have e1 : L^(2*B0+2)=(L^B0)^2*L^2 := by
        rw [show 2*B0=B0*2 by omega,pow_add L (B0*2) 2,pow_mul]
      have e2 : L^K=L^A*(L^B0)^3*L^4 := by
        change L^(A+3*B0+4)=_
        rw [show 3*B0=B0*3 by omega,pow_add L (A+B0*3) 4,pow_add L A (B0*3),pow_mul]
      have e3 : L^(2*B0+5)=(L^B0)^2*L^5 := by
        rw [show 2*B0=B0*2 by omega,pow_add L (B0*2) 5,pow_mul]
      dsimp only [Ebox]
      rw [e1,e2,e3]
      field_simp [hL0.ne'] <;> ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hpay (show (0:ℝ) ≤ 288 by norm_num)
      calc
        _ ≤ 576*C*((N:ℝ)/L^A)+288*((N:ℝ)/L^A) := add_le_add le_rfl h
        _ = _ := by ring

theorem character_pool_eq_low_add_high (b : ℝ) (N : ℕ) (T : ℝ) (Q R : ℕ) :
    (∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹*
      ∑ χ ∈ nonprincipalCharacters q,‖∑ p ∈ realHalfProductPairs b N T,χ ((p.1*p.2:ℕ):ZMod q)‖)=
      lowMoment b N T Q R+highMoment b N T Q R := by
  unfold lowMoment highMoment lowChars highChars
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [←mul_add]
  congr 1
  have h := sum_filter_add_sum_filter_not (nonprincipalCharacters q) (fun χ=>χ.conductor ≤ R)
    (fun χ=>‖∑ p ∈ realHalfProductPairs b N T,χ ((p.1*p.2:ℕ):ZMod q)‖)
  simpa only [not_le] using h.symm

/-- FULL signed PP on the actual sharp upper source below the physical
191/384 exponent. No assumption on distribution or on the coefficient
except the actual one-bound, primitive moduli, and sub-half support. -/
theorem exists_actual_subhalf_PP (A : ℕ) (b kappa : ℝ) (hb : 0<b) (hk : kappa<1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Q : ℕ), (Q:ℝ) ≤ (N:ℝ)^(191/384:ℝ) →
      ∀ (S : Finset ℕ), S ⊆ Icc 1 Q →
      ∀ (rho : ℕ→ℝ), (∀ q ∈ S,N.Coprime q) → (∀ q ∈ S,|rho q| ≤ 1) →
        |primeProductSignedError 2 N N S rho
          (W b N (manuscriptHalfProductCutoff kappa N))| ≤ C*(N:ℝ)/Real.log (N:ℝ)^A := by
  obtain ⟨C,hC,hlo⟩ := exists_lowMoment_le A b kappa hb hk
  refine ⟨C+324000,by positivity,?_⟩
  filter_upwards [hlo,eventually_highMoment_le A b kappa hb hk,eventually_ge_atTop (2:ℕ)]
    with N hloN hhiN hn
  intro Q hQ S hS rho hcop hrho
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQN : Q ≤ N := by
    have h : (Q:ℝ) ≤ (N:ℝ) := hQ.trans (by
      calc
        _ ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = _ := Real.rpow_one _)
    exact_mod_cast h
  let T := manuscriptHalfProductCutoff kappa N
  have hpool := abs_signedError_le_character_pool b N T Q S rho hS hcop hrho
  rw [character_pool_eq_low_add_high b N T Q (highCut A N)] at hpool
  exact hpool.trans ((add_le_add (hloN Q hQN) (hhiN Q hQ)).trans_eq (by ring))

end
end ImbalancedChen.P3BSubhalfLowGlobal
