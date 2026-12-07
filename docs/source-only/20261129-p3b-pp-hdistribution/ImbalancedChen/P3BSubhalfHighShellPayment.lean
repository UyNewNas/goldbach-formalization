import ImbalancedChen.P3BSubhalfHighShellScalar

/-! Uniform log-saving from the actual four-term shell bound.
The cutoff exponent is literal 191/384; the last term saves 1/384.
The dyadic nonempty box gates are paid separately by the source geometry. -/
namespace ImbalancedChen.P3BSubhalfHighShellScalar
noncomputable section
open Classical Finset Filter AnalyticNumberTheory.LargeSieve
open scoped BigOperators Topology
open P3BActualPairRowInterval

private theorem eventually_logpow_le_rpow (k : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ N : ℕ in atTop, Real.log (N:ℝ)^k ≤ (N:ℝ)^g := by
  have ht := (tendsto_nat_log_pow_div_rpow k hg).eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [ht,eventually_ge_atTop (2:ℕ)] with N hN hn
  have hn0 : (0:ℝ)<N := by positivity
  have hp := Real.rpow_pos_of_pos hn0 g
  have h := (div_lt_iff₀ hp).mp hN
  simpa using h.le

private theorem sqrt_rpow_half {x g : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x^g)=x^(g/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hx]
  congr 1
  ring

private theorem cross_le_power (N U V : ℕ) (a : ℝ)
    (hn : 1<N) (_ha : 0<a)
    (hV : (N:ℝ)^a ≤ V) (huv : (U:ℝ)*(V:ℝ) ≤ N) :
    (U:ℝ)*Real.sqrt (V:ℝ) ≤ (N:ℝ)^(1-a/2) := by
  have hn0 : (0:ℝ)<N := by positivity
  have hV0 : (0:ℝ)<V := (Real.rpow_pos_of_pos hn0 a).trans_le hV
  have hpos := Real.rpow_pos_of_pos hn0 (a/2)
  have hsq := Real.sqrt_le_sqrt hV
  rw [sqrt_rpow_half hn0.le] at hsq
  have hprod : ((U:ℝ)*Real.sqrt (V:ℝ))*(N:ℝ)^(a/2) ≤ N := by
    calc
      _ ≤ ((U:ℝ)*Real.sqrt (V:ℝ))*Real.sqrt (V:ℝ) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (U:ℝ)*(V:ℝ) := by rw [mul_assoc,Real.mul_self_sqrt hV0.le]
      _ ≤ _ := huv
  rw [Real.rpow_sub hn0,Real.rpow_one]
  exact (le_div_iff₀ hpos).mpr hprod

private theorem log_power_payment (A N : ℕ) {g : ℝ}
    (hn : 1<N) (hlog : 1 ≤ Real.log (N:ℝ))
    (hpow : Real.log (N:ℝ)^(A+5) ≤ (N:ℝ)^g) :
    Real.log (N:ℝ)^5*(N:ℝ)^(1-g) ≤ (N:ℝ)/Real.log (N:ℝ)^A := by
  have hn0 : (0:ℝ)<N := by positivity
  have hl0 : 0<Real.log (N:ℝ) := by linarith
  apply (le_div_iff₀ (pow_pos hl0 A)).mpr
  calc
    _ = Real.log (N:ℝ)^(A+5)*(N:ℝ)^(1-g) := by rw [pow_add]; ring
    _ ≤ (N:ℝ)^g*(N:ℝ)^(1-g) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (N:ℝ) := by rw [←Real.rpow_add hn0,show g+(1-g)=1 by ring,Real.rpow_one]

/-- A single threshold covers every actual box and physical conductor
shell below 191/384. For a global target log^{-A}, invoke at A+3,
then pay the at most O(log^3 N) dyadic box-shell indices. -/
theorem eventually_actual_shell_log_saving (A : ℕ) (a : ℝ) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (b T : ℝ) (U V Q D : ℕ),
        0 ≤ b → 2 ≤ D → 2*D ≤ N → V ≤ N → Q ≤ N →
        D ≤ Q → (Q:ℝ) ≤ (N:ℝ)^(191/384:ℝ) →
        (N:ℝ)^a ≤ U → (N:ℝ)^a ≤ V → (U:ℝ)*(V:ℝ) ≤ N →
        Real.log (N:ℝ)^(A+5) ≤ 2*(D:ℝ) →
        (∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
          ∑ χ ∈ (nonprincipalCharacters q).filter (fun χ=>D ≤ χ.conductor ∧ χ.conductor ≤ 2*D),
            ‖∑ p ∈ pairBox b N T U V U V,χ ((p.1*p.2:ℕ):ZMod q)‖) ≤ 12000*(N:ℝ)/Real.log (N:ℝ)^A := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hlog,eventually_ge_atTop (2:ℕ),
    eventually_logpow_le_rpow (A+5) (half_pos ha),
    eventually_logpow_le_rpow (A+5) (show 0<(1/384:ℝ) by norm_num)]
    with N hl hn hpa hpb
  intro b T U V Q D hb hd hDN hv hQ hdQ hQpow hu0 hv0 huv hDlog
  have hn0 : (0:ℝ)<N := by positivity
  have hNr : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hl0 : 0<Real.log (N:ℝ) := by linarith
  have hD0 : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hmain := actual_shell_le_four_terms b hb N T U V Q D hd hDN hv hQ hl
  let L := Real.log (N:ℝ)
  have ht0 : (U:ℝ)*(V:ℝ)/(D:ℝ) ≤ 2*(N:ℝ)/L^(A+5) := by
    have hp : 0<L^(A+5) := pow_pos hl0 _
    calc
      _ ≤ (N:ℝ)/(D:ℝ) := div_le_div_of_nonneg_right huv hD0.le
      _ = (2*(N:ℝ))/(2*(D:ℝ)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp hDlog
  have ht1 := cross_le_power N U V a (by omega) ha hv0 huv
  have ht2 := cross_le_power N V U a (by omega) ha hu0 (by simpa [mul_comm] using huv)
  have ht3 : (D:ℝ)*Real.sqrt ((U:ℝ)*(V:ℝ)) ≤ (N:ℝ)^(1-1/384:ℝ) := by
    have hDpow : (D:ℝ) ≤ (N:ℝ)^(191/384:ℝ) :=
      (show (D:ℝ) ≤ (Q:ℝ) by exact_mod_cast hdQ).trans hQpow
    calc
      _ ≤ (N:ℝ)^(191/384:ℝ)*Real.sqrt (N:ℝ) :=
        mul_le_mul hDpow (Real.sqrt_le_sqrt huv) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_add hn0]
        congr 1
        norm_num
  have hpay0 : L^5*(2*(N:ℝ)/L^(A+5)) = 2*((N:ℝ)/L^A) := by
    rw [pow_add]
    field_simp [show L≠0 from hl0.ne']
  have hpay1 := log_power_payment A N (by omega) hl hpa
  have hpay2 := log_power_payment A N (by omega) hl hpb
  apply hmain.trans
  calc
    _ ≤ 2400*L^5*(2*(N:ℝ)/L^(A+5) + (N:ℝ)^(1-a/2) +
          (N:ℝ)^(1-a/2)+(N:ℝ)^(1-1/384:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3) (by positivity)
    _ = 2400*(L^5*(2*(N:ℝ)/L^(A+5))+L^5*(N:ℝ)^(1-a/2)+
        L^5*(N:ℝ)^(1-a/2)+L^5*(N:ℝ)^(1-1/384:ℝ)) := by ring
    _ ≤ _ := by
      rw [hpay0]
      change _ ≤ 12000*(N:ℝ)/L^A
      change L^5*(N:ℝ)^(1-a/2) ≤ (N:ℝ)/L^A at hpay1
      change L^5*(N:ℝ)^(1-1/384:ℝ) ≤ (N:ℝ)/L^A at hpay2
      calc
        _ ≤ 2400*(2*((N:ℝ)/L^A)+((N:ℝ)/L^A)+((N:ℝ)/L^A)+((N:ℝ)/L^A)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl hpay1) hpay1) hpay2) (by norm_num)
        _ = _ := by ring

end
end ImbalancedChen.P3BSubhalfHighShellScalar
