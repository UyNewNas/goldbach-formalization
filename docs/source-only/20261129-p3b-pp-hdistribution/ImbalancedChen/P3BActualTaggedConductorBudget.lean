import ImbalancedChen.PowerErrorBudget

/-! Pay the original four large-conductor terms with the actual fixed
divisor-moment logarithm. All logarithmic exponents remain parameters,
so the large fixed complementary divisor order is never expanded. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Filter Topology

private theorem conductor_log_power_le (k : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ N : ℕ in atTop, Real.log (N:ℝ)^k ≤ (N:ℝ)^g := by
  have ht := (tendsto_nat_log_pow_div_rpow k hg).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ht,eventually_ge_atTop (2:ℕ)] with N hN hn
  have hn0 : (0:ℝ) < N := by positivity
  have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hn0 g)).mp hN
  simpa only [one_mul] using hh.le

private theorem conductor_cross_le_power (N U V T a : ℝ)
    (hN : 0 < N) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hVlow : N^a ≤ V) (hUV : U*V ≤ T*N) :
    U*Real.sqrt V ≤ T*N^(1-a/2) := by
  have hpos := Real.rpow_pos_of_pos hN (a/2)
  have hsq : N^(a/2) ≤ Real.sqrt V := by
    calc
      _ = Real.sqrt (N^a) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
        congr 1
        ring
      _ ≤ _ := Real.sqrt_le_sqrt hVlow
  have hprod : (U*Real.sqrt V)*N^(a/2) ≤ T*N := by
    calc
      _ ≤ (U*Real.sqrt V)*Real.sqrt V :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hU (Real.sqrt_nonneg _))
      _ = U*V := by rw [mul_assoc,Real.mul_self_sqrt hV]
      _ ≤ _ := hUV
  rw [Real.rpow_sub hN,Real.rpow_one,← mul_div_assoc]
  exact (le_div_iff₀ hpos).mpr hprod

private theorem conductor_log_payment (P k : ℕ) (N g : ℝ)
    (hN : 0 < N) (hlog : 0 < Real.log N)
    (hpow : Real.log N^(P+k) ≤ N^g) :
    Real.log N^k*N^(1-g) ≤ N/Real.log N^P := by
  apply (le_div_iff₀ (pow_pos hlog P)).mpr
  calc
    _ = Real.log N^(P+k)*N^(1-g) := by rw [pow_add]; ring
    _ ≤ N^g*N^(1-g) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = N := by rw [← Real.rpow_add hN,show g+(1-g)=1 by ring,Real.rpow_one]

/-- The original below-half four-term estimate is uniformly paid at any
fixed logarithmic cost. The threshold precedes both factor lengths and
all physical modulus and conductor cutoffs. -/
theorem eventually_highConductor_logBudget (P k : ℕ) {T a : ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ U V Q D : ℝ,
      0 ≤ U → 0 ≤ V → 0 ≤ Q → 0 < D →
      (N:ℝ)^a ≤ U → (N:ℝ)^a ≤ V → U*V ≤ T*(N:ℝ) →
      D ≤ Q → Q ≤ (N:ℝ)^(191/384:ℝ) →
      Real.log (N:ℝ)^(P+k) ≤ 2*D →
      Real.log (N:ℝ)^k *
          (U*V/D + U*Real.sqrt V + V*Real.sqrt U + D*Real.sqrt (U*V)) ≤
        5*T*(N:ℝ)/Real.log (N:ℝ)^P := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hlog,eventually_ge_atTop (2:ℕ),
    conductor_log_power_le (P+k) (half_pos ha),
    conductor_log_power_le (P+k) (show 0 < (1/384:ℝ) by norm_num)]
    with N hl hn hpa hpb
  intro U V Q D hU hV hQ hD hUlow hVlow hUV hDQ hQpow hDlog
  let l := Real.log (N:ℝ)
  have hn0 : (0:ℝ) < N := by positivity
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hsqrtT : Real.sqrt T ≤ T := by
    apply Real.sqrt_le_iff.mpr ⟨hT0,?_⟩
    simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left hT hT0
  have hfirst : U*V/D ≤ 2*T*(N:ℝ)/l^(P+k) := by
    calc
      _ ≤ T*(N:ℝ)/D := div_le_div_of_nonneg_right hUV hD.le
      _ = (2*T*(N:ℝ))/(2*D) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hl0 _) hDlog
  have hfirstPaid : l^k*(U*V/D) ≤ 2*T*(N:ℝ)/l^P := by
    calc
      _ ≤ l^k*(2*T*(N:ℝ)/l^(P+k)) :=
        mul_le_mul_of_nonneg_left hfirst (pow_nonneg hl0.le _)
      _ = _ := by rw [pow_add]; field_simp [hl0.ne']
  have hcross₁ := conductor_cross_le_power (N:ℝ) U V T a hn0 hU hV hVlow hUV
  have hcross₂ := conductor_cross_le_power (N:ℝ) V U T a hn0 hV hU hUlow
    (by simpa only [mul_comm V U] using hUV)
  have hlast : D*Real.sqrt (U*V) ≤ T*(N:ℝ)^(1-1/384:ℝ) := by
    calc
      _ ≤ Q*Real.sqrt (T*(N:ℝ)) :=
        mul_le_mul hDQ (Real.sqrt_le_sqrt hUV) (Real.sqrt_nonneg _) hQ
      _ ≤ (N:ℝ)^(191/384:ℝ)*Real.sqrt (T*(N:ℝ)) :=
        mul_le_mul_of_nonneg_right hQpow (Real.sqrt_nonneg _)
      _ = Real.sqrt T * ((N:ℝ)^(191/384:ℝ)*(N:ℝ)^(1/2:ℝ)) := by
        rw [Real.sqrt_mul hT0]
        simp only [Real.sqrt_eq_rpow]
        ring
      _ = Real.sqrt T*(N:ℝ)^(1-1/384:ℝ) := by
        rw [← Real.rpow_add hn0,
          show (191/384:ℝ)+1/2=1-1/384 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsqrtT (by positivity)
  have hPaid (g Y : ℝ) (hp : l^(P+k) ≤ (N:ℝ)^g)
      (hY : Y ≤ T*(N:ℝ)^(1-g)) : l^k*Y ≤ T*(N:ℝ)/l^P := by
    have hh := conductor_log_payment P k (N:ℝ) g hn0 hl0 hp
    calc
      _ ≤ l^k*(T*(N:ℝ)^(1-g)) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = T*(l^k*(N:ℝ)^(1-g)) := by ring
      _ ≤ T*((N:ℝ)/l^P) := mul_le_mul_of_nonneg_left hh hT0
      _ = _ := by ring
  have hp₁ := hPaid (a/2) (U*Real.sqrt V) hpa hcross₁
  have hp₂ := hPaid (a/2) (V*Real.sqrt U) hpa hcross₂
  have hp₃ := hPaid (1/384) (D*Real.sqrt (U*V)) hpb hlast
  calc
    _ = l^k*(U*V/D) + l^k*(U*Real.sqrt V) +
        l^k*(V*Real.sqrt U) + l^k*(D*Real.sqrt (U*V)) := by ring
    _ ≤ 2*T*(N:ℝ)/l^P + T*(N:ℝ)/l^P + T*(N:ℝ)/l^P + T*(N:ℝ)/l^P :=
      add_le_add (add_le_add (add_le_add hfirstPaid hp₁) hp₂) hp₃
    _ = _ := by ring

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
