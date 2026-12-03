import ImbalancedChen.P4AExactModulusLogCut
import ImbalancedChen.Part3IntervalFourierChordLower
import ImbalancedChen.Part3IntervalHarmonicPairBound
import Mathlib.Analysis.Fourier.ZMod

/-! The historical integer logarithm code and the interval coefficient
bounds applied to the modulus-slot cuts. -/
namespace ImbalancedChen.P4AModulusSlotFourierCut
noncomputable section
open scoped Classical BigOperators
open Classical P4AExactModulusLogCut
open Part3.ActualIntervalGeometricSumSourceOnly
open Part3.IntervalFourierChordLowerSourceOnly
open Part3.IntervalHarmonicPairBoundSourceOnly

private def intervalMask (t : ℕ) (b : ℕ) (r : ZMod t) : ℂ :=
  if r.val < b then 1 else 0

private def intervalCoeff (t b : ℕ) [NeZero t] (r : ZMod t) : ℂ :=
  (t : ℂ)⁻¹ * ZMod.dft (intervalMask t b) r

private theorem dft_interval {t b : ℕ} [NeZero t] (hb : b ≤ t) (r : ZMod t) :
    ZMod.dft (intervalMask t b) r =
      ∑ m ∈ Finset.Ico 0 b, ZMod.stdAddChar (-((m : ZMod t) * r)) := by
  rw [ZMod.dft_apply]
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x : ZMod t => x.val < b),
        ZMod.stdAddChar (-(x * r)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.val < b <;> simp [intervalMask, hx, smul_eq_mul]
    _ = _ := by
      refine Finset.sum_bij' (fun x _ => x.val) (fun m _ => (m : ZMod t)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hx).2⟩
      · intro m hm
        have hm' := (Finset.mem_Ico.mp hm).2
        simp [ZMod.val_natCast_of_lt (hm'.trans_le hb), hm']
      · intro x _
        exact ZMod.natCast_zmod_val x
      · intro m hm
        exact ZMod.val_natCast_of_lt ((Finset.mem_Ico.mp hm).2.trans_le hb)
      · intro x _
        simp only [ZMod.natCast_zmod_val]

private theorem intervalCoeff_norm {t b : ℕ} [NeZero t] (r : ZMod t) :
    ‖intervalCoeff t b r‖ = ‖ZMod.dft (intervalMask t b) r‖ / (t : ℝ) := by
  rw [intervalCoeff, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm]

private theorem intervalCoeff_l1 {t b : ℕ} [NeZero t] (ht : 2 ≤ t) (hb : b ≤ t) :
    (∑ r : ZMod t, ‖intervalCoeff t b r‖) ≤ 2 + Real.log t := by
  apply cyclic_coefficient_l1_le_two_add_log t ht
  · rw [intervalCoeff_norm, dft_interval hb]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const,
      Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < t)).mpr
    simpa using (show (b : ℝ) ≤ t by exact_mod_cast hb)
  · intro r hr
    let s := t - r.val
    have hrv := ZMod.val_lt r
    have hrp : 0 < r.val := by
      by_contra! hz
      exact hr ((ZMod.val_eq_zero r).mp (by omega))
    have hs₁ : 1 ≤ s := by dsimp [s]; omega
    have hs₂ : s < t := by dsimp [s]; omega
    have hsCast : (s : ZMod t) = -r := by
      dsimp [s]
      rw [Nat.cast_sub hrv.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    have hmin : min s (t-s) = min r.val (t-r.val) := by dsimp [s]; omega
    have hphase (m : ℕ) : ZMod.stdAddChar (-((m : ZMod t) * r)) =
        phaseAt ((s : ℝ) / (t : ℝ)) m := by
      have hc : -((m : ZMod t) * r) = ((s * m : ℕ) : ZMod t) := by
        rw [Nat.cast_mul, hsCast]
        ring
      rw [hc, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
      unfold phaseAt
      push_cast
      congr 1
      ring
    rw [intervalCoeff_norm, dft_interval hb]
    simp_rw [hphase]
    rw [← hmin]
    exact (normalized_interval_fourier_coeff_bound t s 0 b ht hs₁ hs₂
      (Nat.zero_le b)).trans (min_le_right _ _)

private theorem intervalMask_eq_sum {t b : ℕ} [NeZero t] (m : ZMod t) :
    intervalMask t b m = ∑ r, intervalCoeff t b r * ZMod.stdAddChar (r * m) := by
  have h := congrFun ((ZMod.dft (N := t) (E := ℂ)).symm_apply_apply (intervalMask t b)) m
  rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro r _
  simp only [intervalCoeff, smul_eq_mul]
  ring

def weight (t : ℕ) [NeZero t] (r : ZMod t) (m : ℕ) : ℂ :=
  ZMod.stdAddChar (r*(m:ZMod t))

theorem weight_norm (t : ℕ) [NeZero t] (r : ZMod t) (m : ℕ) : ‖weight t r m‖=1 := by
  simp only [weight,ZMod.stdAddChar_apply,Circle.norm_coe]

private theorem weight_sum {ι : Type*} (t : ℕ) [NeZero t] (r : ZMod t)
    (s : Finset ι) (f : ι → ℕ) :
    weight t r (∑ i ∈ s, f i) = ∏ i ∈ s, weight t r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight,AddChar.map_zero_eq_one]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj,← ih]
    simp only [weight,Nat.cast_add,mul_add,AddChar.map_add_eq_mul]

theorem split_cut {k H : ℕ} (u v : Fin k → ℕ → ℕ) (T : Finset (Fin k → ℕ))
    (hT : ∀ p ∈ T, bounded u v H p) (good : (Fin k → ℕ) → Prop)
    (hord : ∀ p ∈ T, ∀ q ∈ T, good p → ¬good q → score u v p < score u v q) :
    ∃ c : ZMod (period k H) → ℂ,
      (∑ r, ‖c r‖) ≤ 2 + Real.log (period k H) ∧
      ∃ g : ZMod (period k H) → Fin k → ℕ → ℂ,
        (∀ r i x, ‖g r i x‖=1) ∧ ∀ p ∈ T, (if good p then (1:ℂ) else 0) =
          ∑ r, c r * ∏ i, g r i (p i) := by
  classical
  let t := period k H
  have ht : 2≤t := by dsimp [t,period]; omega
  let _ : NeZero t := ⟨by omega⟩
  obtain ⟨b,hb,hcut⟩ := exists_cut u v H T hT good hord
  let c := intervalCoeff t b
  let g (r : ZMod t) (i : Fin k) (x : ℕ) := weight t r (digit (scale k H) (u i x) (v i x))
  refine ⟨c,intervalCoeff_l1 ht hb.le,g,?_,?_⟩
  · exact fun r i x => weight_norm _ _ _
  · intro p hp
    let m := code u v (scale k H) p
    have hm : m<t := by
      have h := code_le u v (hT p hp)
      change code u v (scale k H) p < scale k H*H+3
      omega
    have hi : (if good p then (1:ℂ) else 0) = intervalMask t b (m : ZMod t) := by
      rw [hcut p hp]
      simp [intervalMask, ZMod.val_natCast_of_lt hm, m]
    rw [hi, intervalMask_eq_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hw := weight_sum t r Finset.univ (fun i => digit (scale k H) (u i (p i)) (v i (p i)))
    exact congrArg (c r * ·) hw

def numerator {k : ℕ} (N : ℕ) (A B : Fin k → ℕ) (i : Fin k) (p : ℕ) :=
  p^(A i)*N^(B i)
def denominator {k : ℕ} (B : Fin k → ℕ) (i : Fin k) (p : ℕ) := p^(B i)
def height {k : ℕ} (N : ℕ) (A B : Fin k → ℕ) := N ^ (∑ i, (A i+B i))

theorem powers_bounded {k N : ℕ} (_hN : 1≤N) (A B : Fin k → ℕ) (p : Fin k → ℕ)
    (hp : ∀ i, 1≤p i ∧ p i≤N) :
    bounded (numerator N A B) (denominator B) (height N A B) p := by
  constructor
  · intro i
    have hp1 := (hp i).1
    have h1 : 1 ≤ (p i)^(A i) := Nat.one_le_pow _ _ hp1
    refine ⟨pow_pos (by omega) _,?_⟩
    calc
      (p i)^(B i) ≤ N^(B i) := Nat.pow_le_pow_left (hp i).2 _
      _ = 1*N^(B i) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  · calc
      (∏ i, numerator N A B i (p i)) ≤ ∏ i, N^(A i+B i) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        rw [pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hp i).2 _)
      _ = height N A B := Finset.prod_pow_eq_pow_sum _ _ _

theorem powers_score {k N : ℕ} (hN : 0<N) (A B : Fin k → ℕ) (p : Fin k → ℕ)
    (hp : ∀ i, 0<p i) :
    score (numerator N A B) (denominator B) p =
      (∑ i, (B i:ℝ)*Real.log N) + ∑ i, ((A i:ℝ)-(B i:ℝ))*Real.log (p i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hx : 0<(p i:ℝ) := by exact_mod_cast hp i
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  simp only [slot,numerator,denominator,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (pow_pos hx _).ne' (pow_pos hn _).ne',Real.log_pow]
  ring

/-- One common denominator for the complete original slot vector, even
when it has negative coordinates. No bound on the intercept is involved. -/
theorem clear_slopes {k : ℕ} (a : Fin k → ℚ) :
    ∃ D : ℕ, 0<D ∧ ∃ A B : Fin k → ℕ, ∀ i,
      (D:ℝ)*(a i:ℝ) = (A i:ℝ)-(B i:ℝ) := by
  classical
  let D := ∏ i, (a i).den
  let d (i : Fin k) := ∏ j ∈ (Finset.univ.erase i), (a j).den
  let z (i : Fin k) : ℤ := (d i:ℤ)*(a i).num
  refine ⟨D,Finset.prod_pos (fun i _ => (a i).den_pos),fun i => (z i).toNat,
    fun i => (-(z i)).toNat,?_⟩
  intro i
  have hmul : d i*(a i).den=D := Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
  have hnum : (z i).toNat - ((-(z i)).toNat : ℤ) = z i := by omega
  have hcast : ((z i).toNat:ℝ) - ((-(z i)).toNat:ℝ)=(z i:ℝ) := by exact_mod_cast hnum
  rw [hcast,← hmul,Rat.cast_def]
  dsimp only [z]
  push_cast
  field_simp [(show ((a i).den:ℝ) ≠ 0 by exact_mod_cast (a i).den_nz)]

theorem log_period (k S N : ℕ) (hN : 1≤N) :
    2+Real.log (period k (N^S)) ≤
      2+Real.log ((k:ℝ)+5)+(3*S:ℕ)*Real.log N := by
  have h₁ := Nat.one_le_pow S N hN
  have hp : period k (N^S) ≤ (k+5)*(N^(3*S)) := by
    have he : N^(3*S) = (N^S)^3 := by rw [Nat.mul_comm 3 S,pow_mul]
    rw [he]
    dsimp [period,scale]
    nlinarith [Nat.one_le_pow 3 (N^S) h₁]
  have hlog := Real.log_le_log (show (0:ℝ)<(period k (N^S):ℕ) by
    unfold period; positivity) (by exact_mod_cast hp : ((period k (N^S):ℕ):ℝ) ≤ ((k+5)*(N^(3*S)):ℕ))
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  push_cast at hlog
  rw [Real.log_mul (by positivity) (pow_pos hn _).ne',Real.log_pow] at hlog
  linarith

def affineSum {k : ℕ} (a : Fin k → ℚ) (N : ℕ) (p : Fin k → ℕ) : ℝ :=
  ∑ i, (a i:ℝ)*(Real.log (p i)/Real.log N)

def lowerCut (closed : Bool) (x b : ℝ) : Prop :=
  if closed then x≤b else x<b

/-- The slopes, and hence the polynomial degree and constant, are fixed
before N, every real threshold, the choice of open/closed endpoint,
and any finite slot box. The modes only act on their own integer slot. -/
theorem rational_row {k : ℕ} (a : Fin k → ℚ) :
    ∃ S : ℕ, ∀ N : ℕ, 1<N → ∀ T : Finset (Fin k → ℕ),
      (∀ p ∈ T, ∀ i, 1≤p i ∧ p i≤N) → ∀ b : ℝ, ∀ closed : Bool,
      ∃ c : ZMod (period k (N^S)) → ℂ,
        (∑ r, ‖c r‖) ≤ 2+Real.log ((k:ℝ)+5)+(3*S:ℕ)*Real.log N ∧
        ∃ g : ZMod (period k (N^S)) → Fin k → ℕ → ℂ,
        (∀ r i x, ‖g r i x‖=1) ∧ ∀ p ∈ T,
          (if lowerCut closed (affineSum a N p) b then (1:ℂ) else 0) =
            ∑ r, c r * ∏ i, g r i (p i) := by
  obtain ⟨D,hD,A,B,hAB⟩ := clear_slopes a
  let S := ∑ i, (A i+B i)
  refine ⟨S,?_⟩
  intro N hN T hT b closed
  let u := numerator N A B
  let v := denominator B
  have hp : ∀ p ∈ T, bounded u v (N^S) p :=
    fun p hp => powers_bounded hN.le A B p (hT p hp)
  have hlog : 0<Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hpos : (0:ℝ)<(D:ℝ)*Real.log N := mul_pos (by exact_mod_cast hD) hlog
  have hx (p) (ht : p ∈ T) :
      score u v p = (∑ i, (B i:ℝ)*Real.log N) + ((D:ℝ)*Real.log N)*affineSum a N p := by
    rw [powers_score (by omega : 0<N) A B p (fun i => (hT p ht i).1)]
    congr 1
    rw [affineSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hAB i]
    field_simp [hlog.ne']
  obtain ⟨c,hc,g,hg,he⟩ := split_cut u v T hp
    (fun p => lowerCut closed (affineSum a N p) b) (by
      intro p hp q hq ht hf
      have hl : affineSum a N p < affineSum a N q := by
        cases closed <;> simp only [lowerCut,Bool.false_eq_true,if_false,if_true,
          not_le,not_lt] at ht hf <;> linarith
      rw [hx p hp,hx q hq]
      linarith [mul_lt_mul_of_pos_left hl hpos])
  exact ⟨c,hc.trans (log_period k S N hN.le),g,hg,he⟩

end
end ImbalancedChen.P4AModulusSlotFourierCut
