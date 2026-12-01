import ImbalancedChen.P3BCausalTailNormalizedDefect
import ImbalancedChen.FirstExitFrontierTupleReindex

/-! Uniform quarter moment of the actual reciprocal prime weight.
The geometric shells are in log-coordinate, not in the prime itself.
This pays the noncompact third-prime end without a sharp integral. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

def logCoord (N p : ℕ) : ℝ := Real.log (p:ℝ)/Real.log (N:ℝ)
def primeWeight (p : ℕ) : ℝ := 1/((p:ℝ)-1)
def momentWeight (N p : ℕ) : ℝ := primeWeight p*(logCoord N p)^(1/4:ℝ)

theorem logCoord_pos {N p : ℕ} (hn : 1<N) (hp : 2<p) :
    0 < logCoord N p := by
  unfold logCoord
  exact div_pos (Real.log_pos (by exact_mod_cast (show 1<p by omega)))
    (Real.log_pos (by exact_mod_cast hn))

private theorem weight_nonneg {p : ℕ} (hp : 2<p) : 0≤primeWeight p := by
  unfold primeWeight
  have : (2:ℝ)<p := by exact_mod_cast hp
  exact div_nonneg zero_le_one (by linarith)

private theorem recover_prime {N p : ℕ} (hn : 1<N) (hp : 2<p) :
    (N:ℝ)^logCoord N p=p := by
  have hnR : (1:ℝ)<N := by exact_mod_cast hn
  have hpR : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  unfold logCoord
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<N)]
  rw [show Real.log (N:ℝ)*(Real.log (p:ℝ)/Real.log (N:ℝ))=Real.log (p:ℝ) by
    field_simp [(Real.log_pos hnR).ne']]
  exact Real.exp_log hpR

/-- Mertens controls the mass of every log-coordinate shell [b/16,b).
The constant is independent of N, b, the enumeration cap and exclusions. -/
theorem exists_log_shell_mass_bound :
    ∃ H : ℝ, 0<H ∧ ∀ N : ℕ, 1<N → ∀ b : ℝ, 0<b →
      ∀ S : Finset ℕ,
        (∀ p∈S,p.Prime ∧ 2<p ∧ b/16≤logCoord N p ∧ logCoord N p<b) →
        ∑ p∈S,primeWeight p ≤ H := by
  obtain ⟨K,hK,hM⟩ := MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound
  let H : ℝ := 16*(1+K/Real.log 2)
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0<K := by linarith
  have hH : 0<H := by dsimp [H]; positivity
  refine ⟨H,hH,?_⟩
  intro N hn b hb S hs
  by_cases hem : S=∅
  · simp [hem,hH.le]
  have hnR : (1:ℝ)<N := by exact_mod_cast hn
  let lo := max 2 ((N:ℝ)^(b/16))
  let hi := (N:ℝ)^b
  have hlo : 2≤lo := le_max_left _ _
  have hinterval : ∀ p∈S, lo≤(p:ℝ) ∧ (p:ℝ)<hi := by
    intro p hp
    have h := hs p hp
    have heq := recover_prime hn h.2.1
    refine ⟨max_le (by exact_mod_cast h.2.1.le) ?_,?_⟩
    · rw [←heq]
      exact Real.rpow_le_rpow_of_exponent_le hnR.le h.2.2.1
    · rw [←heq]
      exact Real.rpow_lt_rpow_of_exponent_lt hnR h.2.2.2
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hem
  have hlohi : lo≤hi := ((hinterval p hp).1.trans_lt (hinterval p hp).2).le
  have hprod := hM S (fun p hp=>⟨(hs p hp).1,(hs p hp).2.1⟩)
    lo hi hlo hlohi hinterval
  have hloglo : 0<Real.log lo := Real.log_pos (by linarith)
  have hloglo2 : Real.log 2≤Real.log lo := Real.log_le_log (by norm_num) hlo
  have hloglo16 : b/16*Real.log (N:ℝ)≤Real.log lo := by
    rw [←Real.log_rpow (by positivity : (0:ℝ)<N)]
    exact Real.log_le_log (by positivity) (le_max_right _ _)
  have hloghi : Real.log hi=b*Real.log (N:ℝ) :=
    Real.log_rpow (by positivity) b
  have hratio : Real.log hi/Real.log lo≤16 := by
    apply (div_le_iff₀ hloglo).mpr
    linarith
  have hcorr : 1+K/Real.log lo≤1+K/Real.log 2 := by
    gcongr
  have hprodH : (∏ p∈S,(1-primeWeight p)⁻¹)≤H := by
    apply hprod.trans
    unfold H
    exact mul_le_mul hratio hcorr (by positivity) (by norm_num)
  have hfactor (q : ℕ) (hq : q∈S) : 0<1-primeWeight q := by
    have hq2 : (2:ℝ)<q := by exact_mod_cast (hs q hq).2.1
    unfold primeWeight
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hsum : (∑ p∈S,primeWeight p) ≤ Real.log (∏ p∈S,(1-primeWeight p)⁻¹) := by
    rw [Real.log_prod (fun p hp=>(inv_pos.mpr (hfactor p hp)).ne')]
    apply Finset.sum_le_sum
    intro p hp
    rw [Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos (hfactor p hp)]
  have hpos : 0<(∏ p∈S,(1-primeWeight p)⁻¹) :=
    Finset.prod_pos (fun p hp=>inv_pos.mpr (hfactor p hp))
  exact hsum.trans ((Real.log_le_sub_one_of_pos hpos).trans (by linarith))

private theorem quarter_div_sixteen {b : ℝ} (hb : 0<b) :
    (b/16)^(1/4:ℝ)=b^(1/4:ℝ)/2 := by
  have hroot : (16:ℝ)^(1/4:ℝ)=2 := by
    calc
      _ = ((2:ℝ)^(4:ℝ))^(1/4:ℝ) := by norm_num
      _ = (2:ℝ)^(4*(1/4:ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = 2 := by norm_num
  rw [Real.div_rpow hb.le (by norm_num),hroot]

/-- Finite shell induction; no infinite sum or noncompact limiting
interchange is needed for this uniform moment estimate. -/
private theorem moment_aux
    (H : ℝ) (hH : 0<H)
    (hShell : ∀ N : ℕ, 1<N → ∀ b : ℝ, 0<b →
      ∀ S : Finset ℕ,
        (∀ p∈S,p.Prime ∧ 2<p ∧ b/16≤logCoord N p ∧ logCoord N p<b) →
        ∑ p∈S,primeWeight p ≤ H)
    (N : ℕ) (hn : 1<N) (n : ℕ) (b : ℝ) (hb : 0<b) (S : Finset ℕ)
    (hs : ∀ p∈S,p.Prime ∧ 2<p ∧ b*(1/16:ℝ)^n≤logCoord N p ∧ logCoord N p<b) :
    (∑ p∈S,momentWeight N p) ≤ 2*H*b^(1/4:ℝ) := by
  induction n generalizing b S with
  | zero =>
    have hem : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := hs p hp
      simp only [pow_zero,mul_one] at h
      linarith [h.2.2.1,h.2.2.2]
    simp only [hem,Finset.sum_empty]
    positivity
  | succ n ih =>
    let A := S.filter (fun p=>logCoord N p<b/16)
    let B := S.filter (fun p=>¬logCoord N p<b/16)
    have ha := ih (b/16) (by positivity) A (by
      intro p hp
      have h := hs p (Finset.mem_filter.mp hp).1
      refine ⟨h.1,h.2.1,?_,(Finset.mem_filter.mp hp).2⟩
      convert h.2.2.1 using 1
      rw [pow_succ]
      ring)
    have hbs := hShell N hn b hb B (by
      intro p hp
      have h := hs p (Finset.mem_filter.mp hp).1
      exact ⟨h.1,h.2.1,le_of_not_gt (Finset.mem_filter.mp hp).2,h.2.2.2⟩)
    have hbb : (∑ p∈B,momentWeight N p)≤H*b^(1/4:ℝ) := by
      calc
        _ ≤ ∑ p∈B,primeWeight p*b^(1/4:ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have h := hs p (Finset.mem_filter.mp hp).1
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (logCoord_pos hn h.2.1).le h.2.2.2.le (by norm_num))
            (weight_nonneg h.2.1)
        _ = _ := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hbs (by positivity)
    have hsplit : (∑ p∈A,momentWeight N p)+(∑ p∈B,momentWeight N p)=
        ∑ p∈S,momentWeight N p :=
      Finset.sum_filter_add_sum_filter_not S (fun p=>logCoord N p<b/16) _
    rw [quarter_div_sixteen hb] at ha
    rw [←hsplit]
    linarith only [ha,hbb]

theorem exists_prime_quarter_moment :
    ∃ H : ℝ, 0<H ∧ ∀ N : ℕ, 1<N → ∀ b : ℝ, 0<b →
      ∀ S : Finset ℕ,
        (∀ p∈S,p.Prime ∧ 2<p ∧ logCoord N p<b) →
        (∑ p∈S,momentWeight N p) ≤ H*b^(1/4:ℝ) := by
  obtain ⟨H,hH,hShell⟩ := exists_log_shell_mass_bound
  refine ⟨2*H,by positivity,?_⟩
  intro N hn b hb S hs
  have hnR : (1:ℝ)<N := by exact_mod_cast hn
  have hlogN : 0<Real.log (N:ℝ) := Real.log_pos hnR
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one
    (show 0<(Real.log 2/Real.log (N:ℝ))/b by positivity)
    (show (1/16:ℝ)<1 by norm_num)
  apply moment_aux H hH hShell N hn n b hb S
  intro p hp
  have h := hs p hp
  refine ⟨h.1,h.2.1,?_,h.2.2⟩
  have hp2 : (2:ℝ)≤p := by exact_mod_cast h.2.1.le
  have hmin : Real.log 2/Real.log (N:ℝ)≤logCoord N p :=
    div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hp2) hlogN.le
  exact (by nlinarith only [(lt_div_iff₀ hb).mp hn'] : b*(1/16:ℝ)^n≤Real.log 2/Real.log (N:ℝ)).trans hmin

end
end ImbalancedChen.P3BCausalTailBV
