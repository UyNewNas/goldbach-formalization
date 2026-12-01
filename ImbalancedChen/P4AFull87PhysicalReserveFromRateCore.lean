import ImbalancedChen.P4AUpperTaggedParityCompiler
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The generic finite-wall rate and its pre-N width choice. The same
roughness and policy remain fixed throughout; the width choice does not
select a new beta or depend on the target N. -/
namespace ImbalancedChen.P4AFull87PhysicalReserveFromRate
noncomputable section
open scoped Classical BigOperators Topology
open Filter P4AUpperTaggedParityCompiler

abbrev Keep := ℕ → List ℕ → Bool
abbrev Tags := ℕ → ℕ → List Bool

def WallRate (M : ℕ) (keep : Keep) (tags : Tags) : Prop :=
  ∃ K E : ℝ, 1 < K ∧ 1 < E ∧ ∀ B : ℝ, 0 ≤ B →
    ∀ N cap : ℕ, 2 ≤ N → Even N → ∀ omega v tau : ℝ, 0 < omega → omega ≤ v → v ≤ 1 →
    0 < tau → 3 ≤ (N:ℝ)^omega → E ≤ omega*Real.log (N:ℝ) →
    (B/omega)*changedMass (keep N) (tags N) N cap ((N:ℝ)^omega) ((N:ℝ)^v) tau ≤
      ((M : ℝ)*150*B*tau+(M : ℝ)*10*B*K/Real.log (N:ℝ))/omega^5

theorem choose_width {M : ℕ} {keep : Keep} {tags : Tags} (h : WallRate M keep tags)
    (B omega v eta : ℝ) (hB : 0 < B) (hw : 0 < omega) (hv : omega ≤ v) (h1 : v ≤ 1)
    (heta : 0 < eta) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
    ∀ cap : ℕ, ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
    (B/omega)*changedMass (keep N) (tags N) N cap ((N:ℝ)^omega) ((N:ℝ)^v) tau < eta := by
  obtain ⟨K,E,hK,hE,hh⟩ := h
  let A := (M:ℝ)*150*B
  let D := (M:ℝ)*10*B*K
  let G := eta*omega^5/4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  let t := G/(A+1)
  have htp : 0 < t := div_pos hG (by positivity)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_rpow_atTop hw).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 3 ≤ (N:ℝ)^omega ∧
      E/omega ≤ Real.log (N:ℝ) ∧ D/G ≤ Real.log (N:ℝ) := by
    filter_upwards [eventually_ge_atTop 2,hpow.eventually (eventually_ge_atTop 3),
      hlog.eventually (eventually_ge_atTop (E/omega)),
      hlog.eventually (eventually_ge_atTop (D/G))] with N h1 h2 h3 h4 using ⟨h1,h2,h3,h4⟩
  obtain ⟨N0,hN0⟩ := eventually_atTop.1 hlarge
  refine ⟨t,htp,N0,(hN0 _ le_rfl).1,?_⟩
  intro N hN hEven cap tau ht hsmall
  obtain ⟨hn,h3,he,hd⟩ := hN0 N hN
  have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hwlog : E ≤ omega*Real.log (N:ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hw).mp he
  apply (hh B hB.le N cap hn hEven omega v tau hw hv h1 ht h3 hwlog).trans_lt
  apply (div_lt_iff₀ (pow_pos hw 5)).mpr
  have h1' : A*tau ≤ G := by
    have hx := (le_div_iff₀ (by positivity : 0 < A+1)).mp hsmall
    nlinarith
  have h2' : D/Real.log (N:ℝ) ≤ G := by
    apply (div_le_iff₀ hl).mpr
    simpa only [mul_comm] using (div_le_iff₀ hG).mp hd
  change A*tau+D/Real.log (N:ℝ) < _
  dsimp only [G] at h1' h2'
  linarith [mul_pos heta (pow_pos hw 5)]

end
end ImbalancedChen.P4AFull87PhysicalReserveFromRate
