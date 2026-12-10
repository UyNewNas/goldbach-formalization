import ImbalancedChen.P3BActualFarLowBetaLowProjection

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily

private theorem lowDiscrepancy_lowBetaAtom_full (R N : ℕ) (d : MediumAtom) (q : ℕ) :
    lowDiscrepancy R N (lowBetaAtom d (∑ m ∈ d.betaCarrier, ‖d.beta m‖)) q =
      lowDiscrepancy R N d q := by
  unfold lowDiscrepancy
  congr 1
  apply Finset.sum_congr rfl
  intro chi hchi
  have hb : bdhAmplitude (lowBetaAtom d (∑ m ∈ d.betaCarrier, ‖d.beta m‖)).betaCarrier
      (lowBetaAtom d (∑ m ∈ d.betaCarrier, ‖d.beta m‖)).beta 1 q chi =
        bdhAmplitude d.betaCarrier d.beta 1 q chi := by
    unfold bdhAmplitude
    change (∑ n ∈ d.betaCarrier, if Nat.Coprime n 1 then
      lowBeta d (∑ m ∈ d.betaCarrier, ‖d.beta m‖) n * star (chi (n : ZMod q)) else 0) = _
    apply Finset.sum_congr rfl
    intro n hn
    have hle : ‖d.beta n‖ ≤ ∑ m ∈ d.betaCarrier, ‖d.beta m‖ :=
      Finset.single_le_sum (fun m _ => norm_nonneg (d.beta m)) hn
    rw [lowBeta, if_neg (not_lt.mpr hle)]
  rw [hb]
  rfl

theorem eventually_owner_full_lowProjection_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank,
        (∑ q ∈ Icc 1 ⌊(N:ℝ)^(3/5:ℝ)⌋₊,
          ‖lowDiscrepancy ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^((P+2)+2097158)⌋₊
            N (s.ownerAtom owner) q‖) ≤
          C*(N:ℝ)/Real.log (N:ℝ)^(P+2) := by
  obtain ⟨C,hC,h⟩ := eventually_owner_lowBeta_lowProjection_logAccuracy P K hK
    (b:=b) hwidth hζ hζmax hκ hgap
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hN
  intro s hs owner ho
  let d := s.ownerAtom owner
  have hpay := hN s hs owner ho (∑ m ∈ d.betaCarrier, ‖d.beta m‖)
  simpa only [d,lowDiscrepancy_lowBetaAtom_full] using hpay

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_owner_full_lowProjection_logAccuracy
