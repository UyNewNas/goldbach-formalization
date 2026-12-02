import ImbalancedChen.P5OriginalLowerGainCompactLimit
import ImbalancedChen.P5OriginalOrdinaryStartBound

open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
open P2OriginalLowerCompactStartCapConstructor

example
    (S : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto (fun n => lowerGainThreeIntegral S (m n) (e n) (rho n)) atTop
      (nhds (lowerGainIdealThreeIntegral S)) := by
  exact tendsto_lowerGainThreeIntegral_compact S m e rho he hrho hrhoMax hmesh he0 hrho0 hd0

example
    (S : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto (fun n => lowerGainFourIntegral S (m n) (e n) (rho n)) atTop
      (nhds (lowerGainIdealFourIntegral S)) := by
  exact tendsto_lowerGainFourIntegral_compact S m e rho he hrho hrhoMax hmesh he0 hrho0 hd0

example
    (S : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n)
    (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (nhds 0))
    (hrho0 : Tendsto rho atTop (nhds 0))
    (hd0 : Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) atTop (nhds 0)) :
    Tendsto (fun n => lowerGainFiveIntegral S (m n) (e n) (rho n)) atTop
      (nhds (lowerGainIdealFiveIntegral S)) := by
  exact tendsto_lowerGainFiveIntegral_compact S m e rho he hrho hrhoMax hmesh he0 hrho0 hd0

example
    (Sa Sh : CompactStart) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n) (hrhoMax : ∀ n,rho n≤1/2500)
    (hma : ∀ n,logPrimeMeshStep (Sa.epsilon:ℝ) (startCutoff Sa.start:ℝ) (m n)<(e n:ℝ)/10)
    (hmh : ∀ n,logPrimeMeshStep (Sh.epsilon:ℝ) (startCutoff Sh.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Tendsto (fun n => (e n:ℝ)) atTop (𝓝 0))
    (hrho0 : Tendsto rho atTop (𝓝 0))
    (hda : Tendsto (fun n => logPrimeMeshStep (Sa.epsilon:ℝ)
      (startCutoff Sa.start:ℝ) (m n)) atTop (𝓝 0))
    (hdh : Tendsto (fun n => logPrimeMeshStep (Sh.epsilon:ℝ)
      (startCutoff Sh.start:ℝ) (m n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      3*(lowerGainThreeIntegral Sa (m n) (e n) (rho n) +
         lowerGainFourIntegral Sa (m n) (e n) (rho n) +
         lowerGainFiveIntegral Sa (m n) (e n) (rho n)) +
        (lowerGainThreeIntegral Sh (m n) (e n) (rho n) +
         lowerGainFourIntegral Sh (m n) (e n) (rho n) +
         lowerGainFiveIntegral Sh (m n) (e n) (rho n))) atTop
      (𝓝 (3*(lowerGainIdealThreeIntegral Sa + lowerGainIdealFourIntegral Sa +
          lowerGainIdealFiveIntegral Sa) +
        (lowerGainIdealThreeIntegral Sh + lowerGainIdealFourIntegral Sh +
          lowerGainIdealFiveIntegral Sh))) := by
  exact tendsto_lowerGain_grouped_compact Sa Sh m e rho he hrho hrhoMax hma hmh he0 hrho0 hda hdh

example
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (eta : ℝ) (heta : 0<eta) :
    ∃ (m : ℕ) (e : ℚ) (rho : ℝ), 0<e ∧ 0<rho ∧ rho≤1/2500 ∧
      logPrimeMeshStep (Sa.epsilon:ℝ) (startCutoff Sa.start:ℝ) m<(e:ℝ)/10 ∧
      logPrimeMeshStep (Sh.epsilon:ℝ) (startCutoff Sh.start:ℝ) m<(e:ℝ)/10 ∧
      |(3*(lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
            lowerGainFiveIntegral Sa m e rho) +
          (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
            lowerGainFiveIntegral Sh m e rho)) -
        (3*(lowerGainIdealThreeIntegral Sa + lowerGainIdealFourIntegral Sa +
            lowerGainIdealFiveIntegral Sa) +
          (lowerGainIdealThreeIntegral Sh + lowerGainIdealFourIntegral Sh +
            lowerGainIdealFiveIntegral Sh))|<eta ∧
      Tendsto (fun N : ℕ =>
        (3*(actualLowerStageGain Sa m e rho (417/5000) 2 N +
            actualLowerStageGain Sa m e rho (417/5000) 3 N +
            actualLowerStageGain Sa m e rho (417/5000) 4 N) +
          (actualLowerStageGain Sh m e rho (19/125) 2 N +
            actualLowerStageGain Sh m e rho (19/125) 3 N +
            actualLowerStageGain Sh m e rho (19/125) 4 N)) *
          Real.log (N:ℝ)/singularSeries N)
        (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
        (𝓝 (3*(lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
              lowerGainFiveIntegral Sa m e rho) +
            (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
              lowerGainFiveIntegral Sh m e rho))) := by
  exact exists_originalLowerGain_common_compact_limit Sa Sh hSa hSh eta heta

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainThreeIntegral_compact
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainFourIntegral_compact
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGainFiveIntegral_compact
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_lowerGain_grouped_compact
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerGain_common_compact_limit

/-!
Include after importing ImbalancedChen.P5OriginalOrdinaryStartBound.
This closed audit theorem states the original real B_ord expression
literally, with no parameters, premises, helper functional or polynomial.
-/

theorem F089BordAudit_original_expression :
    ImbalancedChen.P5OriginalCoefficientArithmetic.ordinaryStartChange ≤
      (4 / (19 / 125 : ℝ)) *
        ImbalancedChen.thirdTailLowerFactor
          ((249 / 448 : ℝ) / (19 / 125 : ℝ)) -
      4 * ((1 / (19 / 125 : ℝ) + 1) *
        ImbalancedChen.thirdTailLowerFactor
          ((1 + (19 / 125 : ℝ)) / (2 * (19 / 125 : ℝ))) -
        ImbalancedChen.thirdTailLowerFactor (249 / 50 : ℝ)) := by
  exact ImbalancedChen.P5OriginalOrdinaryStartBound.original_ordinaryStartChange_le_Bord

#print F089BordAudit_original_expression
#print axioms F089BordAudit_original_expression
#print axioms ImbalancedChen.P5OriginalOrdinaryStartBound.original_ordinaryStartChange_le_Bord

