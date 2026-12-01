import ImbalancedChen.P3BM001ActualHBBoxSW
import ImbalancedChen.P3BWActualMediumAdmissible

/-!
The occupied row-4 W modulus box on an original first-medium HB row.
The actual convolution and principal coefficient come from Row.atom.
The three literal W coefficients and the exact half-open owners are
the ones licensed by the original row-4 monomial argument.
-/

namespace ImbalancedChen.Part3.ActualWSmallThirdAttachment

noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open ActualWThreeCapacityRun ActualWResidualCompletion ActualWFineWordAdapter
open ActualWCloseFullRepair ActualWCloseSameKeyMonomials ActualWSameKeyMonomials
open ActualAttachedRoughFrontier VariableEnvelope P3BActualMediumFamily P3BCausalTailBV

/-- The actual first-medium HB convolution can be fed directly to the
occupied actual row-4 W modulus licence. Every half-open box has zero
signed error or all original medium admissibility fields. -/
theorem actualHBRow4_halfOpen_admissible_or_zero
    (K : ℕ) (hK : 2 ≤ K) {b kappa width kap zeta e h tau epsilon : ℝ}
    (hwidth : 0 < width) (hkap : 0 < kap) (hz : 0 < zeta)
    (hgap : 1/(1+kap) < 1-kappa-width)
    (he0 : 0 < e) (he : e ≤ 1/384)
    (hz' : 2*zeta ≤ e/128) (hk : kap ≤ zeta/200000) :
    let c0 := 1 / (2048 * Real.exp width)
    ∃ N0 : ℕ, ∀ (row : Row K b kappa width zeta), N0 ≤ row.N →
      ∀ (i : ℕ × ℕ × ℕ) (m cap k : ℕ), 3 ≤ k → ∀ (w z : ℝ) (weight : ℕ → ℝ)
        (state : FirstExitDepthState ℕ),
      state ∈ firstExitDepthFrontier k
        (actualExtendedThirdCompactUpperPolicy e h m row.N) weight [] true 1
        (roughPrimeUniverse row.N cap w z) →
      0 ≤ tau → tau ≤ e/64 → tau*(k+1) ≤ e/2 →
      epsilon ≤ e/128 → actualExtendedThirdDyadicStep m ≤ e/32 →
      ∀ j : ActualExtendedThirdDyadicLabel m, j ∈ actualExtendedThirdCompactCells e h m →
      primeHistoryLogCoordinates (row.N:ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
        actualExtendedThirdOwnedCell m j →
      actualExtendedThirdDyadicHi m j 0 ≤ mu-4*e →
      ∀ t : Fin 3 → ℝ, t ∈ actualExtendedThirdPhysicalCell m j →
      actualExtendedThirdLeastWinningIndex e m j = 4 →
      ∀ (p labels : Fin 3 → ℕ) (primeTail labelTail : List ℕ),
      state.selectedPrefix.reverse = p 0::p 1::p 2::primeTail →
      state.selectedPrefix.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset row.N tau)
        (labels 0::labels 1::labels 2::labelTail) →
      let N := row.N
      let A := row.atom.U/row.atom.scale^zeta
      let input := labels 0::labels 1::labels 2::labelTail
      let out := row4Slots N e tau m j t A labels labelTail
      let beta := fun s : ℕ =>
        if 0≤(-1:ℝ)^input.length then actualSmallRosserPlus N cap w ((N:ℝ)^epsilon) s
        else actualSmallRosserMinus N cap w ((N:ℝ)^epsilon) s
      let small := (actualSmallRosserSupport N cap w).filter (fun s => beta s≠0)
      let Cword := fun word : List ℕ => (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word).image List.prod
      let R := (Cword out.right).filter (fun q => RoughPrimeSupportedAt w q)
      let g := fun (word : List ℕ) (q : ℕ) =>
        if Nat.Coprime q N then actualNormalizedPrimeTupleCoefficient
          (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word) word.length q else 0
      let g12 := fun (word : List ℕ) (q : ℕ) => if RoughPrimeSupportedAt w q then g word q else 0
      let g3 := smallRoughRho small R (g out.right) beta beta
      let full : MediumAtom := { row.atom with
        gamma1 := fun q => (g12 out.left q:ℂ)
        gamma2 := fun q => (g12 out.middle q:ℂ)
        gamma3 := fun q => (g3 q:ℂ) }
      let d := full.halfOpenModulusBox i
      d.signedError = 0 ∨ MediumAdmissible 11 (zeta/2000) kap c0 d := by
  intro c0
  let C : ℝ := 2048 * Real.exp width
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨N1,hfamily⟩ := exists_actual_medium_family_nonmodulus_licences
    K hK (b := b) hwidth hkap hz hgap
  obtain ⟨N2,hlic⟩ := eventually_atTop.mp
    (ImbalancedChen.Part3.ActualWSmallThirdAttachment.eventually_actual_row4_mediumAdmissible_of_active
      11 e h tau epsilon zeta kap C c0
      he0 he hz hz' hkap.le hk hC)
  refine ⟨max N1 N2, ?_⟩
  intro row hN i m cap k hkr w z weight state hstate htau0 htau hw heps hmesh j hj ho hf t ht hwin p labels
    primeTail labelTail hs hatom N A input out beta small Cword R g g12 g3 full d
  let I := {s : Row K b kappa width zeta // N1 ≤ s.N}
  let s : I := ⟨row,(le_max_left _ _).trans hN⟩
  obtain ⟨hU,hV,hlarge,hlo,hhi,hUl,hUh,ha,hr,hb⟩ := hfamily.2 s
  have hres : row.atom.residue.natAbs = row.N := by
    rw [row.atom_residue, Int.natAbs_natCast]
  have hxC : row.atom.scale ≤ C*(row.N:ℝ) := by
    have hp : row.atom.scale / C ≤ (row.N:ℝ) := by
      simpa only [s,c0,C,div_eq_mul_inv,one_mul,mul_comm,hres] using hlo
    have hp' : row.atom.scale ≤ (row.N:ℝ)*C := (div_le_iff₀ hC).mp hp
    simpa only [mul_comm] using hp'
  have hhi' : (row.N:ℝ) ≤ row.atom.scale^(1+kap) := by
    simpa only [s,hres] using hhi
  let seed := row.atom.halfOpenModulusBox i
  have hQ (j : ℕ) : (1:ℝ) ≤ ((2^j:ℕ):ℝ) := by
    exact_mod_cast Nat.one_le_pow j 2 (by omega)
  have hwitness := hlic N ((le_max_right _ _).trans hN)
    seed hU hV (hQ i.1) (hQ i.2.1) (hQ i.2.2) hlarge hxC hlo hres hhi'
    hUl hUh ha hr hb m cap k hkr w z weight state hstate htau0 htau hw heps hmesh
    j hj ho hf t ht hwin p labels primeTail labelTail hs hatom
  exact MediumAtom.halfOpenModulusBox_admissible_or_zero full i 11 (zeta/2000) kap c0 hwitness.1

end

end ImbalancedChen.Part3.ActualWSmallThirdAttachment
