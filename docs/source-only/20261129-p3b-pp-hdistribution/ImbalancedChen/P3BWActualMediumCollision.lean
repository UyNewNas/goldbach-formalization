import ImbalancedChen.P3BWMediumDyadicBoxes
import ImbalancedChen.P3BMediumSquarefreeRemoval

/-! Pay squarefree removal on the actual W-close/W-gap modulus boxes.
The same fixed fine-label coefficient, real cutoff, small Rosser rank
and original discrepancy are used throughout. The strict physical cap
comes from the proved W budget, not an independent support premise.
-/
namespace ImbalancedChen.Part3.ActualWSmallThirdAttachment
noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open ActualWThreeCapacityRun ActualWResidualCompletion ActualWFineWordAdapter
open ActualWCloseFullRepair ActualWCloseSameKeyMonomials ActualWSameKeyMonomials
open ActualAttachedRoughFrontier VariableEnvelope P3BCausalTailBV

theorem eventually_actual_row4_halfOpen_collision_paid
    (B K L : ℕ) (e h tau epsilon zeta kap C c0 eta : ℝ)
    (hK : 1≤K) (hCK : 4*C≤(K:ℝ)) (heta : 0<eta)
    (he0 : 0<e) (he : e≤1/384) (hz : 0<zeta)
    (hz' : 2*zeta≤e/128) (hk0 : 0≤kap) (hk : kap≤zeta/200000)
    (hC : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (base : MediumAtom) (i : ℕ × ℕ × ℕ),
      1≤base.U → 1≤base.V →
      Real.exp (Real.exp 1)<base.scale → base.scale≤C*(N:ℝ) →
      c0*base.scale≤(base.residue.natAbs:ℝ) →
      base.residue=(N:ℤ) → (N:ℝ)≤base.scale^(1+kap) →
      base.scale^(2*zeta)≤base.U → base.U≤base.scale^(1/3+zeta/2) →
      (∀ n∈base.alphaCarrier, ‖base.alpha n‖≤1) →
      (∀ n∈base.alphaCarrier, base.alpha n≠0 → ∀ p:ℕ, p.Prime → p∣n →
        base.scale^(1/(Real.log (Real.log base.scale))^3)<(p:ℝ)) →
      (∀ m∈base.betaCarrier, ‖base.beta m‖≤(m.divisors.card:ℝ)^B) →
      ∀ (m cap k : ℕ), 3≤k → ∀ (z : ℝ) (weight : ℕ → ℝ),
      let w := (N:ℝ)^eta
      ∀ (state : FirstExitDepthState ℕ),
      state ∈ firstExitDepthFrontier k
        (actualExtendedThirdCompactUpperPolicy e h m N) weight [] true 1
        (roughPrimeUniverse N cap w z) →
      0≤tau → tau≤e/64 → tau*(k+1)≤e/2 →
      epsilon≤e/128 → actualExtendedThirdDyadicStep m≤e/32 →
      ∀ j : ActualExtendedThirdDyadicLabel m, j∈actualExtendedThirdCompactCells e h m →
      primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
        actualExtendedThirdOwnedCell m j →
      actualExtendedThirdDyadicHi m j 0 ≤ mu - 4*e →
      ∀ t : Fin 3 → ℝ, t∈actualExtendedThirdPhysicalCell m j →
      actualExtendedThirdLeastWinningIndex e m j=4 →
      ∀ (p labels : Fin 3 → ℕ) (primeTail labelTail : List ℕ),
      state.selectedPrefix.reverse=p 0::p 1::p 2::primeTail →
      state.selectedPrefix.reverse∈actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
        (labels 0::labels 1::labels 2::labelTail) →
      let A := base.U/base.scale^zeta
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
      let full : MediumAtom := { base with
        gamma1 := fun q => (g12 out.left q:ℂ)
        gamma2 := fun q => (g12 out.middle q:ℂ)
        gamma3 := fun q => (g3 q:ℂ) }
      let d := full.halfOpenModulusBox i
      ‖d.signedError - ∑ q∈d.physicalFactorModuli,
        if Squarefree q then d.groupedFactorGamma q*d.discrepancy q else 0‖
        ≤(N:ℝ)/(Real.log (N:ℝ))^L := by
  filter_upwards [eventually_actual_row4_mediumAdmissible_of_active B e h tau epsilon zeta kap C c0
      he0 he hz hz' hk0 hk hC,
    eventually_W_capacity_of_local_window hC hz (by linarith),
    eventually_medium_squarefree_removal_actual_smallRosser B K L hK heta,
    eventually_ge_atTop (2:ℕ), (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with N hlic hcapW hcollision hN hlog
  change 1≤Real.log (N:ℝ) at hlog
  intro base i hU hV hlarge hxC hlo hres hhi hUl hUh ha hr hb
  intro m cap k hkr z weight w state hstate htau0 htau hw heps hmesh
  intro j hj ho hf t ht hwin p labels primeTail labelTail hs hatom
  intro A input out beta small Cword R g g12 g3 full d
  have hx : 1<base.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hlarge
  obtain ⟨hA,hAu,_⟩ := hcapW base.scale base.U hx hxC hUl hUh
  let seed := base.halfOpenModulusBox i
  let a : MediumAtom := {seed with
    gamma1 := fun q => (g12 out.left q:ℂ)
    gamma2 := fun q => (g12 out.middle q:ℂ)
    gamma3 := fun q => (g3 q:ℂ)}
  have hQ (n : ℕ) : (1:ℝ)≤((2^n:ℕ):ℝ) := by
    exact_mod_cast Nat.one_le_pow n 2 (by omega)
  have hresNat : seed.residue.natAbs=N := by
    change base.residue.natAbs=N
    rw [hres,Int.natAbs_natCast]
  have hlic' :
      ((∃ q∈factorCarrier a.Q1,a.gamma1 q≠0) →
       (∃ q∈factorCarrier a.Q2,a.gamma2 q≠0) →
       (∃ q∈factorCarrier a.Q3,a.gamma3 q≠0) →
       MediumAdmissible B (zeta/2000) kap c0 a) ∧
      (∀ q,a.gamma1 q≠0 → RoughPrimeSupportedAt w q) ∧
      (∀ q,a.gamma2 q≠0 → RoughPrimeSupportedAt w q) ∧
      (∀ q,a.gamma3 q≠0 → ∃ s∈actualSmallRosserSupport N cap w, ∃ r : ℕ,
        q=s*r ∧ RoughPrimeSupportedAt w r) :=
    hlic seed hU hV (hQ i.1) (hQ i.2.1) (hQ i.2.2) hlarge hxC hlo hresNat hhi hUl hUh ha hr hb
      m cap k hkr w z weight state hstate htau0 htau hw heps hmesh j hj ho hf t ht hwin
      p labels primeTail labelTail hs hatom
  have hphys := actual_row4_tensor_nonzero_support_cap e h tau epsilon m N cap k hkr w z weight state
    hstate hN he0 he htau0 htau hw heps hmesh hj ho hf ht hwin
    p labels primeTail labelTail hs hatom A hA hAu
  dsimp only at hphys
  have nonzero {u : ℂ} {P : Prop} [Decidable P] (h : (if P then u else 0)≠0) : u≠0 := by
    intro hz
    exact h (by simp [hz])
  have nz1 (q : ℕ) (hn : d.gamma1 q≠0) : a.gamma1 q≠0 := nonzero hn
  have nz2 (q : ℕ) (hn : d.gamma2 q≠0) : a.gamma2 q≠0 := nonzero hn
  have nz3 (q : ℕ) (hn : d.gamma3 q≠0) : a.gamma3 q≠0 := nonzero hn
  have hwit (q : ℕ) (hn : d.groupedFactorGamma q≠0) :
      ∃ r∈d.physicalFactorFiber q, d.complexFactorGamma r≠0 := by
    by_contra hh
    apply hn
    unfold MediumAtom.groupedFactorGamma
    exact sum_eq_zero (fun r hr => by
      by_contra hne
      exact hh ⟨r,hr,hne⟩)
  have hmodcap (q : ℕ) (_hq : q∈d.physicalFactorModuli) (hn : d.groupedFactorGamma q≠0) :
      q≤Nat.floor ((N:ℝ)^(1-e/32)) := by
    obtain ⟨r,hr,hnr⟩ := hwit q hn
    obtain ⟨hm,heq⟩ := mem_filter.mp hr
    have hp : d.gamma1 r.1*d.gamma2 r.2.1*d.gamma3 r.2.2≠0 := hnr
    obtain ⟨hp12,hp3⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨hp1,hp2⟩ := mul_ne_zero_iff.mp hp12
    have h1 : g12 out.left r.1≠0 := by
      intro hz; exact nz1 _ hp1 (by change (g12 out.left r.1:ℂ)=0; rw [hz,Complex.ofReal_zero])
    have h2 : g12 out.middle r.2.1≠0 := by
      intro hz; exact nz2 _ hp2 (by change (g12 out.middle r.2.1:ℂ)=0; rw [hz,Complex.ofReal_zero])
    have h3 : g3 r.2.2≠0 := by
      intro hz; exact nz3 _ hp3 (by change (g3 r.2.2:ℂ)=0; rw [hz,Complex.ofReal_zero])
    rw [←heq]
    exact (hphys.2 _ _ _ h1 h2 h3).2.2.2
  by_cases hact : ∃ q∈d.physicalFactorModuli,d.groupedFactorGamma q≠0
  · obtain ⟨q,hq,hn⟩ := hact
    obtain ⟨r,hr',hnr⟩ := hwit q hn
    obtain ⟨hm,_⟩ := mem_filter.mp hr'
    obtain ⟨hm1,hm23⟩ := mem_product.mp hm
    obtain ⟨hm2,hm3⟩ := mem_product.mp hm23
    have hp : d.gamma1 r.1*d.gamma2 r.2.1*d.gamma3 r.2.2≠0 := hnr
    obtain ⟨hp12,hp3⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨hp1,hp2⟩ := mul_ne_zero_iff.mp hp12
    obtain ⟨hU',hV',hQ1,hQ2,hQ3,hx',hlo',hhi',hg1,hg2,hg3,hg4,ha',hr'',hb',hγ1,hγ2,hγ3⟩ :=
      hlic'.1 ⟨r.1,hm1,nz1 _ hp1⟩ ⟨r.2.1,hm2,nz2 _ hp2⟩ ⟨r.2.2,hm3,nz3 _ hp3⟩
    have mask {u : ℂ} {q N : ℕ} {P : Prop} [Decidable P]
        (h : ‖u‖≤1 ∧ (u≠0 → Nat.Coprime q N)) :
        ‖(if P then u else 0)‖≤1 ∧ ((if P then u else 0)≠0 → Nat.Coprime q N) := by
      by_cases hp : P
      · simpa only [if_pos hp] using h
      · simp [hp]
    have hd : MediumAdmissible B (zeta/2000) kap c0 d :=
      ⟨hU',hV',hQ1,hQ2,hQ3,hx',hlo',hhi',hg1,hg2,hg3,hg4,ha',hr'',hb',
        fun q hq => mask (hγ1 q hq),fun q hq => mask (hγ2 q hq),
        fun q hq => mask (hγ3 q hq)⟩
    have hM : 4*d.scale≤((K*N:ℕ):ℝ) := by
      change 4*base.scale≤((K*N:ℕ):ℝ)
      rw [Nat.cast_mul]
      calc
        _ ≤ 4*(C*(N:ℝ)) := mul_le_mul_of_nonneg_left hxC (by norm_num)
        _ = (4*C)*(N:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg _)
    exact hcollision (zeta/2000) kap c0 d (Nat.floor ((N:ℝ)^(1-e/32))) cap
      hd hres hM hphys.1
      (fun q _ hn => hlic'.2.1 q (nz1 q hn))
      (fun q _ hn => hlic'.2.2.1 q (nz2 q hn))
      (fun q _ hn => hlic'.2.2.2 q (nz3 q hn)) hmodcap
  · have hz (q : ℕ) (hq : q∈d.physicalFactorModuli) : d.groupedFactorGamma q=0 := by
      by_contra hn
      exact hact ⟨q,hq,hn⟩
    have he : d.signedError=0 := by
      rw [d.signedError_eq_groupedFactorGamma]
      exact sum_eq_zero (fun q hq => by rw [hz q hq,zero_mul])
    have hs : (∑ q∈d.physicalFactorModuli,
        if Squarefree q then d.groupedFactorGamma q*d.discrepancy q else 0)=0 :=
      sum_eq_zero (fun q hq => by rw [hz q hq,zero_mul]; split_ifs <;> rfl)
    rw [he,hs,sub_self,norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

end
end ImbalancedChen.Part3.ActualWSmallThirdAttachment
