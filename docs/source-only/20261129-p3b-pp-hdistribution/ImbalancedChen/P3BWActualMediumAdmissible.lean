import ImbalancedChen.P3BCausalWLocalMedium

/-! Instantiate the literal row-4 tensor on every occupied dyadic
modulus box. The three endpoint monomials come from the same fixed
fine-label bins; no independent tuplewise allocation is used.
The arithmetic sequence licences are those of P3BActualMediumFamily.
-/
namespace ImbalancedChen.Part3.ActualWSmallThirdAttachment
noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open ActualWThreeCapacityRun ActualWResidualCompletion ActualWFineWordAdapter
open ActualWCloseFullRepair ActualWCloseSameKeyMonomials ActualWSameKeyMonomials
open ActualAttachedRoughFrontier VariableEnvelope
open P3BCausalTailBV

/-- The full same-key budgets, including the first-bin bound which the
tuplewise small-attachment statement alone does not export. -/
theorem actual_row4_key_budget
    (e h sigma epsilon : ℝ) (m N cap k : ℕ) (hk : 3 ≤ k) (w z : ℝ) (weight : ℕ → ℝ)
    (state : FirstExitDepthState ℕ)
    (hstate : state ∈ firstExitDepthFrontier k
      (actualExtendedThirdCompactUpperPolicy e h m N) weight [] true 1
      (roughPrimeUniverse N cap w z))
    (hN : 2 ≤ N) (he0 : 0 < e) (he : e ≤ 1 / 384)
    (hsigma0 : 0 ≤ sigma) (hsigma : sigma ≤ e / 64)
    (hwidth : sigma * (k + 1) ≤ e / 2) (heps : epsilon ≤ e / 128)
    (hmesh : actualExtendedThirdDyadicStep m ≤ e / 32)
    {j : ActualExtendedThirdDyadicLabel m} (hj : j ∈ actualExtendedThirdCompactCells e h m)
    (howned : primeHistoryLogCoordinates (N : ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
      actualExtendedThirdOwnedCell m j)
    (hfull : actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e)
    {t : Fin 3 → ℝ} (ht : t ∈ actualExtendedThirdPhysicalCell m j)
    (hwinner : actualExtendedThirdLeastWinningIndex e m j = 4)
    (p labels : Fin 3 → ℕ) (primeTail labelTail : List ℕ)
    (hshape : state.selectedPrefix.reverse = p 0 :: p 1 :: p 2 :: primeTail)
    (hatom : state.selectedPrefix.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma)
      (labels 0 :: labels 1 :: labels 2 :: labelTail))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    let key := fun l => (actualPrimeFineLabelIntegerUpper N sigma l : ℝ)
    let out := row4Slots N e sigma m j t A labels labelTail
    Positive key out ∧ wp key out.left ≤ A ∧
    Monomials (N : ℝ) (e / 128) A (wp key out.left) (wp key out.middle)
      ((N : ℝ) ^ epsilon * wp key out.right) := by
  intro key out
  have hpre : Positive key out ∧ wp key out.left ≤ A ∧
      Monomials (N:ℝ) (e/64) A (wp key out.left) (wp key out.middle) (wp key out.right) := by
    by_cases hc : wInner (t 0) (t 1) (t 2) - v (t 0) ≤ e/4
    · obtain ⟨hp,hl,hm,_⟩ := actual_W_close_same_key_monomials
        e h sigma m N cap k hk w z weight state hstate hN he0 he
        hsigma0 hsigma hwidth hmesh hj howned hfull ht hwinner hc p primeTail hshape
        (labels 0) (labels 1 :: labels 2 :: labelTail) hatom A hA hAupper
      simpa only [key,out,row4Slots,if_pos hc] using And.intro hp (And.intro hl hm)
    · obtain ⟨hp,hl,hm,_⟩ := actual_W_gap_same_key_monomials
        e h sigma m N cap k hk w z weight state hstate hN he0 he
        hsigma0 hsigma hwidth hmesh hj howned hfull ht hwinner (lt_of_not_ge hc)
        p labels primeTail labelTail hshape hatom A hA hAupper
      simpa only [key,out,row4Slots,if_neg hc] using And.intro hp (And.intro hl hm)
  obtain ⟨hp,hl,hm⟩ := hpre
  refine ⟨hp,hl,?_⟩
  have hNr : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN0 : (0:ℝ)<N := zero_lt_one.trans hNr
  have hh := third_attachment_monomials hNr (zero_lt_one.trans_le hA)
    hp.1 hp.2.1 hp.2.2 (Real.rpow_pos_of_pos hN0 epsilon) le_rfl
    (show epsilon≤e/64 by linarith) hm
  simpa only [show (e/64)/2=e/128 by ring] using hh

private theorem fineWord_product_le_key (N : ℕ) (tau : ℝ) (word : List ℕ)
    {q : ℕ} (hq : q∈(actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word).image List.prod) :
    (q:ℝ)≤wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l:ℝ)) word := by
  obtain ⟨ps,hps,rfl⟩ := mem_image.mp hq
  have h := actualPrimeSlotBox_prod_le_upper (actualPrimeFineLabelFinset N tau)
    (actualPrimeFineLabelIntegerUpper N tau) word
    (fun _ _ _ hq => actualPrimeFineLabelFinset_le_integerUpper hq) ps hps
  have heq : ((word.map (actualPrimeFineLabelIntegerUpper N tau)).prod:ℝ) =
      wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l:ℝ)) word := by
    clear hps hq h
    induction word with
    | nil => simp [wp]
    | cons a l ih => simp only [List.map_cons,List.prod_cons,Nat.cast_mul,wp] at ih ⊢
                     rw [ih]
  rw [←heq]
  exact_mod_cast h

/-- The literal real rough-group coefficient of actual_row4_full_smallRosser_tensor. -/
private theorem fineWord_masked_group_licence (N : ℕ) (tau w : ℝ) (word : List ℕ) :
    let g := fun q : ℕ => if RoughPrimeSupportedAt w q then
      (if Nat.Coprime q N then actualNormalizedPrimeTupleCoefficient
        (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word) word.length q else 0)
      else 0
    (∀ q, |g q|≤1) ∧ (∀ q, g q≠0 →
      Nat.Coprime q N ∧ RoughPrimeSupportedAt w q ∧
      (q:ℝ)≤wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l:ℝ)) word) := by
  intro g
  constructor
  · intro q
    dsimp only [g]
    split_ifs <;> first | exact actualPrimeFineWord_normalized_abs_le_one N tau word q | norm_num
  · intro q hn
    have hr : RoughPrimeSupportedAt w q := by
      by_contra h
      exact hn (if_neg h)
    have hc : Nat.Coprime q N := by
      by_contra h
      exact hn (by simp only [g,if_pos hr,if_neg h])
    have hmem : q∈(actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word).image List.prod := by
      by_contra h
      apply hn
      have hf : (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word).filter
          (fun ps => ps.prod=q) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ps hps
        exact h (mem_image.mpr ⟨ps,(mem_filter.mp hps).1,(mem_filter.mp hps).2⟩)
      simp only [g,if_pos hr,if_pos hc,actualNormalizedPrimeTupleCoefficient,
        actualPrimeTupleCoefficient,hf,card_empty,Nat.cast_zero,zero_div]
    exact ⟨hc,hr,fineWord_product_le_key N tau word hmem⟩

/-- Fix the actual W branch and a genuine convolution seed. The old
gamma fields of the seed are NOT assumed to be admissible: they are
replaced by the literal real coefficients of the already proved tensor.
Every nonempty active dyadic box is licensed, and empty boxes return zero.
No spectral estimate is assumed. -/
theorem eventually_actual_row4_mediumAdmissible_of_active
    (B : ℕ) (e h tau epsilon zeta kap C c0 : ℝ)
    (he0 : 0<e) (he : e≤1/384) (hz : 0<zeta)
    (hz' : 2*zeta≤e/128) (hk0 : 0≤kap) (hk : kap≤zeta/200000)
    (hC : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (base : MediumAtom),
      1≤base.U → 1≤base.V → 1≤base.Q1 → 1≤base.Q2 → 1≤base.Q3 →
      Real.exp (Real.exp 1)<base.scale → base.scale≤C*(N:ℝ) →
      c0*base.scale≤(base.residue.natAbs:ℝ) →
      base.residue.natAbs=N → (N:ℝ)≤base.scale^(1+kap) →
      base.scale^(2*zeta)≤base.U → base.U≤base.scale^(1/3+zeta/2) →
      (∀ n∈base.alphaCarrier, ‖base.alpha n‖≤1) →
      (∀ n∈base.alphaCarrier, base.alpha n≠0 → ∀ p:ℕ, p.Prime → p∣n →
        base.scale^(1/(Real.log (Real.log base.scale))^3)<(p:ℝ)) →
      (∀ m∈base.betaCarrier, ‖base.beta m‖≤(m.divisors.card:ℝ)^B) →
      ∀ (m cap k : ℕ), 3≤k → ∀ (w z : ℝ) (weight : ℕ → ℝ)
        (state : FirstExitDepthState ℕ),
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
      let d : MediumAtom := { base with
        gamma1 := fun q => (g12 out.left q:ℂ)
        gamma2 := fun q => (g12 out.middle q:ℂ)
        gamma3 := fun q => (g3 q:ℂ) }
      ((∃ q∈factorCarrier d.Q1, d.gamma1 q≠0) →
        (∃ q∈factorCarrier d.Q2, d.gamma2 q≠0) →
        (∃ q∈factorCarrier d.Q3, d.gamma3 q≠0) →
        MediumAdmissible B (zeta/2000) kap c0 d) ∧
      (∀ q, d.gamma1 q≠0 → RoughPrimeSupportedAt w q) ∧
      (∀ q, d.gamma2 q≠0 → RoughPrimeSupportedAt w q) ∧
      (∀ q, d.gamma3 q≠0 → ∃ s∈actualSmallRosserSupport N cap w, ∃ r : ℕ,
        q=s*r ∧ RoughPrimeSupportedAt w r) := by
  filter_upwards [eventually_W_capacity_of_local_window hC hz (by linarith),
    eventually_ge_atTop (2:ℕ)] with N hcap hN
  intro base hU hV hQ1 hQ2 hQ3 hlarge hxC hlo hres hhi hUl hUh ha hrough hb
  intro m cap k hkr w z weight state hstate htau0 htau hw heps hmesh
  intro j hj ho hf t ht hwin p labels primeTail labelTail hs hatom
  intro A input out beta small Cword R g g12 g3 d
  have hx : 1<base.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hlarge
  obtain ⟨hA,hAu,hAU⟩ := hcap base.scale base.U hx hxC hUl hUh
  obtain ⟨hpos,hfirst,hmono⟩ := actual_row4_key_budget e h tau epsilon m N cap k hkr w z weight state
    hstate hN he0 he htau0 htau hw heps hmesh hj ho hf ht hwin p labels primeTail labelTail
    hs hatom A hA hAu
  have h1 := fineWord_masked_group_licence N tau w out.left
  have h2 := fineWord_masked_group_licence N tau w out.middle
  have h3 := actual_fineWord_smallRosser_thirdGroup N cap input.length w ((N:ℝ)^epsilon) tau out.right
  dsimp only at h1 h2 h3
  have hg1 (q : ℕ) : ‖d.gamma1 q‖≤1 := by
    change ‖(g12 out.left q:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h1.1 q
  have hg2 (q : ℕ) : ‖d.gamma2 q‖≤1 := by
    change ‖(g12 out.middle q:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h2.1 q
  have hg3 (q : ℕ) : ‖d.gamma3 q‖≤1 := by
    change ‖(g3 q:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h3.1 q
  have hn1 (q : ℕ) (hn : d.gamma1 q≠0) :
      Nat.Coprime q N ∧ RoughPrimeSupportedAt w q ∧
        (q:ℝ)≤wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l:ℝ)) out.left := by
    apply h1.2 q
    intro h
    apply hn
    change (g12 out.left q:ℂ)=0
    exact_mod_cast h
  have hn2 (q : ℕ) (hn : d.gamma2 q≠0) :
      Nat.Coprime q N ∧ RoughPrimeSupportedAt w q ∧
        (q:ℝ)≤wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l:ℝ)) out.middle := by
    apply h2.2 q
    intro h
    apply hn
    change (g12 out.middle q:ℂ)=0
    exact_mod_cast h
  have hn3 (q : ℕ) (hn : d.gamma3 q≠0) :
      Nat.Coprime q N ∧ ∃ s∈small, ∃ r∈R, q=s*r ∧ (s:ℝ)<(N:ℝ)^epsilon := by
    apply h3.2.1 q
    intro h
    apply hn
    change (g3 q:ℂ)=0
    exact Complex.ofReal_eq_zero.mpr h
  refine ⟨?_,fun q hq => (hn1 q hq).2.1,fun q hq => (hn2 q hq).2.1,?_⟩
  · intro h1act h2act h3act
    obtain ⟨q1,hq1,hq1nz⟩ := h1act
    obtain ⟨q2,hq2,hq2nz⟩ := h2act
    obtain ⟨q3,hq3,hq3nz⟩ := h3act
    let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l:ℝ)
    let a := wp key out.left
    let b := wp key out.middle
    let c := (N:ℝ)^epsilon*wp key out.right
    have lower {Q : ℝ} {q : ℕ} (hq : q∈factorCarrier Q) : Q≤(q:ℝ) :=
      (Nat.le_ceil Q).trans (by exact_mod_cast (mem_Icc.mp hq).1)
    have haQ : d.Q1≤a := (lower hq1).trans (hn1 q1 hq1nz).2.2
    have hbQ : d.Q2≤b := (lower hq2).trans (hn2 q2 hq2nz).2.2
    have hcQ : d.Q3≤c := by
      obtain ⟨_,s,hs,r,hr,hqr,hslt⟩ := hn3 q3 hq3nz
      refine (lower hq3).trans ?_
      rw [hqr,Nat.cast_mul]
      exact mul_le_mul hslt.le (fineWord_product_le_key N tau out.right (mem_filter.mp hr).1)
        (Nat.cast_nonneg _) (by positivity)
    have hpa : 0<a := hpos.1
    have hpb : 0<b := hpos.2.1
    have hpc : 0<c := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hpos.2.2
    have hp : 1≤base.scale^(zeta/32) := Real.one_le_rpow hx.le (by positivity)
    have addmargin (Q v : ℝ) (h : Q≤v) (hv : 0<v) :
        Q≤v*base.scale^(zeta/32) := h.trans (le_mul_of_one_le_right hv.le hp)
    obtain ⟨hg₁,hg₂,hg₃,hg₄⟩ := W_local_medium_four_ranges d N
      (by omega) hx hz hz' (by linarith) hk0 hk hres hhi hU hQ1 hQ2 hQ3
      (zero_lt_one.trans_le hA) hpa hpb hpc hAU hfirst hmono
      (addmargin _ _ haQ hpa) (addmargin _ _ hbQ hpb) (addmargin _ _ hcQ hpc)
    exact ⟨hU,hV,hQ1,hQ2,hQ3,hlarge,hlo,(by rw [show d.residue.natAbs=N from hres]; exact hhi),hg₁,hg₂,hg₃,hg₄,ha,hrough,hb,
      fun q _ => ⟨hg1 q,fun hn => by rw [show d.residue.natAbs=N from hres]; exact (hn1 q hn).1⟩,
      fun q _ => ⟨hg2 q,fun hn => by rw [show d.residue.natAbs=N from hres]; exact (hn2 q hn).1⟩,
      fun q _ => ⟨hg3 q,fun hn => by rw [show d.residue.natAbs=N from hres]; exact (hn3 q hn).1⟩⟩
  · intro q hn
    obtain ⟨_,s,hs,r,hr,hqr,_⟩ := hn3 q hn
    exact ⟨s,(mem_filter.mp hs).1,r,hqr,(mem_filter.mp hr).2⟩


/-- Preserve the previous public statement, derived from the actual active-box licence. -/
theorem eventually_actual_row4_mediumAdmissible
    (B : ℕ) (e h tau epsilon zeta kap C c0 : ℝ)
    (he0 : 0<e) (he : e≤1/384) (hz : 0<zeta)
    (hz' : 2*zeta≤e/128) (hk0 : 0≤kap) (hk : kap≤zeta/200000)
    (hC : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (base : MediumAtom),
      1≤base.U → 1≤base.V → 1≤base.Q1 → 1≤base.Q2 → 1≤base.Q3 →
      Real.exp (Real.exp 1)<base.scale → base.scale≤C*(N:ℝ) →
      c0*base.scale≤(base.residue.natAbs:ℝ) →
      base.residue.natAbs=N → (N:ℝ)≤base.scale^(1+kap) →
      base.scale^(2*zeta)≤base.U → base.U≤base.scale^(1/3+zeta/2) →
      (∀ n∈base.alphaCarrier, ‖base.alpha n‖≤1) →
      (∀ n∈base.alphaCarrier, base.alpha n≠0 → ∀ p:ℕ, p.Prime → p∣n →
        base.scale^(1/(Real.log (Real.log base.scale))^3)<(p:ℝ)) →
      (∀ m∈base.betaCarrier, ‖base.beta m‖≤(m.divisors.card:ℝ)^B) →
      ∀ (m cap k : ℕ), 3≤k → ∀ (w z : ℝ) (weight : ℕ → ℝ)
        (state : FirstExitDepthState ℕ),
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
      let d : MediumAtom := { base with
        gamma1 := fun q => (g12 out.left q:ℂ)
        gamma2 := fun q => (g12 out.middle q:ℂ)
        gamma3 := fun q => (g3 q:ℂ) }
      (d.signedError=0 ∨ MediumAdmissible B (zeta/2000) kap c0 d) ∧
      (∀ q, d.gamma1 q≠0 → RoughPrimeSupportedAt w q) ∧
      (∀ q, d.gamma2 q≠0 → RoughPrimeSupportedAt w q) ∧
      (∀ q, d.gamma3 q≠0 → ∃ s∈actualSmallRosserSupport N cap w, ∃ r : ℕ,
        q=s*r ∧ RoughPrimeSupportedAt w r) := by
  filter_upwards [eventually_actual_row4_mediumAdmissible_of_active B e h tau epsilon zeta kap C c0
    he0 he hz hz' hk0 hk hC] with N hN
  intro base hU hV hQ1 hQ2 hQ3 hlarge hxC hlo hres hhi hUl hUh ha hrough hb
  intro m cap k hkr w z weight state hstate htau0 htau hw heps hmesh
  intro j hj ho hf t ht hwin p labels primeTail labelTail hs hatom
  intro A input out beta small Cword R g g12 g3 d
  have h := hN base hU hV hQ1 hQ2 hQ3 hlarge hxC hlo hres hhi hUl hUh ha hrough hb
    m cap k hkr w z weight state hstate htau0 htau hw heps hmesh j hj ho hf t ht hwin
    p labels primeTail labelTail hs hatom
  refine ⟨?_,h.2⟩
  by_cases h1act : ∃ q∈factorCarrier d.Q1, d.gamma1 q≠0
  · by_cases h2act : ∃ q∈factorCarrier d.Q2, d.gamma2 q≠0
    · by_cases h3act : ∃ q∈factorCarrier d.Q3, d.gamma3 q≠0
      · exact Or.inr (h.1 h1act h2act h3act)
      · left
        unfold MediumAtom.signedError
        apply sum_eq_zero
        intro q1 hq1
        apply sum_eq_zero
        intro q2 hq2
        apply sum_eq_zero
        intro q3 hq3
        have hzero : d.gamma3 q3=0 := by by_contra hne; exact h3act ⟨q3,hq3,hne⟩
        rw [hzero,mul_zero,zero_mul]
    · left
      unfold MediumAtom.signedError
      apply sum_eq_zero
      intro q1 hq1
      apply sum_eq_zero
      intro q2 hq2
      apply sum_eq_zero
      intro q3 hq3
      have hzero : d.gamma2 q2=0 := by by_contra hne; exact h2act ⟨q2,hq2,hne⟩
      rw [hzero,mul_zero,zero_mul,zero_mul]
  · left
    unfold MediumAtom.signedError
    apply sum_eq_zero
    intro q1 hq1
    apply sum_eq_zero
    intro q2 hq2
    apply sum_eq_zero
    intro q3 hq3
    have hzero : d.gamma1 q1=0 := by by_contra hne; exact h1act ⟨q1,hq1,hne⟩
    rw [hzero,zero_mul,zero_mul,zero_mul]


/-- The actual W tensor has a strict sublinear physical modulus cap. This pays
the D<=N premise of the collision estimate without a new support hypothesis. -/
theorem actual_row4_tensor_nonzero_support_cap
    (e h sigma epsilon : ℝ) (m N cap k : ℕ) (hk : 3 ≤ k) (w z : ℝ) (weight : ℕ → ℝ)
    (state : FirstExitDepthState ℕ)
    (hstate : state ∈ firstExitDepthFrontier k
      (actualExtendedThirdCompactUpperPolicy e h m N) weight [] true 1
      (roughPrimeUniverse N cap w z))
    (hN : 2 ≤ N) (he0 : 0 < e) (he : e ≤ 1 / 384)
    (hsigma0 : 0 ≤ sigma) (hsigma : sigma ≤ e / 64)
    (hwidth : sigma * (k + 1) ≤ e / 2) (heps : epsilon ≤ e / 128)
    (hmesh : actualExtendedThirdDyadicStep m ≤ e / 32)
    {j : ActualExtendedThirdDyadicLabel m} (hj : j ∈ actualExtendedThirdCompactCells e h m)
    (howned : primeHistoryLogCoordinates (N : ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
      actualExtendedThirdOwnedCell m j)
    (hfull : actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e)
    {t : Fin 3 → ℝ} (ht : t ∈ actualExtendedThirdPhysicalCell m j)
    (hwinner : actualExtendedThirdLeastWinningIndex e m j = 4)
    (p labels : Fin 3 → ℕ) (primeTail labelTail : List ℕ)
    (hshape : state.selectedPrefix.reverse = p 0 :: p 1 :: p 2 :: primeTail)
    (hatom : state.selectedPrefix.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma)
      (labels 0 :: labels 1 :: labels 2 :: labelTail))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    let input := labels 0::labels 1::labels 2::labelTail
    let out := row4Slots N e sigma m j t A labels labelTail
    let beta := fun s : ℕ =>
      if 0≤(-1:ℝ)^input.length then actualSmallRosserPlus N cap w ((N:ℝ)^epsilon) s
      else actualSmallRosserMinus N cap w ((N:ℝ)^epsilon) s
    let small := (actualSmallRosserSupport N cap w).filter (fun s => beta s≠0)
    let Cword := fun word : List ℕ => (actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma) word).image List.prod
    let R := (Cword out.right).filter (fun q => RoughPrimeSupportedAt w q)
    let g := fun (word : List ℕ) (q : ℕ) =>
      if Nat.Coprime q N then actualNormalizedPrimeTupleCoefficient
        (actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma) word) word.length q else 0
    let g12 := fun (word : List ℕ) (q : ℕ) => if RoughPrimeSupportedAt w q then g word q else 0
    let g3 := smallRoughRho small R (g out.right) beta beta
    let D := Nat.floor ((N:ℝ)^(1-e/32))
    D≤N ∧ ∀ q1 q2 q3 : ℕ, g12 out.left q1≠0 → g12 out.middle q2≠0 → g3 q3≠0 →
      0<q1 ∧ 0<q2 ∧ 0<q3 ∧ q1*q2*q3≤D := by
  intro input out beta small Cword R g g12 g3 D
  obtain ⟨hpos,hfirst,hmono⟩ := actual_row4_key_budget e h sigma epsilon m N cap k hk w z weight
    state hstate hN he0 he hsigma0 hsigma hwidth heps hmesh hj howned hfull ht hwinner
    p labels primeTail labelTail hshape hatom A hA hAupper
  let key := fun l => (actualPrimeFineLabelIntegerUpper N sigma l:ℝ)
  let a := wp key out.left
  let b := wp key out.middle
  let c := (N:ℝ)^epsilon*wp key out.right
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD : D≤N := by
    have hp : (N:ℝ)^(1-e/32)≤(N:ℝ) := by
      calc
        _ ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = _ := Real.rpow_one _
    have hh := (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1-e/32))).trans hp
    exact_mod_cast hh
  refine ⟨hD,?_⟩
  intro q1 q2 q3 hn1 hn2 hn3
  have h1 := fineWord_masked_group_licence N sigma w out.left
  have h2 := fineWord_masked_group_licence N sigma w out.middle
  have h3 := actual_fineWord_smallRosser_thirdGroup N cap input.length w ((N:ℝ)^epsilon) sigma out.right
  dsimp only at h1 h2 h3
  obtain ⟨_,hr1,hq1⟩ := h1.2 q1 hn1
  obtain ⟨_,hr2,hq2⟩ := h2.2 q2 hn2
  obtain ⟨_,s,hs,r,hr,hqr,hslt⟩ := h3.2.1 q3 hn3
  have hq3 : (q3:ℝ)≤c := by
    rw [hqr,Nat.cast_mul]
    exact mul_le_mul hslt.le (fineWord_product_le_key N sigma out.right (mem_filter.mp hr).1)
      (Nat.cast_nonneg _) (by positivity)
  have hspos : 0<s := Nat.pos_of_ne_zero
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w (mem_filter.mp hs).1).1
  have hrpos : 0<r := Nat.pos_of_ne_zero (mem_filter.mp hr).2.1
  have hq3p : 0<q3 := by rw [hqr]; exact Nat.mul_pos hspos hrpos
  have hc1 : (1:ℝ)≤c := (by exact_mod_cast hq3p : (1:ℝ)≤(q3:ℝ)).trans hq3
  have hA2 : A≤A^2 := by nlinarith
  have hc2 : c≤c^2 := by nlinarith
  have hq1A : (q1:ℝ)≤A^2 := hq1.trans (hfirst.trans hA2)
  have hq3C : (q3:ℝ)≤c^2 := hq3.trans hc2
  have hb0 : 0≤b := hpos.2.1.le
  have hprod : (q1:ℝ)*(q2:ℝ)*(q3:ℝ)≤A^2*b*c^2 :=
    mul_le_mul (mul_le_mul hq1A hq2 (Nat.cast_nonneg _) (sq_nonneg A))
      hq3C (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg A) hb0)
  have hpow : (q1:ℝ)*(q2:ℝ)*(q3:ℝ)≤(N:ℝ)^(1-e/32) := by
    have hh := hprod.trans hmono.1
    rwa [show (1:ℝ)-4*(e/128)=1-e/32 by ring] at hh
  refine ⟨Nat.pos_of_ne_zero hr1.1,Nat.pos_of_ne_zero hr2.1,hq3p,?_⟩
  apply Nat.le_floor
  push_cast
  exact hpow


end
end ImbalancedChen.Part3.ActualWSmallThirdAttachment
