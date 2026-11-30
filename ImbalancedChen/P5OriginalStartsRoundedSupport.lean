import ImbalancedChen.P5OriginalStartsCommonBetaCount
import ImbalancedChen.P2LowerCanonicalRetainedTrace
import ImbalancedChen.P2ActualPairPlanRunSupport
import ImbalancedChen.P2OriginalLowerCompactStartCapConstructor

/-! F075: the actual rounded lower-start coefficient must retain a
physical level bound. Negative ANY cells may contain new moduli, so
the raw support bound alone is insufficient. Pay the exact logarithmic
displacement against the positive presieve cutoff, then attach the
literal active small Rosser factor. The selected-factorization license
and quantitative rounding-density loss are separate. -/
namespace ImbalancedChen.P5OriginalStartsCommonBetaCount

noncomputable section
open scoped Classical BigOperators List
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2LowerFiniteCellRounding
open P2LowerCanonicalRetainedTrace
open P2ActualPairPlanRawSupport (PlanCeiling accepted_run_sum_le)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable Code prefixCode)

private theorem checkedChoice_ceiling (S : CompactStart) {mesh : ℕ}
    (table : BranchTable mesh) (rank : Fin 6) (parent : ℝ) (code : Code mesh)
    (incoming : ℝ) (hi : incoming ≤ topCap) :
    (checkedChoice S table rank parent code).freeze incoming ≤ topCap := by
  unfold checkedChoice
  cases hr : table.row rank (prefixCode rank.val code) with
  | none => exact hi
  | some pair =>
      rcases pair with ⟨candidate, argument⟩
      by_cases hg : branchGates S rank parent candidate (prefixCode rank.val code)
      · simpa only [if_pos hg, CapChoice.freeze] using hg.2.1
      · simpa only [if_neg hg, CapChoice.freeze] using hi

private theorem compactPlan_ceiling (S : CompactStart) {mesh : ℕ}
    (table : BranchTable mesh) (buffer : ℝ) :
    PlanCeiling (compactPlan S table buffer) topCap := by
  intro rank code incoming hi
  fin_cases rank <;> first
    | exact hi
    | exact checkedChoice_ceiling S table _ _ code incoming hi

/-- The actual compact lower tree, including the odd bypass, has the
original upper cap on every retained raw rough modulus. -/
theorem compact_raw_modulus_le_topCap (S : CompactStart) {mesh : ℕ}
    (table : BranchTable mesh) (buffer : ℝ)
    {N : ℕ} (hN : 1 < (N:ℝ)) (cap : ℕ) (z0 w : ℝ)
    (hmargin : 2*w < baselineCap buffer) (hbase : baselineCap buffer ≤ topCap)
    {d : ℕ} (hd : d ∈ rawSupport
      (retainEven (compactPlan S table buffer) (S.epsilon : ℝ)
        (startCutoff S.start : ℝ) (baselineCap buffer) N) N cap z0 ((N:ℝ)^w)) :
    (d:ℝ) ≤ (N:ℝ)^topCap := by
  let P := compactPlan S table buffer
  let a := (S.epsilon:ℝ)
  let b := (startCutoff S.start:ℝ)
  let seed := baselineCap buffer
  change d ∈ rawSupport (retainEven P a b seed N) N cap z0 ((N:ℝ)^w) at hd
  obtain ⟨chosen,hsub,htrace,hprod⟩ :=
    (P2LowerIntegerRetainedSupport.raw_support_iff_actual_trace P a b seed
      hN cap z0 w hmargin d).mp hd
  have hp : ∀ p ∈ chosen, Nat.Prime p :=
    fun p hp => mem_roughPrimeUniverse_prime (hsub.subset hp)
  have hnonneg : ∀ x ∈ chosen.map (coordinate N), 0 ≤ x := by
    intro x hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hp p hp').one_lt.le))
      (Real.log_pos hN).le
  have hxlt : ∀ x ∈ chosen.map (coordinate N), x < w := by
    intro x hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
    apply (Real.rpow_lt_rpow_left_iff hN).mp
    rw [coordinate_power hN (hp p hp').pos]
    exact mem_roughPrimeUniverse_upper (hsub.subset hp')
  have hsort : (chosen.map (coordinate N)).Pairwise (· ≥ ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hi' : i < chosen.length := by simpa only [List.length_map] using hi
    have hj' : j < chosen.length := by simpa only [List.length_map] using hj
    have hqsort := (roughPrimeUniverse_pairwise_gt N cap z0 ((N:ℝ)^w)).sublist hsub
    have hge := ((List.pairwise_iff_getElem.mp hqsort) i j hi' hj' hij).le
    have hm : coordinate N chosen[j] ≤ coordinate N chosen[i] := by
      apply (Real.rpow_le_rpow_left_iff hN).mp
      rw [coordinate_power hN (hp chosen[j] (List.getElem_mem hj')).pos,
        coordinate_power hN (hp chosen[i] (List.getElem_mem hi')).pos]
      exact_mod_cast hge
    simpa only [List.getElem_map] using hm
  have hacc : (run P a b (root seed) (chosen.map (coordinate N))).accepted = true := by
    simpa only [retainEven, integerTrace, physicalWord, List.reverse_reverse] using htrace
  have hceil : PlanCeiling P topCap := compactPlan_ceiling S table buffer
  have hsum : (chosen.map (coordinate N)).sum ≤ topCap := by
    generalize hxseq : chosen.map (coordinate N) = xs at hnonneg hxlt hsort hacc ⊢
    cases xs with
    | nil => norm_num [topCap]
    | cons x xs =>
        let H := step P a b (root seed) x
        have hHword : H.word = [x] := by rfl
        have hHcap : H.cap = seed := by
          simp [H, step, root, planChoice, CapChoice.freeze]
        have hHlen : H.word.length = 1 := by simp [hHword]
        have hx0 := hnonneg x (List.mem_cons_self (a := x) (l := xs))
        have hxw := hxlt x (List.mem_cons_self (a := x) (l := xs))
        have hHsum : H.word.sum ≤ topCap := by
          rw [hHword]
          simp only [List.sum_cons,List.sum_nil,add_zero]
          linarith
        have htail : (run P a b H xs).accepted = true := hacc
        have hf := accepted_run_sum_le P topCap hceil a b xs H x
          (by omega) (hHcap ▸ hbase) hHsum
          (fun he => by omega) (fun he => by omega)
          (List.pairwise_cons.mp hsort).2
          (fun y hy => hnonneg y (List.mem_cons_of_mem x hy)) htail
        simpa only [run_word,hHword,List.singleton_append] using hf
  have hpower := physicalWord_power hN chosen.reverse
    (fun p hp' => (hp p (List.mem_reverse.mp hp')).pos)
  simp only [physicalWord,List.reverse_reverse,List.prod_reverse,hprod] at hpower
  rw [← hpower]
  exact Real.rpow_le_rpow_of_exponent_le hN.le hsum

/-- Every nonzero rounded coefficient has a genuinely retained modulus
in the same complete cell, including the outward-rounded negative case. -/
theorem rounded_nonzero_has_retained_witness
    (policy : List ℕ → Bool) (N cap : ℕ) (w z tau : ℝ) {d : ℕ}
    (hd : coefficient policy N cap w z tau d ≠ 0) :
    d ∈ «universe» N cap w z ∧
      ∃ e ∈ rawSupport policy N cap w z, label N tau d = label N tau e := by
  have hU : d ∈ «universe» N cap w z := by
    by_contra h
    exact hd (by simp only [coefficient,if_neg h])
  refine ⟨hU,?_⟩
  by_cases hs : 0 ≤ (ArithmeticFunction.moebius d:ℝ)
  · have hi : inner policy N cap w z tau d := by
      by_contra h
      exact hd (by simp only [coefficient,if_pos hU,if_pos hs,if_neg h])
    exact ⟨d,hi (self_mem_cell N cap w z tau hU),rfl⟩
  · have ho : outer policy N cap w z tau d := by
      by_contra h
      exact hd (by simp only [coefficient,if_pos hU,if_neg hs,if_neg h])
    obtain ⟨e,he⟩ := ho
    obtain ⟨hc,hr⟩ := Finset.mem_inter.mp he
    exact ⟨e,hr,(Finset.mem_filter.mp hc).2.symm⟩

private theorem sum_of_equal_labels_le (N : ℕ) (tau : ℝ) (htau : 0 < tau)
    (xs ys : List ℕ) (he : xs.map (primeLabel N tau) = ys.map (primeLabel N tau)) :
    (xs.map (coordinate N)).sum ≤ (ys.map (coordinate N)).sum + (ys.length:ℝ)*tau := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
      cases ys with
      | nil => simp at he
      | cons y ys =>
          simp only [List.map_cons,List.cons.injEq] at he
          have hx := (primeLabel_halfopen N htau x).2
          have hy := (primeLabel_halfopen N htau y).1
          rw [he.1] at hx
          have hxy : coordinate N x ≤ coordinate N y + tau := by
            unfold coordinate
            linarith only [hx,hy]
          have ht := ih ys he.2
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
          nlinarith only [hxy,ht]

private theorem rank_mul_le_sum (N : ℕ) (alpha : ℝ) (ps : List ℕ)
    (h : ∀ p ∈ ps, alpha ≤ coordinate N p) :
    (ps.length:ℝ)*alpha ≤ (ps.map (coordinate N)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have hp := h p (List.mem_cons_self (a:=p) (l:=ps))
      have hs := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
      nlinarith only [hp,hs]

/-- The actual negative expansion pays at most rank times mesh width.
The positive presieve fixes a uniform rank bound before N varies. -/
theorem rounded_rough_modulus_le (S : CompactStart) {mesh : ℕ}
    (table : BranchTable mesh) (buffer : ℝ)
    {N : ℕ} (hN : 1 < (N:ℝ)) (cap : ℕ) (alpha w tau : ℝ)
    (ha : 0 < alpha) (htau : 0 < tau)
    (hmargin : 2*w < baselineCap buffer) (hbase : baselineCap buffer ≤ topCap)
    {d : ℕ} (hd : coefficient
      (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (baselineCap buffer) N) N cap ((N:ℝ)^alpha) ((N:ℝ)^w) tau d ≠ 0) :
    (d:ℝ) ≤ (N:ℝ)^(topCap+topCap*tau/alpha) := by
  let policy := retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (baselineCap buffer) N
  obtain ⟨hU,e,he,hlabel⟩ := rounded_nonzero_has_retained_witness policy N cap
    ((N:ℝ)^alpha) ((N:ℝ)^w) tau hd
  have heU := rawSupport_subset_universe policy N cap ((N:ℝ)^alpha) ((N:ℝ)^w) he
  have hraw := compact_raw_modulus_le_topCap S table buffer hN cap ((N:ℝ)^alpha) w hmargin hbase he
  obtain ⟨hdsub,_⟩ := canonical_subword_of_universe N cap ((N:ℝ)^alpha) ((N:ℝ)^w) hU
  obtain ⟨hesub,_⟩ := canonical_subword_of_universe N cap ((N:ℝ)^alpha) ((N:ℝ)^w) heU
  have hdpow := physicalWord_power hN d.primeFactorsList (fun p hp =>
    (mem_roughPrimeUniverse_prime (hdsub.subset (List.mem_reverse.mpr hp))).pos)
  have hepow := physicalWord_power hN e.primeFactorsList (fun p hp =>
    (mem_roughPrimeUniverse_prime (hesub.subset (List.mem_reverse.mpr hp))).pos)
  rw [Nat.prod_primeFactorsList (universe_squarefree N cap _ _ hU).ne_zero] at hdpow
  rw [Nat.prod_primeFactorsList (universe_squarefree N cap _ _ heU).ne_zero] at hepow
  have hsumE : (physicalWord N e.primeFactorsList).sum ≤ topCap := by
    apply (Real.rpow_le_rpow_left_iff hN).mp
    rwa [hepow]
  have hlower : ∀ p ∈ e.primeFactorsList.reverse, alpha ≤ coordinate N p := by
    intro p hp
    have hpU := hesub.subset hp
    apply (Real.rpow_le_rpow_left_iff hN).mp
    rw [coordinate_power hN (mem_roughPrimeUniverse_prime hpU).pos]
    exact mem_roughPrimeUniverse_lower hpU
  have hlength := rank_mul_le_sum N alpha e.primeFactorsList.reverse hlower
  change (e.primeFactorsList.reverse.length:ℝ)*alpha ≤ (physicalWord N e.primeFactorsList).sum at hlength
  have hlen : (e.primeFactorsList.reverse.length:ℝ) ≤ topCap/alpha :=
    (le_div_iff₀ ha).mpr (hlength.trans hsumE)
  have hdisp := sum_of_equal_labels_le N tau htau d.primeFactorsList.reverse e.primeFactorsList.reverse hlabel
  change (physicalWord N d.primeFactorsList).sum ≤
    (physicalWord N e.primeFactorsList).sum + (e.primeFactorsList.reverse.length:ℝ)*tau at hdisp
  have hcost := mul_le_mul_of_nonneg_right hlen htau.le
  have hsumD : (physicalWord N d.primeFactorsList).sum ≤ topCap+topCap*tau/alpha := by
    calc
      _ ≤ topCap+(topCap/alpha)*tau := hdisp.trans (add_le_add hsumE hcost)
      _ = _ := by ring
  rw [← hdpow]
  exact Real.rpow_le_rpow_of_exponent_le hN.le hsumD

/-- The SAME physical coefficient in the original grouped count has the
complete modulus bound after including the small beta factor. -/
theorem rounded_physical_modulus_lt (S : CompactStart) {mesh : ℕ}
    (table : BranchTable mesh) (buffer : ℝ)
    {N : ℕ} (hN : 1 < (N:ℝ)) (cap : ℕ) (alpha w tau beta : ℝ)
    (ha : 0 < alpha) (htau : 0 < tau)
    (hmargin : 2*w < baselineCap buffer) (hbase : baselineCap buffer ≤ topCap)
    {q : ℕ} (hq : P2LowerFiniteCellBetaCompiler.rho
      (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (baselineCap buffer) N) N cap ((N:ℝ)^alpha)
          ((N:ℝ)^w) tau ((N:ℝ)^beta) q ≠ 0) :
    (q:ℝ) < (N:ℝ)^(topCap+topCap*tau/alpha+beta) := by
  let policy := retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (baselineCap buffer) N
  let z0 := (N:ℝ)^alpha
  let z := (N:ℝ)^w
  let L := (N:ℝ)^beta
  change P2LowerFiniteCellBetaCompiler.rho policy N cap z0 z tau L q ≠ 0 at hq
  have hmem : q ∈ P2LowerFiniteCellBetaCompiler.support N cap z0 z := by
    by_contra hn
    exact hq (smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn)
  obtain ⟨⟨s,d⟩,hsd,rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨hs,hd⟩ := Finset.mem_product.mp hsd
  rw [P2LowerFiniteCellBetaCompiler.rho_at_product policy N cap z0 z tau L hs hd] at hq
  have hrough : coefficient policy N cap z0 z tau d ≠ 0 := (mul_ne_zero_iff.mp hq).1
  have hsmall : (s:ℝ) < L := by
    have hb := (mul_ne_zero_iff.mp hq).2
    split_ifs at hb
    · exact (actualSmallRosserMinus_active hb).2.1
    · exact (actualSmallRosserPlus_active hb).2.1
  have hdBound := rounded_rough_modulus_le S table buffer hN cap alpha w tau ha htau hmargin hbase hrough
  have hp : 0 < (N:ℝ)^(topCap+topCap*tau/alpha) := Real.rpow_pos_of_pos (by linarith) _
  calc
    ((s*d:ℕ):ℝ) = (s:ℝ)*(d:ℝ) := Nat.cast_mul _ _
    _ ≤ (s:ℝ)*(N:ℝ)^(topCap+topCap*tau/alpha) :=
      mul_le_mul_of_nonneg_left hdBound (Nat.cast_nonneg s)
    _ < L*(N:ℝ)^(topCap+topCap*tau/alpha) := mul_lt_mul_of_pos_right hsmall hp
    _ = _ := by
      unfold L
      rw [← Real.rpow_add (zero_lt_one.trans hN)]
      congr 1
      ring

/-- The original shared beta parameters leave a strict power margin for
the whole rounded physical modulus, not merely the raw rough modulus. -/
theorem common_rounded_physical_modulus_lt_theta
    (S : CompactStart) {mesh : ℕ} (table : BranchTable mesh) (buffer : ℝ)
    {N : ℕ} (hN : 2 ≤ N) (epsilon w tau : ℝ)
    (he : 0 < epsilon) (heMax : epsilon < 1/10000)
    (htau : 0 < tau) (htauMax : tau ≤ ordinaryNu*epsilon^2/10000)
    (hmargin : 2*w < baselineCap buffer) (hbase : baselineCap buffer ≤ topCap)
    {q : ℕ} (hq : P2LowerFiniteCellBetaCompiler.rho
      (retainEven (compactPlan S table buffer) (S.epsilon:ℝ)
        (startCutoff S.start:ℝ) (baselineCap buffer) N)
      N (commonCap N) (commonPresieve epsilon N) ((N:ℝ)^w) tau
        (commonBetaLevel epsilon N) q ≠ 0) :
    (q:ℝ) < (N:ℝ)^(299/500:ℝ) := by
  have hNr : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hNpos : 0 ≤ (N:ℝ) := by positivity
  have hnu : 0 < ordinaryNu := by norm_num [ordinaryNu]
  have ha : 0 < ordinaryNu*epsilon^2 := mul_pos hnu (sq_pos_of_pos he)
  have hpre : commonPresieve epsilon N = (N:ℝ)^(ordinaryNu*epsilon^2) := by
    unfold commonPresieve rootLevel
    rw [Real.rpow_mul hNpos]
  have hbeta : commonBetaLevel epsilon N = (N:ℝ)^(ordinaryNu*epsilon) := by
    unfold commonBetaLevel rootLevel
    rw [Real.rpow_mul hNpos]
  rw [hpre,hbeta] at hq
  have hbound := rounded_physical_modulus_lt S table buffer hNr (commonCap N)
    (ordinaryNu*epsilon^2) w tau (ordinaryNu*epsilon) ha htau hmargin hbase hq
  have hrat : tau/(ordinaryNu*epsilon^2) ≤ 1/10000 := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [htauMax]
  have htop : 0 ≤ topCap := by norm_num [topCap]
  have hdispl := mul_le_mul_of_nonneg_left hrat htop
  have hsmall := mul_lt_mul_of_pos_left heMax hnu
  have htheta : topCap+topCap*tau/(ordinaryNu*epsilon^2)+ordinaryNu*epsilon < (299/500:ℝ) := by
    rw [mul_div_assoc]
    norm_num [topCap,ordinaryNu] at hdispl hsmall ⊢
    linarith only [hdispl,hsmall]
  exact hbound.trans ((Real.rpow_lt_rpow_left_iff hNr).mpr htheta)

/-- F075 / F043 handoff: one common epsilon and fixed admissible mesh
work for the two actual compact-start policies in the real grouped count.
The two active physical coefficients have a strict level bound. This
does not yet assert the selected-factorization PP licence or smallness
of the actual gate-strip loss. -/
theorem exists_original_starts_count_and_level
    (delta eta epsilonMax : ℝ) (hdelta : 0 < delta) (heta : 0 < eta)
    (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/10000 ∧ epsilon < epsilonMax ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (Th : BranchTable mh),
        Sa.start = .first → Sh.start = .second →
        ∀ buffer tau : ℝ, 0 < buffer → buffer < 1/1000 →
          0 < tau → tau ≤ ordinaryNu*epsilon^2/10000 →
          ∀ N : ℕ, N0 ≤ N → Even N →
          let ra := retainEven (compactPlan Sa Ta buffer) (Sa.epsilon:ℝ)
            (startCutoff Sa.start:ℝ) (baselineCap buffer) N
          let rh := retainEven (compactPlan Sh Th buffer) (Sh.epsilon:ℝ)
            (startCutoff Sh.start:ℝ) (baselineCap buffer) N
          (((chenPrimePrefix N).card:ℝ) *
            (3*rawRoundedMain epsilon N (cutoffA N) tau ra +
              rawRoundedMain epsilon N (cutoffH N) tau rh -
                4*delta*singularSeries N / Real.log (N:ℝ)) +
          3*sharpError epsilon N (cutoffA N) tau ra +
            sharpError epsilon N (cutoffH N) tau rh -
              eta*singularNormalization N ≤ 3*currentChenUpsilon1 N + currentChenUpsilon2 N) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q:ℝ) < (N:ℝ)^(299/500:ℝ)) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q:ℝ) < (N:ℝ)^(299/500:ℝ)) := by
  obtain ⟨epsilon,he,_he8,heMax,N0,hN0,hcount⟩ :=
    exists_original_common_beta_grouped_count_paid_beta_below delta eta
      (min (1/10000) epsilonMax) hdelta heta (lt_min (by norm_num) hepsilonMax)
  have heSmall := heMax.trans_le (min_le_left _ _)
  refine ⟨epsilon,he,heSmall,heMax.trans_le (min_le_right _ _),N0,hN0,?_⟩
  intro Sa Sh ma mh Ta Th _hSa _hSh buffer tau hb hbMax ht htMax N hN hEven
  dsimp only
  have hbase : baselineCap buffer ≤ topCap := by
    norm_num [baselineCap,topCap]
    linarith
  refine ⟨hcount N hN hEven _ _ tau, ?_, ?_⟩
  · intro q hq
    have hm : 2*(417/5000:ℝ) < baselineCap buffer := by
      norm_num [baselineCap]
      linarith
    exact common_rounded_physical_modulus_lt_theta Sa Ta buffer (hN0.trans hN)
      epsilon (417/5000) tau he heSmall ht htMax hm hbase hq
  · intro q hq
    have hm : 2*(19/125:ℝ) < baselineCap buffer := by
      norm_num [baselineCap]
      linarith
    exact common_rounded_physical_modulus_lt_theta Sh Th buffer (hN0.trans hN)
      epsilon (19/125) tau he heSmall ht htMax hm hbase hq

end
end ImbalancedChen.P5OriginalStartsCommonBetaCount
