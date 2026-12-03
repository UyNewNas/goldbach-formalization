import ImbalancedChen.P3BActualCompactFallbackMedium
import ImbalancedChen.HistoricalThirdCoarsePolicy
import ImbalancedChen.P4AUpperTaggedBetaAttachment

/-! An admitted original historical third fallback word outside the
physical support of the frozen F041 Medium atoms. The first stop and
the missing historical table entry are computed on the original mesh. -/
namespace ImbalancedChen.P3BHistoricalThirdFallbackWitness

noncomputable section
open Classical Finset Set Part3
open scoped BigOperators List
open P5Z.ActualCompactFallback (mediumSupport)
open P4AUpperTaggedParityCompiler
open private ordinary_small_word tuple_value coord_bounds dyadic_primes integer_lengths
  power_compare power_compare' product_bounds excludes_medium
  from ImbalancedChen.P3BActualCompactFallbackMedium

private abbrev rank : ℕ := 32768
private abbrev upperExponent : ℝ := 5977/10000
private abbrev meshRight : ℝ := 19/96

/-- Equal coordinate labels cannot be a wholly ordered historical box. -/
theorem historical_diagonal_outside (e chi : ℝ) (m : ℕ)
    (i : Fin (m+1)) (x : Fin 3 → ℝ)
    (hx : ∀ r, x r ∈ Ico (logPrimeMeshPoint 0 meshRight m i)
      (logPrimeMeshPoint 0 meshRight m (i.val+1))) :
    ∀ j ∈ HistoricalThirdCoarse.cells e chi m,
      x ∉ logPrimeMeshCell 0 meshRight m j := by
  intro j hj hmem
  have hconst : x ∈ logPrimeMeshCell 0 meshRight m (fun _ => i) := mem_logPrimeMeshCell.mpr hx
  have hEq := logPrimeMeshCell_unique (by norm_num [meshRight] : (0:ℝ) ≤ meshRight) hmem hconst
  subst j
  have ho := (HistoricalThirdCoarse.mem_cells e chi m (fun _ => i)).mp hj
  have hBad : logPrimeMeshPoint 0 meshRight m (i.val+1) ≤ logPrimeMeshPoint 0 meshRight m i := by
    have hord : ((HistoricalThirdCoarse.box m (fun _ => i)).uz : ℝ) ≤
        ((HistoricalThirdCoarse.box m (fun _ => i)).ly : ℝ) := by exact_mod_cast ho.2.2.1
    change (qLogPrimeMeshHi 0 (19/96) m (fun _ : Fin 3 => i) 2 : ℝ) ≤
      (qLogPrimeMeshLo 0 (19/96) m (fun _ : Fin 3 => i) 1 : ℝ) at hord
    rw [congrFun (cast_qLogPrimeMeshHi 0 (19/96) m (fun _ : Fin 3 => i)) 2,
      congrFun (cast_qLogPrimeMeshLo 0 (19/96) m (fun _ : Fin 3 => i)) 1] at hord
    simpa only [logPrimeMeshHi,logPrimeMeshLo,meshRight,Rat.cast_zero,Rat.cast_div,
      Rat.cast_ofNat] using hord
  exact (not_lt_of_ge hBad) ((hx 0).1.trans_lt (hx 0).2)

private theorem exists_diagonal_interval (m : ℕ) (hm : 1 ≤ m) :
    ∃ i : Fin (m+1), ∃ t U : ℝ, upperExponent/(rank:ℝ) < t ∧ t < U ∧
      U < (5978/10000:ℝ)/((rank:ℝ)+2) ∧
      logPrimeMeshPoint 0 meshRight m i < t ∧
      U < logPrimeMeshPoint 0 meshRight m (i.val+1) ∧
      logPrimeMeshPoint 0 meshRight m (i.val+1) < 1/10 := by
  let a := upperExponent/(rank:ℝ)
  let b := (5978/10000:ℝ)/((rank:ℝ)+2)
  have hab : a < b := by norm_num [a,b,upperExponent,rank]
  let ends := (range (m+2)).image (logPrimeMeshPoint 0 meshRight m)
  obtain ⟨t, ht, hn⟩ := (Set.Ioo_infinite hab).exists_notMem_finset ends
  have htbox : t ∈ Ico 0 meshRight := by
    refine ⟨?_, ht.2.trans ?_⟩
    · exact (show 0 ≤ a by norm_num [a,upperExponent,rank]).trans ht.1.le
    · norm_num [b,meshRight,rank]
  obtain ⟨i, hi⟩ := exists_logPrimeMeshInterval 0 meshRight m htbox
  have hl : logPrimeMeshPoint 0 meshRight m i < t := by
    apply lt_of_le_of_ne hi.1
    intro he
    exact hn (mem_image.mpr ⟨i.val,mem_range.mpr (by have h := i.isLt; omega),he⟩)
  obtain ⟨U,hU₁,hU₂⟩ := exists_between (lt_min ht.2 hi.2)
  refine ⟨i,t,U,ht.1,hU₁,(lt_min_iff.mp hU₂).1,hl,(lt_min_iff.mp hU₂).2,?_⟩
  rw [logPrimeMeshPoint_succ]
  have hstep : logPrimeMeshStep 0 meshRight m ≤ 19/192 := by
    unfold logPrimeMeshStep
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    simp only [sub_zero, meshRight]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ht' : t < 1/50000 := ht.2.trans (by norm_num [b,rank])
  linarith only [hl,hstep,ht']

/-- At some arbitrarily large even targets, the same original third
lookup admits an even word of 32768 rough primes. Every prefix uses the
literal historical first stop and raw fallback level. Its product is
outside the complete physical carrier of every F041 atom at scale at
most `C*N`. The prefix facts also identify the inputs needed for the
later chronological reads. -/
theorem historical_word_outside_medium
    (e chi ω₀ ω C : ℝ) (he : e ≤ 1/10000)
    (hω : ω ≤ 1/60000) (hC : 0 < C) (m : ℕ) (hm : 1 ≤ m) (D₀ : ℕ) :
    ∃ D : ℕ, D₀ < D ∧
      let N := 2^D
      ∃ xs : List ℕ,
        xs <+ roughPrimeUniverse N N ((N:ℝ)^ω) ((N:ℝ)^meshRight) ∧
        xs.length = rank ∧
        (N:ℝ)^upperExponent < (xs.prod:ℝ) ∧ ¬ mediumSupport C N xs.prod ∧
        ∀ pre : List ℕ, pre ⊆ xs → pre.length ≤ xs.length →
          ordinaryRosserPrefixAdmissible false ((N:ℝ)^HistoricalThirdCoarse.initial e) pre ∧
          (pre.length = 1 → HistoricalThirdCoarse.firstStop e m N pre) ∧
          (0 < pre.length → primeHistoryLogCoordinates (N:ℝ) 1 (rosserAncestor 1 pre) 0 ≤ VariableEnvelope.mu) ∧
          (3 ≤ pre.length → ∀ j ∈ HistoricalThirdCoarse.cells e chi m,
            primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 pre) ∉
              logPrimeMeshCell 0 meshRight m j) ∧
          (primeHistoryLogCoordinates (N:ℝ) 8 (rosserAncestor 8 pre) 2 ≤ 1/100) ∧
          ∀ b, HistoricalThirdCoarse.policy e chi m ω₀ N b pre = true := by
  obtain ⟨i,t,U,ht,hU,hUb,hlo,hhi,hstop⟩ := exists_diagonal_interval m hm
  have htpos : 0 < t := (by norm_num [upperExponent,rank] : 0 < upperExponent/(rank:ℝ)).trans ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsRate : 0 < (8*upperExponent-(5-7/32))*Real.log 2 :=
    mul_pos (by norm_num [upperExponent]) hlog2
  obtain ⟨M,hM⟩ := exists_nat_gt ((8*Real.log 8+5*Real.log C)/
    ((8*upperExponent-(5-7/32))*Real.log 2))
  obtain ⟨D,hD,j,hj,hjt,hjU⟩ := integer_lengths htpos hU rank (max D₀ M)
  have hDpos : 0 < D := by omega
  have hDR : (0:ℝ) < D := by exact_mod_cast hDpos
  let N := 2^D
  let X : ℕ := 2^(j+rank)
  have hN : 1 < N := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hDpos.ne'
  have hNR : (1:ℝ) < N := by exact_mod_cast hN
  have hLogN : 0 < Real.log (N:ℝ) := Real.log_pos hNR
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by decide)
  obtain ⟨p,hp,hpBounds⟩ := dyadic_primes rank j D hj
  let xs := (List.ofFn p).reverse
  have hlen : xs.length = rank := by simp only [xs,List.length_reverse,List.length_ofFn]
  have hx (x) (hx : x ∈ xs) : ∃ i, p i = x :=
    List.mem_ofFn.mp (List.mem_reverse.mp hx)
  have hb (x) (hm : x ∈ xs) : 2^j ≤ x ∧ x ≤ X := by
    obtain ⟨i,rfl⟩ := hx x hm
    exact ⟨(hpBounds i).2.2.1.le,(hpBounds i).2.2.2⟩
  have hωt : ω < t := hω.trans_lt ((by norm_num [upperExponent,rank] :
    (1/60000:ℝ) < upperExponent/(rank:ℝ)).trans ht)
  have hw : (N:ℝ)^ω < ((2^j:ℕ):ℝ) := by
    simpa only [pow_one] using power_compare' (D := D) (a := j) (k := 1)
      (by simpa only [Nat.cast_one,mul_one] using (mul_lt_mul_of_pos_left hωt hDR).trans_le hjt)
  have hUμ : U < VariableEnvelope.mu := hUb.trans (by norm_num [rank,VariableEnvelope.mu])
  have hUcut : U < 1/100 := hUb.trans (by norm_num [rank])
  have hUr : U < meshRight := hUb.trans (by norm_num [rank,meshRight])
  have hZ : (X:ℝ) < (N:ℝ)^meshRight := by
    simpa only [pow_one] using power_compare (a := j+rank) (k := 1)
      (by simpa only [Nat.cast_add,Nat.cast_one,mul_one] using
        hjU.trans (mul_lt_mul_of_pos_left hUr hDR))
  have hsort : xs.Pairwise (· > ·) := by
    simpa only [xs,List.pairwise_reverse] using (List.pairwise_ofFn.mpr hp)
  have hsub : xs <+ roughPrimeUniverse N N ((N:ℝ)^ω) ((N:ℝ)^meshRight) := by
    apply List.sublist_of_subperm_of_pairwise _ hsort (roughPrimeUniverse_pairwise_gt _ _ _ _)
    apply List.subperm_of_subset hsort.nodup
    intro q hq
    obtain ⟨i,rfl⟩ := hx q hq
    have hCap : (N:ℝ)^meshRight ≤ N :=
      Real.rpow_le_self_of_one_le hNR.le (by norm_num [meshRight])
    exact (mem_roughPrimeUniverse_iff_of_cutoff_le_cap hCap).mpr
      ⟨(hpBounds i).1,(hpBounds i).2.1,hw.le.trans (by exact_mod_cast (hpBounds i).2.2.1.le),
        lt_of_le_of_lt (by exact_mod_cast (hpBounds i).2.2.2) hZ⟩
  have hPower : (D:ℝ)*upperExponent < (j:ℝ)*rank := by
    have hK : (0:ℝ) < rank := by norm_num [rank]
    have hprod := (div_lt_iff₀ hK).mp ht
    nlinarith only [mul_lt_mul_of_pos_left hprod hDR, mul_le_mul_of_nonneg_right hjt hK.le]
  have hProduct := (product_bounds xs hb).1
  rw [hlen] at hProduct
  have hSize : (N:ℝ)^upperExponent < (xs.prod:ℝ) :=
    (power_compare' hPower).trans_le (by exact_mod_cast hProduct)
  have hCubes : (X:ℝ)^(rank+2) < (N:ℝ)^HistoricalThirdCoarse.initial e := by
    apply power_compare (D := D) (a := j+rank) (k := rank+2)
    have hk : 0 < (rank:ℝ)+2 := by norm_num [rank]
    have hU' := (lt_div_iff₀ hk).mp hUb
    have hE : (5978/10000:ℝ) ≤ HistoricalThirdCoarse.initial e := by
      norm_num [HistoricalThirdCoarse.initial,VariableEnvelope.extendedDistributionCap]
      linarith
    push_cast
    calc
      _ < ((D:ℝ)*U)*((rank:ℝ)+2) := mul_lt_mul_of_pos_right hjU hk
      _ = D*(U*((rank:ℝ)+2)) := by ring
      _ < D*(5978/10000:ℝ) := mul_lt_mul_of_pos_left hU' hDR
      _ ≤ _ := mul_le_mul_of_nonneg_left hE hDR.le
  have hOutside : ¬ mediumSupport C N xs.prod := by
    have hMD : (M:ℝ) < D := by exact_mod_cast (show M < D by omega)
    have hGap := (div_lt_iff₀ hsRate).mp (hM.trans hMD)
    apply excludes_medium hC hN hSize
    dsimp only [N]
    push_cast
    rw [Real.log_pow]
    nlinarith only [hGap]
  have hRatio (r : ℕ) : Real.log ((2^r:ℕ):ℝ)/Real.log (N:ℝ) = (r:ℝ)/D := by
    dsimp only [N]
    push_cast
    rw [Real.log_pow,Real.log_pow]
    field_simp [hDR.ne',hlog2.ne']
  have htB : t ≤ Real.log ((2^j:ℕ):ℝ)/Real.log (N:ℝ) := by
    rw [hRatio,le_div_iff₀ hDR,mul_comm]
    exact hjt
  have hUB : Real.log (X:ℝ)/Real.log (N:ℝ) < U := by
    dsimp only [X]
    rw [hRatio,div_lt_iff₀ hDR]
    simpa only [Nat.cast_add,mul_comm U (D:ℝ)] using hjU
  have hCoord (pre : List ℕ) (hpre : pre ⊆ xs) (r : ℕ) (i' : Fin r) (hi' : i'.val < pre.length) :
      t ≤ primeHistoryLogCoordinates (N:ℝ) r pre i' ∧
        primeHistoryLogCoordinates (N:ℝ) r pre i' < U := by
    have hiR : i'.val < pre.reverse.length := by simp [hi']
    have hIn : pre.reverse[i'.val] ∈ xs :=
      hpre (List.mem_reverse.mp (List.getElem_mem _))
    obtain ⟨hl,hh⟩ := hb _ hIn
    have hl' : (0:ℝ) < (2^j:ℕ) := by positivity
    have hp : (0:ℝ) < pre.reverse[i'.val] := hl'.trans_le (by exact_mod_cast hl)
    unfold primeHistoryLogCoordinates primeHistoryTuple
    rw [List.getD_eq_getElem _ _ hiR]
    exact ⟨htB.trans (div_le_div_of_nonneg_right
      (Real.log_le_log hl' (by exact_mod_cast hl)) hLogN.le),
      (div_le_div_of_nonneg_right (Real.log_le_log hp (by exact_mod_cast hh)) hLogN.le).trans_lt hUB⟩
  refine ⟨D,by omega,xs,hsub,hlen,hSize,hOutside,?_⟩
  intro pre hpre hl
  have hAdm := ordinary_small_word hX hCubes pre (hl.trans_eq hlen) (fun p hp => (hb p (hpre hp)).2)
  have hs₁ (h : pre.length = 1) : HistoricalThirdCoarse.firstStop e m N pre := by
    obtain ⟨hl, hu⟩ := hCoord pre hpre 1 0 (by omega)
    refine ⟨i,hlo.le.trans hl,hu.trans hhi,?_⟩
    unfold VariableEnvelope.extendedFirstStop
    linarith [hstop]
  have hs₂ (h : 0 < pre.length) :
      primeHistoryLogCoordinates (N:ℝ) 1 (rosserAncestor 1 pre) 0 ≤ VariableEnvelope.mu := by
    have hh : 0 < (rosserAncestor 1 pre).length := by simp only [rosserAncestor_length]; omega
    exact (hCoord _ (fun _ hp => hpre ((List.drop_sublist _ _).subset hp)) 1 0 hh).2.le.trans hUμ.le
  have hs₃ (h : 3 ≤ pre.length) : ∀ j ∈ HistoricalThirdCoarse.cells e chi m,
      primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 pre) ∉ logPrimeMeshCell 0 meshRight m j := by
    apply historical_diagonal_outside e chi m i
    intro r
    have hh : r.val < (rosserAncestor 3 pre).length := by
      rw [rosserAncestor_length,min_eq_left h]
      exact r.isLt
    obtain ⟨l,u⟩ := hCoord _ (fun _ hp => hpre ((List.drop_sublist _ _).subset hp)) 3 r hh
    exact ⟨hlo.le.trans l,u.trans hhi⟩
  have hs₈ : primeHistoryLogCoordinates (N:ℝ) 8 (rosserAncestor 8 pre) 2 ≤ 1/100 := by
    exact (coord_bounds hN hX (rosserAncestor 8 pre) (fun p hp =>
      ⟨(Nat.one_le_pow _ _ (by decide)).trans (hb p (hpre ((List.drop_sublist _ _).subset hp))).1,
        (hb p (hpre ((List.drop_sublist _ _).subset hp))).2⟩) 8 2).2.trans
      ((hUB.trans hUcut).le)
  refine ⟨hAdm,hs₁,hs₂,hs₃,hs₈,?_⟩
  intro b
  change HistoricalThirdCoarse.policy e chi m ω₀ (N:ℝ) b pre = true
  cases b
  · by_cases ht : pre.length ≤ 2
    · rw [HistoricalThirdCoarse.policy_through_two _ _ _ _ _ _ _ ht]
      change decide (ordinaryRosserPrefixAdmissible false ((N:ℝ)^HistoricalThirdCoarse.initial e) pre ∧
        (pre.length = 1 → HistoricalThirdCoarse.firstStop e m (N:ℝ) pre)) = true
      exact decide_eq_true ⟨hAdm,hs₁⟩
    · simp only [HistoricalThirdCoarse.policy,thirdCappedUpperPolicy,firstExitDepthSplicePolicy,if_neg ht]
      change ordinaryParityRosserPolicy false
        (HistoricalThirdCoarse.rawLevel e chi m ω₀ (N:ℝ) (rosserAncestor 3 pre)) false pre = true
      rw [HistoricalThirdCoarse.rawLevel_outside e chi m ω₀ (N:ℝ) _ (hs₃ (by omega))]
      change decide (ordinaryRosserPrefixAdmissible false ((N:ℝ)^HistoricalThirdCoarse.initial e) pre) = true
      exact decide_eq_true hAdm
  · exact HistoricalThirdCoarse.policy_even _ _ _ _ _ _

/-- For a squarefree even word, its own retained witness makes the
original outer test positive, regardless of the history label. The
unique small/rough factorization uses the small factor one. -/
theorem rho_one_of_even_raw_word (N cap : ℕ) (w z tau L : ℝ) (hL : 1 < L)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (xs : List ℕ)
    (hSub : xs <+ roughPrimeUniverse N cap w z) (hEven : Even xs.length)
    (hRaw : xs.prod ∈ rawSupport keep N cap w z) :
    xs.prod ∈ P4AUpperTaggedBetaAttachment.support N cap w z ∧
      xs.prod.primeFactorsList.length = xs.length ∧
      P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L xs.prod = 1 := by
  have hU := rawSupport_subset_universe keep N cap w z hRaw
  have hP (p) (hp : p ∈ xs) : p.Prime := mem_roughPrimeUniverse_prime (hSub.subset hp)
  have hLen := (Nat.primeFactorsList_unique rfl hP).length_eq.symm
  have hMu : (ArithmeticFunction.moebius xs.prod:ℝ) = 1 := by
    rw [actualPrimeVector_moebius_eq_sign xs hP ((roughPrimeUniverse_nodup N cap w z).sublist hSub),
      hEven.neg_one_pow,Int.cast_one]
  have hCoeff : coefficient keep tag N cap w z tau xs.prod = 1 := by
    have hOut := outer_of_raw keep tag N cap w z tau hRaw
    simp [coefficient,hU,hMu,hOut]
  have hOne : 1 ∈ actualSmallRosserSupport N cap w :=
    Nat.mem_divisors.mpr ⟨one_dvd _,actualSmallPrimeProduct_ne_zero N cap w⟩
  have hPlus : actualSmallRosserPlus N cap w L 1 = 1 :=
    MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.upperWeight_one
      (actualSmallPrimeProduct_ne_zero N cap w) hL
  have hCar : xs.prod ∈ P4AUpperTaggedBetaAttachment.support N cap w z :=
    mem_image.mpr ⟨(1,xs.prod),mem_product.mpr ⟨hOne,hU⟩,one_mul _⟩
  have h := P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L hOne hU
  exact ⟨hCar,hLen,by simpa [hCoeff,hPlus] using h⟩


end
end ImbalancedChen.P3BHistoricalThirdFallbackWitness
