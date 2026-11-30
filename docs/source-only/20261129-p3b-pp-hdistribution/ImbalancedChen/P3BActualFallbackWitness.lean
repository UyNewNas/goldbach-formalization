import ImbalancedChen.P3BActualFallbackLicence

/-! Concrete arithmetic witness to the fallback support gap. No
primality computations at enormous N: disjoint dyadic intervals and
Bertrand give the actual primes. -/
namespace ImbalancedChen.P3BActualFallbackLicence
noncomputable section
open Classical Filter Finset Part3 P3BActualModulusRankSplit
open scoped BigOperators Topology List
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Part3.ActualCompactAllRankSupport

private def primeAt (a : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2^a) (by positivity))

private theorem primeAt_spec (a : ℕ) :
    (primeAt a).Prime ∧ 2^a < primeAt a ∧ primeAt a ≤ 2^(a+1) := by
  simpa only [primeAt,pow_succ,mul_comm] using
    (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (2^a) (by positivity)))

private def target (m : ℕ) : ℕ := 2^(100000000*m)

private theorem target_rpow (m k : ℕ) :
    (target m:ℝ)^((k:ℝ)/100000000) = ((2^(k*m):ℕ):ℝ) := by
  calc
    _ = ((2:ℝ)^((100000000*m:ℕ):ℝ))^((k:ℝ)/100000000) := by
      simp only [target,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_natCast]
    _ = (2:ℝ)^(((100000000*m:ℕ):ℝ)*((k:ℝ)/100000000)) :=
      (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2:ℝ)^((k*m:ℕ):ℝ) := by congr 1; push_cast; ring
    _ = _ := by simp only [Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]

private theorem primeAt_bounds (m k a : ℕ) (hlo : k*m ≤ a) (hhi : a+1 ≤ (k+1)*m) :
    (target m:ℝ)^((k:ℝ)/100000000) < primeAt a ∧
    (primeAt a:ℝ) ≤ (target m:ℝ)^(((k+1:ℕ):ℝ)/100000000) := by
  rw [target_rpow,target_rpow]
  constructor
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hlo).trans_lt (primeAt_spec a).2.1
  · exact_mod_cast (primeAt_spec a).2.2.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hhi)

private theorem product_bounds (m : ℕ) (hm : 4096 ≤ m) :
    ∃ (p0 p1 : ℕ) (tail : List ℕ),
      tail.length=4096 ∧ (p0::p1::tail).Pairwise (· > ·) ∧
      (∀ p∈p0::p1::tail, p.Prime) ∧
      (target m:ℝ)^(19/100:ℝ) < p0 ∧ (p0:ℝ) ≤ (target m:ℝ)^(19000001/100000000:ℝ) ∧
      (target m:ℝ)^(18/100:ℝ) < p1 ∧ (p1:ℝ) ≤ (target m:ℝ)^(18000001/100000000:ℝ) ∧
      (∀ p∈tail, (target m:ℝ)^(5562/100000000:ℝ) < p ∧
        (p:ℝ) ≤ (target m:ℝ)^(5563/100000000:ℝ)) := by
  let p0 := primeAt (19000000*m)
  let p1 := primeAt (18000000*m)
  let a (i : Fin 4096) := 5562*m+(4095-i.val)
  let tail := List.ofFn (fun i : Fin 4096 => primeAt (a i))
  have hn : 1 < target m := by
    unfold target
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hnR : (1:ℝ) < target m := by exact_mod_cast hn
  have h0 := primeAt_bounds m 19000000 (19000000*m) le_rfl (by omega)
  have h1 := primeAt_bounds m 18000000 (18000000*m) le_rfl (by omega)
  have h0' : (target m:ℝ)^(19/100:ℝ) < p0 ∧ (p0:ℝ) ≤ (target m:ℝ)^(19000001/100000000:ℝ) := by
    simpa [p0, show (19000000:ℝ)/100000000=19/100 by norm_num] using h0
  have h1' : (target m:ℝ)^(18/100:ℝ) < p1 ∧ (p1:ℝ) ≤ (target m:ℝ)^(18000001/100000000:ℝ) := by
    simpa [p1, show (18000000:ℝ)/100000000=18/100 by norm_num] using h1
  have ht (p : ℕ) (hp : p∈tail) :
      (target m:ℝ)^(5562/100000000:ℝ) < p ∧ (p:ℝ) ≤ (target m:ℝ)^(5563/100000000:ℝ) := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
    rw [←hi]
    have ha := primeAt_bounds m 5562 (a i) (by dsimp [a]; omega) (by dsimp [a]; omega)
    simpa using ha
  have h01 : p1 < p0 := by
    exact_mod_cast h1'.2.trans_lt (((Real.rpow_lt_rpow_left_iff hnR).mpr
      (by norm_num : (18000001/100000000:ℝ) < 19/100)).trans h0'.1)
  have h1t (p : ℕ) (hp : p∈tail) : p < p1 := by
    exact_mod_cast (ht p hp).2.trans_lt (((Real.rpow_lt_rpow_left_iff hnR).mpr
      (by norm_num : (5563/100000000:ℝ) < 18/100)).trans h1'.1)
  have hsort : tail.Pairwise (· > ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hj' : j < 4096 := by
      change j < (List.ofFn (fun i : Fin 4096 => primeAt (a i))).length at hj
      rwa [List.length_ofFn] at hj
    simp only [tail,List.getElem_ofFn]
    apply (primeAt_spec _).2.2.trans_lt
    apply (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) _).trans_lt (primeAt_spec _).2.1
    dsimp [a]
    omega
  have hsort' : (p0::p1::tail).Pairwise (· > ·) := by
    rw [List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,⟨h1t,hsort⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h01
    · exact (h1t p hp).trans h01
  refine ⟨p0,p1,tail,by exact List.length_ofFn,hsort',?_,h0'.1,h0'.2,h1'.1,h1'.2,ht⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact (primeAt_spec _).1
  rcases List.mem_cons.mp hp with rfl|hp
  · exact (primeAt_spec _).1
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  rw [←hi]
  exact (primeAt_spec _).1

private theorem firstStop_of_wall {mesh N p0 p1 p2 : ℕ} {e : ℝ}
    (he : 0 ≤ e)
    (horder : primeHistoryLogCoordinates (N:ℝ) 3 [p2,p1,p0] ∈ actualExtendedThirdClosedOrder)
    (hwall : primeHistoryLogCoordinates (N:ℝ) 3 [p2,p1,p0] 0 +
      actualExtendedThirdDyadicStep mesh ≤ thirdPrefixRho-4*e) :
    actualExtendedThirdCompactFirstStop e mesh N [p0] := by
  let t := primeHistoryLogCoordinates (N:ℝ) 3 [p2,p1,p0]
  have hxrho : t 0 < thirdPrefixRho := by
    linarith [actualExtendedThirdDyadicStep_pos mesh]
  obtain ⟨j,hj⟩ := exists_actualExtendedThirdOwnedCell horder hxrho
  have hc := actualExtendedThirdOwnedCell_subset_physicalCell mesh j hj
  have hh := (actualExtendedThirdDyadicHi_le_point_add_step hc 0).trans hwall
  refine ⟨j 0,?_,?_,?_⟩
  · have h := (hj.1 0 (Set.mem_univ _)).1
    change actualExtendedThirdDyadicLo mesh j 0 ≤ Real.log (p0:ℝ)/Real.log (N:ℝ) at h
    exact h
  · have h := (hj.1 0 (Set.mem_univ _)).2
    change Real.log (p0:ℝ)/Real.log (N:ℝ) < actualExtendedThirdDyadicHi mesh j 0 at h
    exact h
  · simpa only [actualExtendedThirdDyadicHi] using hh

/-- Actual nonzero coefficient at modulus above N^0.5978, at
arbitrarily large even N, with the literal compact policy parameters.
No factorization or spectral assumption is used. -/
theorem fallback_unlicensed_witness (m : ℕ) (hm : 4096 ≤ m) :
    ∃ q : ℕ, (target m:ℝ)^(5978/10000:ℝ) < q ∧
      rho (1/100000) (1/10000) (1/100000000) 24 (target m) id q ≠ 0 := by
  obtain ⟨p0,p1,tail,htlen,hsort,hprime,h0lo,h0hi,h1lo,h1hi,ht⟩ := product_bounds m hm
  let N := target m
  let X : ℝ := N
  let chosen := p0::p1::tail
  have hN : 1 < N := by
    unfold N target
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hX : 1 < X := by
    change (1:ℝ) < (N:ℝ)
    exact_mod_cast hN
  have hXp : 0 < X := zero_lt_one.trans hX
  have hX0 : 0 ≤ X := hXp.le
  have h0pos : 0 < p0 := (hprime p0 (by simp)).pos
  have h1pos : 0 < p1 := (hprime p1 (by simp)).pos
  have htpos (p : ℕ) (hp : p∈tail) : 0 < p := (hprime p (by simp [hp])).pos
  have htlo : X^(4096*(5562/100000000):ℝ) ≤ (tail.prod:ℝ) := by
    have hh := List.prod_map_le_prod_map₀ (s:=tail)
      (fun _ => X^(5562/100000000:ℝ)) (fun p => (p:ℝ)) (fun _ _ => by positivity)
      (fun p hp => (ht p hp).1.le)
    simp only [List.map_const',List.prod_replicate,htlen,actualNatList_cast_prod] at hh
    simpa only [←Real.rpow_natCast,←Real.rpow_mul hX0,mul_comm,Nat.cast_ofNat] using hh
  have hthi : (tail.prod:ℝ) ≤ X^(4096*(5563/100000000):ℝ) := by
    have hh := List.prod_map_le_prod_map₀ (s:=tail)
      (fun p => (p:ℝ)) (fun _ => X^(5563/100000000:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (fun p hp => (ht p hp).2)
    simp only [List.map_const',List.prod_replicate,htlen,actualNatList_cast_prod] at hh
    simpa only [←Real.rpow_natCast,←Real.rpow_mul hX0,mul_comm,Nat.cast_ofNat] using hh
  have hqlo : X^(59781952/100000000:ℝ) ≤ (chosen.prod:ℝ) := by
    calc
      _ = X^(19/100:ℝ)*X^(18/100:ℝ)*X^(4096*(5562/100000000):ℝ) := by
        rw [←Real.rpow_add hXp,←Real.rpow_add hXp]; congr 1; norm_num
      _ ≤ (p0:ℝ)*p1*tail.prod := by gcongr
      _ = _ := by simp [chosen,Nat.cast_mul,mul_assoc]
  have hqhi : (chosen.prod:ℝ) ≤ X^(59786050/100000000:ℝ) := by
    calc
      _ = (p0:ℝ)*p1*tail.prod := by simp [chosen,Nat.cast_mul,mul_assoc]
      _ ≤ X^(19000001/100000000:ℝ)*X^(18000001/100000000:ℝ)*X^(4096*(5563/100000000):ℝ) := by gcongr
      _ = _ := by rw [←Real.rpow_add hXp,←Real.rpow_add hXp]; congr 1; norm_num
  let R := X^(thirdPrefixTheta-2*(1/100000))
  have hqR : (chosen.prod:ℝ) < R := hqhi.trans_lt
    ((Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num [thirdPrefixTheta]))
  have h0cube : (p0:ℝ)^3 < R := by
    calc
      _ ≤ (X^(19000001/100000000:ℝ))^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h0hi _
      _ = X^(3*(19000001/100000000):ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hX0]; congr 1; ring
      _ < _ := (Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num [R,thirdPrefixTheta])
  have htCube (p : ℕ) (hp : p∈tail) : (chosen.prod:ℝ)*(p:ℝ)^2 < R := by
    calc
      _ ≤ X^(59786050/100000000:ℝ)*(X^(5563/100000000:ℝ))^2 :=
        mul_le_mul hqhi (pow_le_pow_left₀ (Nat.cast_nonneg _) (ht p hp).2 _) (by positivity) (by positivity)
      _ = X^(59797176/100000000:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hX0,←Real.rpow_add hXp]; congr 1; norm_num
      _ < _ := (Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num [R,thirdPrefixTheta])
  have hnd : chosen.Nodup := hsort.nodup
  have hprodpos : 0 < chosen.prod := List.prod_pos (fun p hp => (hprime p hp).pos)
  have hFinprod : (∏ p∈chosen.toFinset,p)=chosen.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) hnd
  have hOrd : ordinaryRosserPrefixAdmissible false R chosen.reverse := by
    refine ⟨by simpa only [List.prod_reverse] using hqR,?_⟩
    change UpperAdmissibleSet R chosen.reverse.toFinset
    rw [List.toFinset_reverse]
    intro p hp hodd
    have hpm : p∈chosen := List.mem_toFinset.mp hp
    rcases List.mem_cons.mp hpm with hp0|hpm
    · subst p
      have hh := decreasing_filter_eq_take chosen hsort 0 (by simp [chosen])
      change chosen.toFinset.filter (fun q => p0 ≤ q) = {p0} at hh
      rw [hh]
      simpa [pow_succ,mul_comm,mul_assoc] using h0cube
    · rcases List.mem_cons.mp hpm with hp1|hpt
      · subst p
        have hh := decreasing_filter_eq_take chosen hsort 1 (by simp [chosen])
        have hh' : chosen.toFinset.filter (fun q => p1 ≤ q) = {p0,p1} := by
          simpa [chosen] using hh
        have hne : p0≠p1 := ne_of_gt ((List.pairwise_cons.mp hsort).1 p1 (by simp))
        rw [hh'] at hodd
        exact (hodd (by simp [Finset.card_insert_of_notMem,hne])).elim
      · have hsub := Finset.filter_subset (fun q => p ≤ q) chosen.toFinset
        have hdvd := Finset.prod_dvd_prod_of_subset _ _ id hsub
        simp only [id_eq,hFinprod] at hdvd
        have hle := Nat.le_of_dvd hprodpos hdvd
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg (p:ℝ))).trans_lt (htCube p hpt)
  have hall (p : ℕ) (hp : p∈chosen) :
      X^(5562/100000000:ℝ) < p ∧ (p:ℝ) ≤ X^(19000001/100000000:ℝ) := by
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨((Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num : (5562/100000000:ℝ) < 19/100)).trans h0lo,h0hi⟩
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨((Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num : (5562/100000000:ℝ) < 18/100)).trans h1lo,
        h1hi.trans ((Real.rpow_le_rpow_left_iff hX).mpr (by norm_num))⟩
    · exact ⟨(ht p hp).1,(ht p hp).2.trans ((Real.rpow_le_rpow_left_iff hX).mpr (by norm_num))⟩
  have hUniverse : ∀ p∈chosen, p∈roughPrimeUniverse N N (X^((1/100000000:ℝ)^2)) (X^thirdPrefixRho) := by
    intro p hp
    have hprimep := hprime p hp
    have ⟨hlo,hhi⟩ := hall p hp
    have hp2 : 2 < p := by
      have h2 : (2:ℝ) ≤ X^(5562/100000000:ℝ) := by
        change (2:ℝ) ≤ (target m:ℝ)^((5562:ℝ)/100000000)
        have heq := target_rpow m 5562
        norm_num only [Nat.cast_ofNat] at heq
        rw [show (5562/100000000:ℝ)=2781/50000000 by norm_num,heq]
        exact_mod_cast Nat.le_pow (a:=2) (by omega : 0 < 5562*m)
      exact_mod_cast h2.trans_lt hlo
    have hnot : ¬p∣N := by
      intro hdiv
      have hpD := hprimep.dvd_of_dvd_pow (show p∣2^(100000000*m) from hdiv)
      have heq := (Nat.prime_dvd_prime_iff_eq hprimep Nat.prime_two).mp hpD
      omega
    have hcap : X^thirdPrefixRho ≤ (N:ℝ) := by
      change X^thirdPrefixRho ≤ X
      calc
        X^thirdPrefixRho ≤ X^(1:ℝ) := (Real.rpow_le_rpow_left_iff hX).mpr (by norm_num [thirdPrefixRho])
        _ = X := Real.rpow_one X
    refine (mem_roughPrimeUniverse_iff_of_cutoff_le_cap hcap).mpr ⟨hprimep,hnot,?_,?_⟩
    · exact ((Real.rpow_le_rpow_left_iff hX).mpr
        (by norm_num : ((1/100000000:ℝ)^2) ≤ 5562/100000000)).trans hlo.le
    · exact hhi.trans_lt ((Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num [thirdPrefixRho]))
  have hsub : chosen <+ roughPrimeUniverse N N (X^((1/100000000:ℝ)^2)) (X^thirdPrefixRho) :=
    List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hnd hUniverse) hsort
      (roughPrimeUniverse_pairwise_gt _ _ _ _)
  have htailNE : tail≠[] := by intro he; simp [he] at htlen
  obtain ⟨p2,ts,he⟩ := List.exists_cons_of_ne_nil htailNE
  let t := primeHistoryLogCoordinates X 3 [p2,p1,p0]
  have hp2pos : 0 < p2 := htpos p2 (by simp [he])
  have ht2 : t 2 = Real.log (p2:ℝ)/Real.log X := by rfl
  have ht1 : t 1 = Real.log (p1:ℝ)/Real.log X := by rfl
  have ht0 : t 0 = Real.log (p0:ℝ)/Real.log X := by rfl
  have hposLog : 0 < Real.log X := Real.log_pos hX
  have hthird : t 2 < (1/10000:ℝ) := by
    rw [ht2]
    apply (div_lt_iff₀ hposLog).mpr
    have h := Real.log_lt_log (by exact_mod_cast hp2pos)
      ((ht p2 (by simp [he])).2.trans_lt
        ((Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num : (5563/100000000:ℝ) < 1/10000)))
    simpa only [Real.log_rpow hXp] using h
  have hfirst : t 0 ≤ (19000001/100000000:ℝ) := by
    rw [ht0]
    apply (div_le_iff₀ hposLog).mpr
    have h0hi' : (p0:ℝ) ≤ X^(19000001/100000000:ℝ) := h0hi
    simpa only [Real.log_rpow hXp] using Real.log_le_log (by exact_mod_cast h0pos) h0hi'
  have horder : t∈actualExtendedThirdClosedOrder := by
    change 0 ≤ t 2 ∧ t 2 ≤ t 1 ∧ t 1 ≤ t 0
    have h0p1 : p1 < p0 := (List.pairwise_cons.mp hsort).1 p1 (by simp)
    have h1p2 : p2 < p1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 p2 (by simp [he])
    rw [ht2,ht1,ht0]
    exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hp2pos)) hposLog.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp2pos) (by exact_mod_cast h1p2.le)) hposLog.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast h1pos) (by exact_mod_cast h0p1.le)) hposLog.le⟩
  have hstop : actualExtendedThirdCompactFirstStop (1/100000) 24 N [p0] := by
    have hwall : t 0+actualExtendedThirdDyadicStep 24 ≤ thirdPrefixRho-4*(1/100000) := by
      unfold actualExtendedThirdDyadicStep thirdPrefixRho
      linarith only [hfirst]
    exact firstStop_of_wall (by norm_num) horder hwall
  refine ⟨chosen.prod,((Real.rpow_lt_rpow_left_iff hX).mpr (by norm_num : (5978/10000:ℝ) < 59781952/100000000)).trans_le hqlo,?_⟩
  have hsub' : (p0::p1::p2::ts) <+ roughPrimeUniverse N N (X^((1/100000000:ℝ)^2)) (X^thirdPrefixRho) := by
    simpa only [chosen,he] using hsub
  have hadm' : ordinaryRosserPrefixAdmissible false R (p0::p1::p2::ts).reverse := by
    simpa only [chosen,he] using hOrd
  have hh := fallback_word_nonzero (1/100000) (1/10000) (1/100000000) 24 N id hN (by norm_num) p0 p1 p2 ts hsub' hstop hthird hadm'
  simpa only [chosen,he] using hh

/-- For any fixed admissibility constants, there are arbitrarily large
targets with a nonzero actual fallback coefficient which cannot occur in
any admissible medium factor carrier at a bounded-multiple local scale. -/
theorem arbitrarily_large_fallback_not_medium_licensed
    {c0 C : ℝ} (hc0 : 0 < c0) (hC : 0 < C) :
    ∀ N0 : ℕ, ∃ N≥N0, ∃ q : ℕ, Even N ∧
      rho (1/100000) (1/10000) (1/100000000) 24 N id q ≠ 0 ∧
      (N:ℝ)^(5978/10000:ℝ) < q ∧
      ∀ {B : ℕ} {sigma kap : ℝ} {d : MediumAtom},
        0 ≤ sigma → MediumAdmissible B sigma kap c0 d →
        d.scale ≤ C*(N:ℝ) → q∉d.physicalFactorModuli := by
  obtain ⟨N1,hN1⟩ := eventually_atTop.mp
    (eventually_medium_excludes_above_cap hc0 hC (by norm_num : (153/256:ℝ) < 5978/10000))
  intro N0
  let m := max 4096 (max N0 N1)
  let N := target m
  have hm : 4096 ≤ m := le_max_left _ _
  have hNge : m ≤ N := by
    unfold N target
    exact (show m ≤ 100000000*m by omega).trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < (2:ℕ))))
  have hN0 := (show N0 ≤ m from (le_max_left _ _).trans (le_max_right _ _)).trans hNge
  have hN1' := (show N1 ≤ m from (le_max_right _ _).trans (le_max_right _ _)).trans hNge
  obtain ⟨q,hq,hne⟩ := fallback_unlicensed_witness m hm
  have hEven : Even N := by
    change Even (2^(100000000*m))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 100000000*m ≠ 0 by omega)
    rw [hk,pow_succ]
    exact ⟨2^k,by omega⟩
  refine ⟨N,hN0,q,hEven,hne,hq,?_⟩
  intro B sigma kap d hs hd hscale hmem
  exact (not_lt_of_ge hq.le) (hN1 N hN1' hs hd hscale q hmem)

end
end ImbalancedChen.P3BActualFallbackLicence

