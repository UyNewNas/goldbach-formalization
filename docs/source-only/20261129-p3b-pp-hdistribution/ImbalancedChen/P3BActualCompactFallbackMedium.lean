import ImbalancedChen.P3BActualCompactPaidModuli
import ImbalancedChen.P4AActualMediumProductCeiling
import Mathlib.NumberTheory.Bertrand

/-! The actual compact fallback admits nonzero coefficients above the
physical carrier of the frozen F041 Medium atoms. The elementary
cluster and ceiling arguments are reused from the historical T04
source. The policy and coefficient computations below concern the
current compact upper coefficient. -/

namespace ImbalancedChen.P5Z.ActualCompactFallback

noncomputable section
open Classical Finset Part3 P3BActualAttachedCoarseCap
open P5Z.ActualCompactRankTwo
open private roughSupportTwo from ImbalancedChen.P3BActualCompactRankTwo
open scoped BigOperators List
private theorem product_bounds {l u : ℕ} (xs : List ℕ) (h : ∀ p ∈ xs, l≤p ∧ p≤u) :
    l^xs.length≤xs.prod ∧ xs.prod≤u^xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hl,hu⟩ := h p List.mem_cons_self
    obtain ⟨hl',hu'⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact ⟨Nat.mul_le_mul hl hl',Nat.mul_le_mul hu hu'⟩

private theorem ordinary_small_word {X k : ℕ} (hX : 1≤X) {R : ℝ}
    (hR : (X:ℝ)^(k+2)<R) (xs : List ℕ) (hlen : xs.length≤k)
    (h : ∀ p ∈ xs, p≤X) : ordinaryRosserPrefixAdmissible false R xs := by
  have H := (product_bounds (l:=0) xs (fun p hp => ⟨Nat.zero_le _,h p hp⟩)).2
  have H' : xs.prod≤X^(k+2) := H.trans (pow_le_pow_right₀ hX (by omega))
  refine ⟨lt_of_le_of_lt (by exact_mod_cast H') hR,?_⟩
  intro p hp _
  let S := xs.toFinset.filter (fun q => p≤q)
  have hc : S.card≤k := (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((List.toFinset_card_le xs).trans hlen)
  have hs : S.prod id ≤ X^k := calc
    _ ≤ ∏ _q ∈ S, X := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq =>
      h q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1))
    _ = X^S.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hX hc
  have hp' := h p (List.mem_toFinset.mp hp)
  have hm : (S.prod id)*p^2 ≤ X^(k+2) := by
    rw [pow_add]
    exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hp' _)
  exact lt_of_le_of_lt (by exact_mod_cast hm) hR

private theorem tuple_value {xs : List ℕ} (k : ℕ) (i : Fin k) :
    primeHistoryTuple k xs i=0 ∨ primeHistoryTuple k xs i ∈ xs := by
  unfold primeHistoryTuple
  by_cases hi : i.val<xs.reverse.length
  · right
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_reverse.mp (List.getElem_mem _)
  · exact Or.inl (List.getD_eq_default _ _ (le_of_not_gt hi))

private theorem coord_bounds {N : ℕ} (hN : 1<N) {X : ℕ} (hX : 1≤X)
    (xs : List ℕ) (h : ∀ p ∈ xs, 1≤p ∧ p≤X) (k : ℕ) (i : Fin k) :
    0≤primeHistoryLogCoordinates (N:ℝ) k xs i ∧
      primeHistoryLogCoordinates (N:ℝ) k xs i ≤ Real.log X/Real.log N := by
  have hn : 0<Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hx : 0≤Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  rcases tuple_value (xs:=xs) k i with hz|hm
  · simp [primeHistoryLogCoordinates,hz,div_nonneg hx hn.le]
  · obtain ⟨hp,hu⟩ := h _ hm
    exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hp)) hn.le,
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hu)) hn.le⟩


/-- k distinct odd primes between 2^j and 2^(j+k), coprime to *every*
target 2^D. Each dyadic interval is disjoint at its assigned endpoint. -/
private theorem dyadic_primes (k j D : ℕ) (hj : 1≤j) :
    ∃ p : Fin k → ℕ, StrictMono p ∧
      ∀ i, (p i).Prime ∧ ¬p i ∣ 2^D ∧ 2^j < p i ∧ p i ≤ 2^(j+k) := by
  classical
  have hex (i : Fin k) := Nat.exists_prime_lt_and_le_two_mul (2^(j+i.val)) (by positivity)
  choose p hpr hlo hhi using hex
  have H (i : Fin k) : p i≤2^(j+i.val+1) := by simpa [pow_succ'] using hhi i
  have L0 (i : Fin k) : 2^j < p i :=
    (pow_le_pow_right₀ (by norm_num : 1≤(2:ℕ)) (by omega : j≤j+i.val)).trans_lt (hlo i)
  refine ⟨p,?_,?_⟩
  · intro i l hil
    have hil' : i.val<l.val := hil
    exact (H i).trans_lt ((pow_le_pow_right₀ (by norm_num : 1≤(2:ℕ))
      (by omega : j+i.val+1≤j+l.val)).trans_lt (hlo l))
  · intro i
    have h₂ : 2 < p i := lt_of_le_of_lt (by simpa using
      (pow_le_pow_right₀ (by norm_num : 1≤(2:ℕ)) hj)) (L0 i)
    refine ⟨hpr i,fun h => ?_,L0 i,(H i).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    exact (ne_of_gt h₂) ((Nat.prime_dvd_prime_iff_eq (hpr i) Nat.prime_two).mp
      ((hpr i).dvd_of_dvd_pow h))

private theorem power_compare {D a k : ℕ} {s : ℝ}
    (h : (a:ℝ)*k < (D:ℝ)*s) :
    (((2^a:ℕ):ℝ)^k) < ((2^D:ℕ):ℝ)^s := by
  have h₂ : Real.log 2>0 := Real.log_pos (by norm_num)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  push_cast
  rw [Real.log_pow,Real.log_pow,Real.log_rpow (by positivity),Real.log_pow]
  nlinarith [mul_lt_mul_of_pos_right h h₂]

private theorem power_compare' {D a k : ℕ} {s : ℝ}
    (h : (D:ℝ)*s < (a:ℝ)*k) :
    ((2^D:ℕ):ℝ)^s < (((2^a:ℕ):ℝ)^k) := by
  have h₂ : Real.log 2>0 := Real.log_pos (by norm_num)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  push_cast
  rw [Real.log_rpow (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  nlinarith [mul_lt_mul_of_pos_right h h₂]


private theorem pick_rank {s theta B : ℝ} (hs : 0<s) (hst : s<theta) (hB : 0<B) :
    ∃ k : ℕ, Even k ∧ 0<k ∧ ∃ t : ℝ, 0<t ∧ t<B ∧ s<k*t ∧ (k+2:ℝ)*t<theta := by
  let h := (s+theta)/2
  have hs' : s<h := by dsimp [h]; linarith
  have ht' : h<theta := by dsimp [h]; linarith
  have hh := hs.trans hs'
  obtain ⟨m,hm⟩ := exists_nat_gt (max (h/B) ((2*h)/(theta-h)))
  let k := 2*(m+1)
  have hk : 0<k := by dsimp [k]; positivity
  have hmk : (m:ℝ)<k := by dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hbound := (div_lt_iff₀ hB).mp
    ((le_max_left _ _).trans_lt (hm.trans hmk) : h/B < k)
  have hgap := (div_lt_iff₀ (sub_pos.mpr ht')).mp
    ((le_max_right _ _).trans_lt (hm.trans hmk) : 2*h/(theta-h)<k)
  have heq : (k:ℝ)*(h/k)=h := by field_simp
  refine ⟨k,⟨m+1,by dsimp [k]; omega⟩,hk,h/k,div_pos hh hk',
    (div_lt_iff₀ hk').mpr (by linarith),by simpa only [heq] using hs',?_⟩
  calc
    ((k:ℝ)+2)*(h/k) = ((k+2)*h)/k := by ring
    _ < theta := (div_lt_iff₀ hk').mpr (by nlinarith)

private theorem integer_lengths {t U : ℝ} (ht : 0<t) (hU : t<U)
    (k D0 : ℕ) :
    ∃ D : ℕ, D0<D ∧ ∃ j : ℕ, 1≤j ∧ (D:ℝ)*t ≤ j ∧ (j:ℝ)+k < D*U := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max (D0:ℝ) (((k:ℝ)+1)/(U-t)))
  have h₀ : D0<D := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hD : (D0:ℝ)<D)
  have hD' : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hg := (div_lt_iff₀ (sub_pos.mpr hU)).mp
    (lt_of_le_of_lt (le_max_right _ _) hD : ((k:ℝ)+1)/(U-t)<D)
  let j := ⌈(D:ℝ)*t⌉₊
  have hlo : (D:ℝ)*t≤j := Nat.le_ceil _
  have hhi : (j:ℝ)<(D:ℝ)*t+1 := Nat.ceil_lt_add_one (mul_pos hD' ht).le
  have hj : 0<(j:ℝ) := (mul_pos hD' ht).trans_le hlo
  refine ⟨D,h₀,j,by exact_mod_cast hj,hlo,by nlinarith⟩


private theorem valid_of_prefix_tests (retain : Bool → List ℕ → Bool) (xs : List ℕ)
    (htest : ∀ (ys : List ℕ), (∀ p ∈ ys, p ∈ xs) → ys.length ≤ xs.length →
      ∀ b, retain b ys = true) : FirstExitValidSelection retain [] true xs := by
  suffices h : ∀ (rest pre : List ℕ) (b : Bool),
      (∀ p ∈ rest, p ∈ xs) → (∀ p ∈ pre, p ∈ xs) →
      pre.length + rest.length ≤ xs.length → FirstExitValidSelection retain pre b rest by
    exact h xs [] true (fun _ hp => hp) (by simp) (by simp)
  intro rest
  induction rest with
  | nil => intro pre b _ _ _; trivial
  | cons p ps ih =>
    intro pre b hrest hpre hlen
    have hp : p ∈ xs := hrest p List.mem_cons_self
    have hmem (q : ℕ) (hq : q ∈ p :: pre) : q ∈ xs := by
      rcases List.mem_cons.mp hq with h | h
      · rwa [h]
      · exact hpre q h
    exact ⟨htest (p :: pre) hmem (by simp only [List.length_cons] at *; omega) _,
      ih (p :: pre) (!b) (fun q hq => hrest q (List.mem_cons_of_mem _ hq)) hmem
        (by simp only [List.length_cons] at *; omega)⟩

private theorem clustered_compact_rho {e h epsilon : ℝ} {m N X : ℕ} (hN : 1 < N)
    (hε : 0 < epsilon) (hX : 1 ≤ X) (cap : ℕ → ℕ)
    (xs : List ℕ)
    (hxs : xs <+ roughPrimeUniverse N (cap N) ((N : ℝ) ^ (epsilon ^ 2))
      ((N : ℝ) ^ thirdPrefixRho))
    (heven : Even xs.length) (hRank : 3 ≤ xs.length) (hu : ∀ p ∈ xs, p ≤ X)
    (hbelow : Real.log X / Real.log N < h)
    (hfirst : Real.log X / Real.log N < actualExtendedThirdDyadicHi m (fun _ => 0) 0)
    (hstop : actualExtendedThirdDyadicHi m (fun _ => 0) 0 ≤ thirdPrefixRho - 4 * e)
    (hcube : (X : ℝ) ^ (xs.length + 2) < (N : ℝ) ^ (thirdPrefixTheta - 2 * e)) :
    xs.prod ∈ activeModuli e h epsilon m N cap ∧
      xs.prod ∉ rankTwoModuli e h epsilon m N cap ∧
      attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N xs.prod = 1 := by
  let w := (N : ℝ) ^ (epsilon ^ 2)
  let z := (N : ℝ) ^ thirdPrefixRho
  let L := (N : ℝ) ^ epsilon
  let retain := actualExtendedThirdCompactUpperPolicy e h m N
  have hprime (p : ℕ) (hp : p ∈ xs) : p.Prime :=
    mem_roughPrimeUniverse_prime (hxs.subset hp)
  have hTests (ys : List ℕ) (hmem : ∀ p ∈ ys, p ∈ xs) (hlen : ys.length ≤ xs.length)
      (positive : Bool) : retain positive ys = true := by
    have hout : ¬ actualExtendedThirdCompactActive e h m N (rosserAncestor 3 ys) := by
      rintro ⟨j, hj, hjOwn⟩
      have hcoord := (coord_bounds hN hX (rosserAncestor 3 ys)
        (fun p hp => by
          have h : p ∈ xs := hmem p ((List.drop_sublist _ _).subset hp)
          exact ⟨(hprime p h).pos, hu p h⟩) 3 2).2
      exact (not_lt_of_ge ((mem_filter.mp hj).2.trans ((hjOwn.1 2 (Set.mem_univ _)).1)))
        (hcoord.trans_lt hbelow)
    change actualExtendedThirdCompactUpperPolicy e h m N positive ys = true
    rw [actualExtendedThirdCompactUpperPolicy_inactive _ _ _ _ _ _ hout]
    cases positive
    · change decide (ordinaryRosserPrefixAdmissible false ((N : ℝ) ^ (thirdPrefixTheta - 2 * e)) ys ∧
        (ys.length = 1 → actualExtendedThirdCompactFirstStop e m N ys)) = true
      apply decide_eq_true
      refine ⟨ordinary_small_word hX hcube ys hlen (fun p hp => hu p (hmem p hp)), ?_⟩
      intro _
      have hcoord := coord_bounds hN hX ys
        (fun p hp => ⟨(hprime p (hmem p hp)).pos, hu p (hmem p hp)⟩) 1 0
      exact ⟨0, by simpa [actualExtendedThirdDyadicLo] using hcoord.1,
        hcoord.2.trans_lt hfirst, hstop⟩
    · simp [actualExtendedThirdCompactInitialPolicy, oddFirstExitPolicy]
  have hReach : xs.prod ∈ fixedRoughSupport (retain false) N (cap N) w z := by
    rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
      retain (actualExtendedThirdCompactUpperPolicy_even e h m N) N (cap N) w z]
    exact (mem_firstExitRetainedModuli_iff_validSelection _ _ _).mpr
      ⟨xs, hxs, valid_of_prefix_tests retain xs hTests, rfl⟩
  have hμ : ArithmeticFunction.moebius xs.prod = (1 : ℤ) := by
    rw [moebius_list_prod_eq_negOnePow_length xs
      ((roughPrimeUniverse_nodup _ _ _ _).sublist hxs) hprime, heven.neg_one_pow]
  have hR : fixedRoughCoefficient (retain false) N (cap N) w z xs.prod = 1 := by
    simp only [fixedRoughCoefficient, oddFirstExitRetainedCoefficient,
      show xs.prod ∈ oddFirstExitRetainedModuli (retain false) (fun _ => 1)
        (roughPrimeUniverse N (cap N) w z) from hReach, if_pos, hμ, Int.cast_one]
  have hM := actualSmallPrimeProduct_ne_zero N (cap N) w
  have hone : 1 ∈ actualSmallRosserSupport N (cap N) w := Nat.mem_divisors.mpr ⟨one_dvd _, hM⟩
  have hL : 1 < L := Real.one_lt_rpow (by exact_mod_cast hN) hε
  have hβ : actualSmallRosserPlus N (cap N) w L 1 = 1 :=
    MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.upperWeight_one hM hL
  have hval : attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N xs.prod = 1 := by
    have hv := smallRoughRho_mul
      (fun _ hd => actualSmallRosserSupport_smallPrimeSupportedAt N (cap N) w hd)
      (fun _ hd => fixedRoughSupport_roughPrimeSupportedAt (retain false) N (cap N) w z hd)
      (fixedRoughCoefficient (retain false) N (cap N) w z)
      (actualSmallRosserMinus N (cap N) w L) (actualSmallRosserPlus N (cap N) w L) hone hReach
    simpa [attachedUpperCoefficient, actualSmallRoughRho, retain, w, z, L,
      smallRoughPairCoefficient, signAttachedCoefficient, show (1 : ℝ) ≥ 0 by norm_num,
      hR, hβ] using hv
  refine ⟨mem_filter.mpr ⟨?_, by rw [hval]; norm_num⟩, ?_, hval⟩
  · simp only [attachedUpperModuli, one_mul]
    change xs.prod ∈ smallRoughModuli (actualSmallRosserSupport N (cap N) w)
      (fixedRoughSupport (retain false) N (cap N) w z)
    exact mem_image.mpr ⟨(1, xs.prod), mem_product.mpr ⟨hone,hReach⟩, one_mul _⟩
  · intro hrank
    rcases mem_image.mp hrank with ⟨⟨a, d⟩, had, heq⟩
    have ha := (mem_product.mp had).1
    have hd := mem_filter.mp (mem_product.mp had).2
    have hEqPair := smallRough_factorization_unique (d := (a, d)) (e := (1, xs.prod))
      (actualSmallRosserSupport_smallPrimeSupportedAt N (cap N) w ha)
      (fixedRoughSupport_roughPrimeSupportedAt (retain false) N (cap N) w z hd.1)
      (actualSmallRosserSupport_smallPrimeSupportedAt N (cap N) w hone)
      (fixedRoughSupport_roughPrimeSupportedAt (retain false) N (cap N) w z hReach)
      (show a * d = 1 * xs.prod by simpa only [one_mul] using heq)
    have hD : d = xs.prod := congrArg Prod.snd hEqPair
    have hl := (Nat.primeFactorsList_unique (n := xs.prod) rfl hprime).length_eq
    have hLenTwo := hd.2
    change d.primeFactorsList.length = 2 at hLenTwo
    rw [hD, ← hl] at hLenTwo
    exact (by decide : ¬ 3 ≤ 2) (hLenTwo ▸ hRank)

set_option maxHeartbeats 600000 in
private theorem clustered_target {e h epsilon s : ℝ} {m : ℕ}
    (k j D : ℕ) (he : Even k) (hk : 3 ≤ k) (hj : 1 ≤ j) (hD : 0 < D)
    (hε : 0 < epsilon) (hw : (D : ℝ) * epsilon ^ 2 < j) (hs : (D : ℝ) * s < (j : ℝ) * k)
    (hshort : (21 / 100 : ℝ) < s)
    (hbelow : (j : ℝ) + k < D * h)
    (hfirst : (j : ℝ) + k < D * actualExtendedThirdDyadicHi m (fun _ => 0) 0)
    (hstop : actualExtendedThirdDyadicHi m (fun _ => 0) 0 ≤ thirdPrefixRho - 4 * e)
    (hu : (j : ℝ) + k < D * thirdPrefixRho)
    (hcu : ((j : ℝ) + k) * (k + 2) < D * (thirdPrefixTheta - 2 * e)) :
    let N : ℕ := 2 ^ D
    let cap := fun T : ℕ => ⌈(T : ℝ) ^ thirdPrefixRho⌉₊
    ∃ q ∈ activeModuli e h epsilon m N cap \ shortOrRankTwoModuli e h epsilon m N cap,
      (N : ℝ) ^ s < (q : ℝ) ∧ attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N q = 1 := by
  intro N cap
  let X : ℕ := 2 ^ (j + k)
  obtain ⟨p, hp, H⟩ := dyadic_primes k j D hj
  let xs := (List.ofFn p).reverse
  have hN : 1 < N := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hD.ne'
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by decide)
  have hlen : xs.length = k := by simp [xs]
  have hmem (x : ℕ) (hx : x ∈ xs) : ∃ i, p i = x :=
    List.mem_ofFn.mp (List.mem_reverse.mp hx)
  have hward : ((N : ℝ) ^ (epsilon ^ 2)) < ((2 ^ j : ℕ) : ℝ) := by
    simpa only [pow_one] using (power_compare' (k := 1) (by simpa using hw))
  have hZ : (X : ℝ) < (N : ℝ) ^ thirdPrefixRho := by
    simpa only [pow_one] using (power_compare (a := j + k) (k := 1) (by simpa using hu))
  have hsort : xs.Pairwise (· > ·) := by
    simpa only [xs, List.pairwise_reverse] using (List.pairwise_ofFn.mpr hp)
  have hsub : xs <+ roughPrimeUniverse N (cap N) ((N : ℝ) ^ (epsilon ^ 2))
      ((N : ℝ) ^ thirdPrefixRho) := by
    apply List.sublist_of_subperm_of_pairwise _ hsort (roughPrimeUniverse_pairwise_gt _ _ _ _)
    apply List.subperm_of_subset hsort.nodup
    intro x hx
    obtain ⟨i, rfl⟩ := hmem x hx
    exact (mem_roughPrimeUniverse_iff_of_cutoff_le_cap (Nat.le_ceil _)).mpr
      ⟨(H i).1, (H i).2.1, hward.le.trans (by exact_mod_cast (H i).2.2.1.le),
        lt_of_le_of_lt (by exact_mod_cast (H i).2.2.2) hZ⟩
  have hr : Real.log X / Real.log N = ((j : ℝ) + k) / D := by
    dsimp only [X, N]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    field_simp [(by exact_mod_cast hD.ne' : (D : ℝ) ≠ 0), (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have Hx (x : ℕ) (hx : x ∈ xs) : 2 ^ j ≤ x ∧ x ≤ X := by
    obtain ⟨i, rfl⟩ := hmem x hx
    exact ⟨(H i).2.2.1.le, (H i).2.2.2⟩
  obtain ⟨hactive, hnotTwo, hval⟩ := clustered_compact_rho hN hε hX cap xs hsub
    (by simpa only [hlen] using he) (by simpa only [hlen] using hk) (fun x hx => (Hx x hx).2)
    (by rw [hr]; exact (div_lt_iff₀ hDR).mpr (by simpa only [mul_comm (D : ℝ)] using hbelow))
    (by rw [hr]; exact (div_lt_iff₀ hDR).mpr (by simpa only [mul_comm (D : ℝ)] using hfirst)) hstop
    (by rw [hlen]; apply power_compare; push_cast; exact hcu)
  have hprod := (product_bounds xs Hx).1
  rw [hlen] at hprod
  have hsize : (N : ℝ) ^ s < (xs.prod : ℝ) :=
    (power_compare' hs).trans_le (by exact_mod_cast hprod)
  refine ⟨xs.prod, mem_sdiff.mpr ⟨hactive, ?_⟩, hsize, hval⟩
  intro hpaid
  rcases mem_union.mp hpaid with hLow | hTwo
  · exact ((mem_filter.mp hLow).2.not_gt)
      ((Real.rpow_lt_rpow_of_exponent_lt hNR hshort).trans hsize)
  · exact hnotTwo (mem_inter.mp hTwo).1

/-- The unmodified three dyadic factor carriers of one local M atom.
The signed discrepancy on the counted primes is not part of membership. -/
def mediumSupport (C : ℝ) (N x : ℕ) : Prop :=
  ∃ (atom : Part3.MediumAtom) (B : ℕ) (sig kap c0 : ℝ), (0 : ℝ) ≤ sig ∧
    Part3.MediumAdmissible B sig kap c0 atom ∧ 1≤atom.scale ∧
    atom.scale≤C*(N:ℝ) ∧ atom.residue.natAbs=N ∧
    ∃ a ∈ Part3.factorCarrier atom.Q1, ∃ b ∈ Part3.factorCarrier atom.Q2,
    ∃ c ∈ Part3.factorCarrier atom.Q3, a*b*c=x

private theorem excludes_medium {C s : ℝ} (hC : 0<C) {N x : ℕ} (hN : 1<N)
    (hq : (N:ℝ)^s < (x:ℝ))
    (hgap : 8*Real.log 8+5*Real.log C < (8*s-(5-7/32))*Real.log N) :
    ¬mediumSupport C N x := by
  rintro ⟨atom,B,sig,kap,c0,hsig,hm,hscale,hup,hr,a,ha,b,hb,c,hc,hprod⟩
  have hNR : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hxR : (0:ℝ)<x := (Real.rpow_pos_of_pos hNR _).trans hq
  have hx : 0<x := by exact_mod_cast hxR
  have hl := P4AActualMediumProductCeiling.physical_ceiling hsig hm hscale
    (by rw [hr]; omega) ha hb hc (by simpa only [hprod] using hx)
  rw [hprod,hr] at hl
  have hlocal := Real.log_le_log (zero_lt_one.trans_le hscale) hup
  rw [Real.log_mul hC.ne' hNR.ne'] at hlocal
  have hpoint := Real.log_lt_log (Real.rpow_pos_of_pos hNR _) hq
  rw [Real.log_rpow hNR] at hpoint
  nlinarith

/-- For the current compact upper coefficient, the residual active support
contains a modulus outside the physical support of every frozen F041
Medium atom, at arbitrarily large even targets. The rough word is admitted
by the original first stop and belongs to the compact fallback. -/
theorem compact_unpaid_outside_medium
    {e h : ℝ} (he : 0 < e) (heSmall : e < 11 / 64000) (hh : 0 < h)
    (m : ℕ)
    (hstop : actualExtendedThirdDyadicHi m (fun _ => 0) 0 ≤ thirdPrefixRho - 4 * e) :
    ∃ t : ℝ, 0 < t ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ^ 2 < t →
      ∀ C : ℝ, 0 < C → ∀ D0 : ℕ, ∃ D : ℕ, D0 < D ∧
        let N : ℕ := 2 ^ D
        let cap := fun T : ℕ => ⌈(T : ℝ) ^ thirdPrefixRho⌉₊
        ∃ q ∈ activeModuli e h epsilon m N cap \ shortOrRankTwoModuli e h epsilon m N cap,
          attachedUpperCoefficient 1 thirdPrefixRho epsilon
            (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N q = 1 ∧
          ¬ mediumSupport C N q := by
  let theta := thirdPrefixTheta - 2 * e
  let s := ((153 / 256 : ℝ) + theta) / 2
  let first := actualExtendedThirdDyadicHi m (fun _ => 0) 0
  have hsCap : (153 / 256 : ℝ) < s := by
    dsimp [s, theta, thirdPrefixTheta]
    linarith
  have hs : 0 < s := (by norm_num : (0 : ℝ) < 153 / 256).trans hsCap
  have hsTheta : s < theta := by dsimp [s] at hsCap ⊢; linarith
  have hfirst : 0 < first := by simp [first, actualExtendedThirdDyadicHi, thirdPrefixRho]
  let B := min h first
  obtain ⟨k, hkEven, hk, t, ht, htB, hks, hkt⟩ :=
    pick_rank hs hsTheta (show 0 < B from lt_min hh hfirst)
  have hK : (0 : ℝ) < k + 2 := by positivity
  have hBρ : B ≤ thirdPrefixRho :=
    (min_le_right _ _).trans (hstop.trans (by linarith))
  have hkThree : 3 ≤ k := by
    have hρ : t < thirdPrefixRho := htB.trans_le hBρ
    by_contra hn
    have hkLe : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    have hprod := mul_le_mul_of_nonneg_right hkLe ht.le
    norm_num [thirdPrefixRho] at hρ
    linarith
  let U := min B (theta / (k + 2))
  have htU : t < U := lt_min htB ((lt_div_iff₀ hK).mpr (by linarith))
  refine ⟨t, ht, ?_⟩
  intro epsilon hε hw C hC D0
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hsRate : 0 < (8 * s - (5 - 7 / 32)) * Real.log 2 :=
    mul_pos (by linarith) hlog2
  obtain ⟨M, hM⟩ := exists_nat_gt ((8 * Real.log 8 + 5 * Real.log C) /
    ((8 * s - (5 - 7 / 32)) * Real.log 2))
  obtain ⟨D, hD, j, hj, hjLo, hjHi⟩ := integer_lengths ht htU k (max D0 M)
  have hDN : 0 < D := by omega
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hDN
  have hlimit {r : ℝ} (h : U ≤ r) : (j : ℝ) + k < D * r :=
    hjHi.trans_le (mul_le_mul_of_nonneg_left h hDR.le)
  have hBound : U ≤ B := min_le_left _ _
  have hPower : (D : ℝ) * s < (j : ℝ) * k := calc
    _ < D * ((k : ℝ) * t) := mul_lt_mul_of_pos_left hks hDR
    _ = (D * t) * k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hjLo (Nat.cast_nonneg _)
  have hCube := (lt_div_iff₀ hK).mp
    (show (j : ℝ) + k < (D : ℝ) * theta / (k + 2) by
      rw [mul_div_assoc]
      exact hlimit (min_le_right _ _))
  obtain ⟨q, hq, hlarge, hvalue⟩ := clustered_target k j D hkEven hkThree hj hDN hε
    ((mul_lt_mul_of_pos_left hw hDR).trans_le hjLo) hPower
    (by linarith) (hlimit (hBound.trans (min_le_left _ _)))
    (hlimit (hBound.trans (min_le_right _ _))) hstop (hlimit (hBound.trans hBρ)) hCube
  refine ⟨D, by omega, q, hq, hvalue, ?_⟩
  have hN : 1 < 2 ^ D := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hDN.ne'
  have hMD : (M : ℝ) < D := by exact_mod_cast (show M < D by omega)
  have hGap := (div_lt_iff₀ hsRate).mp (hM.trans hMD)
  apply excludes_medium hC hN hlarge
  push_cast
  rw [Real.log_pow]
  nlinarith

end

end ImbalancedChen.P5Z.ActualCompactFallback
