import ImbalancedChen.P2EnhancedSingletonTwoFormScale

/-!
The two-condition upper bound controls the full native signed count on
one rough row through the same boundary expansion as its Euler centre.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset Filter
open scoped Classical Topology

/-- The complete signed prime count of a native row has an upper bound
in absolute value. Its total positive boundary mass is controlled by
the exact uncut density and the base Euler product. -/
theorem exists_singletonCellSignedCount_abs_le {ρ ell : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hell : ell < 1) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) → ∀ (rank m : ℕ) (u : ℝ),
        RoughPrimeSupportedAt ((N : ℝ) ^ ρ) m → m.Coprime N →
        (if Even rank then 2 * ρ else ρ) ≤ u → u ≤ 1 →
        (N : ℝ) ^ u = (N : ℝ) ^ ell / (m : ℝ) →
        |singletonCellSignedCount N cap rank ((N : ℝ) ^ ell) ((N : ℝ) ^ ρ) m| ≤
          C * ((N : ℝ) * singularSeries N / Real.log (N : ℝ) ^ 2) *
            (1 / (Nat.totient m : ℝ)) := by
  obtain ⟨A, hA, N₁, hN₁, hsieve⟩ := exists_singletonSiftedPrimeCount_le_euler_scale hell
  obtain ⟨B, hB, N₂, _, hdensity⟩ := exists_singletonCellSmallDensity_normalized_bound hρ
  obtain ⟨E, hE, hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  have hscale : Tendsto (fun N : ℕ => (N : ℝ) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    (hscale.eventually (eventually_ge_atTop (4 : ℝ)))
  refine ⟨A * (2 * (E / ρ) + B), by positivity, max N₁ (max N₂ N₃),
    hN₁.trans (le_max_left _ _), ?_⟩
  intro N hN hEven cap hcap rank m u hm hmN hu hu₁ hRpow
  have h₁ := (le_max_left N₁ (max N₂ N₃)).trans hN
  have h₂ := (le_max_left N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hN)
  have h₃ := (le_max_right N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hN)
  have hN2 := hN₁.trans h₁
  have hNpos : 0 < N := by omega
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hNreal
  have hlog := Real.log_pos hNreal
  have hS := singularSeries_pos N
  let Q := (N : ℝ) ^ ell
  let w := (N : ℝ) ^ ρ
  let R := Q / (m : ℝ)
  let P := actualSmallPrimeFinset N cap w
  let V := actualSmallEulerProduct N cap w
  let D := singletonCellSmallDensity N cap rank w R
  let T := A * ((N : ℝ) / (Nat.totient m : ℝ) / Real.log (N : ℝ))
  change (N : ℝ) ^ u = R at hRpow
  have hmpos := Nat.pos_of_ne_zero hm.1
  have hmreal : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
  have ht : 0 ≤ T := by dsimp [T]; positivity
  have huρ : ρ ≤ u := by split at hu <;> linarith
  have hR : 1 < R := hRpow ▸ Real.one_lt_rpow hNreal (hρ.trans_le huρ)
  have hw0 : 0 < w := Real.rpow_pos_of_pos hN0 _
  have hwR : w ≤ R := hRpow ▸ Real.rpow_le_rpow_of_exponent_le hNreal.le huρ
  have hwN : w ≤ (N : ℝ) := by
    simpa only [w, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal.le hρ₁.le
  have hwlevel : (if Even rank then w ^ 2 else w) ≤ R := by
    rw [← hRpow]
    by_cases hr : Even rank
    · rw [if_pos hr, show w ^ 2 = (N : ℝ) ^ (2 * ρ) by
        change (((N : ℝ) ^ ρ) ^ (2 : ℕ)) = _
        rw [← Real.rpow_mul_natCast hN0.le]
        congr 1
        norm_num [mul_comm]]
      exact Real.rpow_le_rpow_of_exponent_le hNreal.le (by simpa only [if_pos hr] using hu)
    · simpa only [if_neg hr, w] using Real.rpow_le_rpow_of_exponent_le hNreal.le huρ
  have hmQ : (m : ℝ) ≤ Q := by
    have h := (le_div_iff₀ hmreal).mp hR.le
    simpa only [one_mul] using h
  have hbase : singletonSiftedPrimeCount N m P ≤ T * V := by
    have hcop (p : ℕ) (hp : p ∈ P) : p.Coprime m := by
      obtain ⟨_, hprime, _, hsmall⟩ := mem_actualSmallPrimeFinset.mp hp
      exact hprime.coprime_iff_not_dvd.mpr (fun hd =>
        (not_lt_of_ge (hm.2 p (Nat.mem_primeFactors.mpr ⟨hprime, hd, hm.1⟩))) hsmall)
    simpa only [T, mul_assoc] using hsieve N h₁ hEven m cap w hmpos hmQ hwN hcap hcop
  let M := fun q (s : Finset ℕ) => m * (q * s.prod id)
  let F := fun q s => singletonSiftedPrimeCount N (M q s) (P.filter (· < q))
  let W := fun (q : ℕ) (s : Finset ℕ) =>
    actualSmallEulerProduct N cap (q : ℝ) / (Nat.totient (q * s.prod id) : ℝ)
  let S := fun q => singletonRosserBoundaryTerms N cap rank w R q
  have hterm (q : ℕ) (hq : q ∈ P) (s : Finset ℕ) (hs : s ∈ S q) : F q s ≤ T * W q s := by
    have hqw := (mem_actualSmallPrimeFinset.mp hq).2.2.2
    have hcop := (singletonRosserBoundary_coprime hm hmN hq hs).2
    have hMcoprime := (singletonRosserBoundary_coprime hm hmN hq hs).1
    have hMpos : 0 < M q s := Nat.pos_of_ne_zero (fun he => by
      change M q s = 0 at he
      have hn := hMcoprime
      change (M q s).Coprime N at hn
      simp only [he, Nat.coprime_zero_left] at hn
      omega)
    have hMQ : (M q s : ℝ) ≤ Q :=
      (singletonRosserBoundary_modulus_lt hmpos hw0 hwlevel hq hs).le
    have hmask : P.filter (· < q) = actualSmallPrimeFinset N cap (q : ℝ) :=
      actualSmallPrimeFinset_filter_lt N cap w q hqw.le
    rw [hmask] at hcop
    have h := hsieve N h₁ hEven (M q s) cap (q : ℝ) hMpos hMQ
      (hqw.le.trans hwN) (hqw.le.trans hcap) hcop
    change singletonSiftedPrimeCount N (M q s) (P.filter (· < q)) ≤ T * W q s
    rw [hmask]
    refine h.trans_eq ?_
    dsimp [M]
    rw [Nat.totient_mul (singletonRosserBoundary_coprime_factor hm hq hs), Nat.cast_mul]
    simp only [T, W, div_eq_mul_inv, mul_inv_rev]
    ring
  have hF : (∑ q ∈ P, ∑ s ∈ S q, F q s) ≤ T * (∑ q ∈ P, ∑ s ∈ S q, W q s) := by
    simp only [mul_sum]
    exact sum_le_sum fun q hq => sum_le_sum fun s hs => hterm q hq s hs
  have hD := singletonCellSmallDensity_eq_euler_add_boundaries N cap rank w R hEven hcap hR hwR
  change D = V + (if Even rank then -1 else (1 : ℝ)) * (∑ q ∈ P, ∑ s ∈ S q, W q s) at hD
  have hW : (∑ q ∈ P, ∑ s ∈ S q, W q s) ≤ V + |D| := by
    by_cases hr : Even rank
    · rw [if_pos hr] at hD
      linarith only [hD, neg_abs_le D]
    · rw [if_neg hr] at hD
      linarith only [hD, le_abs_self D, (actualSmallEulerProduct_pos N cap w hEven).le]
  have hCount := singletonCellSignedCount_eq_sifted_add_boundaries N cap rank m Q w hm hR hwR
  change singletonCellSignedCount N cap rank Q w m = singletonSiftedPrimeCount N m P +
    (if Even rank then -1 else (1 : ℝ)) * (∑ q ∈ P, ∑ s ∈ S q, F q s) at hCount
  have hFn : 0 ≤ ∑ q ∈ P, ∑ s ∈ S q, F q s :=
    sum_nonneg fun q _ => sum_nonneg fun s _ => Nat.cast_nonneg _
  have habs : |singletonCellSignedCount N cap rank Q w m| ≤ T * (2 * V + |D|) := by
    rw [hCount]
    have hsign : |(if Even rank then -1 else (1 : ℝ))| = 1 := by split <;> simp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hsign, one_mul, abs_of_nonneg hFn, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmass := mul_le_mul_of_nonneg_left hW ht
    linear_combination hbase + hF + hmass
  have hV : V ≤ (E / ρ) * singularSeries N / Real.log (N : ℝ) := by
    have h := hEuler N cap hNpos hEven w (hN₃ N h₃) hcap
    refine h.trans_eq ?_
    change E * singularSeries N / Real.log ((N : ℝ) ^ ρ) = _
    rw [Real.log_rpow hN0]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hd := hdensity N h₂ hEven cap hcap rank u hu hu₁
  rw [hRpow, abs_div, abs_mul, abs_of_pos hlog, abs_of_pos hS] at hd
  have hDb : |D| ≤ B * singularSeries N / Real.log (N : ℝ) :=
    (le_div_iff₀ hlog).mpr ((div_le_iff₀ hS).mp hd)
  refine habs.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hV
    (by norm_num : (0 : ℝ) ≤ 2)) hDb) ht).trans_eq ?_)
  simp only [T, div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

end
end ImbalancedChen.P2EnhancedSingletonSignedAP

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset P2EnhancedSingletonSignedAP Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P2EnhancedNativeLowerResidualFactor
open P5Z.OriginalOrdinaryBetaRegroup (roughSupport_rough)
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

/-- The full signed count on the actual native crossing rows is arbitrarily
small in the main-term normalization, for either sign of each parent weight.
The row carriers, marked prefix, moving level and rough weights agree with
the native crossing centre and short-cutoff theorems. -/
theorem exists_singleton_crossing_signed_count_abs_le {k r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ t : ℝ) (hell : ell < 1)
    (hs : 0 < s₀) (ht : 0 < t) (hgate : 2 ≤ s₀ * (1 - 1 / t))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ {ι : Type} (E : Finset ι) (b : ι → Fin k → ℕ) (p : ι → ℕ) (q : ι → Fin r → ℕ)
      (assign : ι → Grid k r n) (weight : ι → ℝ),
        Set.InjOn (fun j => primeSlots (b j) (p j) (q j)) E →
        (∀ j ∈ E, |weight j| ≤ 1) →
        (∀ j ∈ E, ∀ i, (b j i).Prime ∧ ¬b j i ∣ N ∧ (N : ℝ) ^ ρ ≤ (b j i : ℝ)) →
        (∀ j ∈ E, (p j).Prime) → (∀ j ∈ E, ∀ i, (q j i).Prime) →
        (∀ j ∈ E, let B := ∏ i, b j i
          let Q := (N : ℝ) ^ ell
          let z := cutoff Q B s₀
          (N : ℝ) ^ ρ ≤ z ∧ p j ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti (q j) ∧
            lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ))
              (∏ i, q j i) ≠ 0) →
        (∀ j ∈ E, actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)) ∈
          logPrimeMeshCell 0 1 n (assign j)) →
        |∑ j ∈ E.filter (fun j => assign j ∉ innerCells k r n ρ ell s₀ t),
          let B := ∏ i, b j i
          let d := ∏ i, q j i
          let Q := (N : ℝ) ^ ell
          let z := cutoff Q B s₀
          let m := (B * p j) * d
          weight j * lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ)) d *
            singletonCellSignedCount N cap d.primeFactors.card Q ((N : ℝ) ^ ρ) m| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) := by
  obtain ⟨C, hC, N₁, _, hrow⟩ := exists_singletonCellSignedCount_abs_le hρ hρ₁ hell
  obtain ⟨n₀, N₂, _, hmass⟩ := exists_singleton_crossing_totient_mass_lt
    (k := k) (r := r) hρ hρ₁ ell s₀ t hs ht (eps / (2 * C)) (by positivity)
  refine ⟨n₀, max 4 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro n hn N hN hEven cap hcap ι E b p q assign weight hinj hw hb hp hq ha hmesh
  have hN₄ : 4 ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hN)
  have hN' : 1 < N := by omega
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hN'
  have hlog := Real.log_pos hNreal
  have hS := singularSeries_pos N
  let Q := (N : ℝ) ^ ell
  let w := (N : ℝ) ^ ρ
  let B := fun j => ∏ i, b j i
  let d := fun j => ∏ i, q j i
  let m := fun j => (B j * p j) * d j
  let crossing := E.filter fun j => assign j ∉ innerCells k r n ρ ell s₀ t
  let c := fun j => lowerRoughWeight ((B j * p j) * N) cap w (cutoff Q (B j) s₀)
    (Q / ((B j * p j : ℕ) : ℝ)) (d j)
  let F := fun j => singletonCellSignedCount N cap (d j).primeFactors.card Q w (m j)
  let H := (N : ℝ) * singularSeries N / Real.log (N : ℝ) ^ 2
  have hterm (j : ι) (hj : j ∈ crossing) : |weight j * c j * F j| ≤
      (C * H) * (1 / (Nat.totient (m j) : ℝ)) := by
    have hjE := (mem_filter.mp hj).1
    have hbpos := fun i => (hb j hjE i).1.pos
    have hr := (arithmetic_iff_region hN' (b j) hbpos (p j) (q j)
      (hp j hjE) (hq j hjE) ρ ell s₀ t).mp (ha j hjE).2
    obtain ⟨u, hu, hu₁, he⟩ := actual_residual_exponent hN' hρ hell.le hs hgate (b j) (p j) (q j)
      hbpos (hp j hjE).pos (fun i => (hq j hjE i).pos) (assign j) (hmesh j hjE) hr.2.2 (ha j hjE).1
    have hd := roughSupport_rough (lowerWeight_active (ha j hjE).2.2.2).1
    have hB0 : B j ≠ 0 := Nat.ne_of_gt (prod_pos (fun i _ => hbpos i))
    have hp0 := (hp j hjE).ne_zero
    have hBp0 := mul_ne_zero hB0 hp0
    have hBp : RoughPrimeSupportedAt w (B j * p j) := by
      refine ⟨hBp0, ?_⟩
      intro a ha'
      rw [Nat.primeFactors_mul hB0 hp0, (hp j hjE).primeFactors, mem_union, mem_singleton] at ha'
      rcases ha' with ha' | rfl
      · change a ∈ (∏ i, b j i).primeFactors at ha'
        obtain ⟨hap, had, _⟩ := Nat.mem_primeFactors.mp ha'
        obtain ⟨i, _, hi⟩ := (hap.prime.dvd_finsetProd_iff _).mp had
        have heq := (Nat.prime_dvd_prime_iff_eq hap (hb j hjE i).1).mp hi
        exact heq.symm ▸ (hb j hjE i).2.2
      · exact (ha j hjE).1.trans (mem_primeWindow.mp (ha j hjE).2.1).2.2.1
    have hrough : RoughPrimeSupportedAt w (m j) := by
      refine ⟨mul_ne_zero hBp0 hd.1, ?_⟩
      intro a ha'
      change a ∈ ((B j * p j) * d j).primeFactors at ha'
      rw [Nat.primeFactors_mul hBp0 hd.1, mem_union] at ha'
      exact ha'.elim (hBp.2 a) (hd.2 a)
    have hBc : (B j).Coprime N := Nat.coprime_prod_left_iff.mpr
      (fun i _ => (hb j hjE i).1.coprime_iff_not_dvd.mpr (hb j hjE i).2.1)
    have hpc := hr.1.of_dvd_right (dvd_mul_left N (B j))
    have hdc : (d j).Coprime N := Nat.coprime_prod_left_iff.mpr
      (fun i _ => (hq j hjE i).coprime_iff_not_dvd.mpr (fun hd' =>
        (hr.2.1 i).2 (hd'.trans (dvd_mul_left N (B j * p j)))))
    have hmod : (m j).Coprime N := (hBc.mul_left hpc).mul_left hdc
    have hcard : (d j).primeFactors.card = r := ordered_rough_card (q j) (hq j hjE) (ha j hjE).2.2.1
    have hF : |F j| ≤ (C * H) * (1 / (Nat.totient (m j) : ℝ)) := by
      simpa only [F, hcard] using hrow N hN₁ hEven cap hcap r (m j) u hrough hmod hu hu₁ he
    have hcoef : |weight j * c j| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hw j hjE) (abs_nonneg _) (lowerWeight_boundedOne _ _ _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hcoef).trans hF
  have hmass' : (∑ j ∈ crossing, 1 / (Nat.totient (m j) : ℝ)) ≤ eps / (2 * C) :=
    (hmass n hn N hN₂ cap E b p q assign hinj hb hp hq ha hmesh).le
  have hli := box_trueLi_lower hN₄
  have hH : H / 2 ≤ logarithmicIntegral N * singularSeries N / Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hli (div_nonneg hS.le hlog.le)
    calc
      _ = (N : ℝ) / (2 * Real.log (N : ℝ)) * (singularSeries N / Real.log (N : ℝ)) := by
        simp only [H, div_eq_mul_inv, pow_two, mul_inv_rev]
        ring
      _ ≤ _ := h.trans_eq (by ring)
  change |∑ j ∈ crossing, weight j * c j * F j| ≤ _
  calc
    _ ≤ ∑ j ∈ crossing, |weight j * c j * F j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ crossing, (C * H) * (1 / (Nat.totient (m j) : ℝ)) := sum_le_sum hterm
    _ ≤ eps * (H / 2) := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hmass' (mul_nonneg hC.le (by dsimp [H]; positivity))).trans_eq
        (by field_simp [hC.ne'])
    _ ≤ _ := mul_le_mul_of_nonneg_left hH heps.le

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
