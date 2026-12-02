import ImbalancedChen.P2EnhancedSingletonCrossingCount

/-!
The long-modulus error on a crossing family of the original singleton
atoms. The prime count, uncut centre and classical short error are
charged on the same carrier with the same signed rough coefficient.
-/

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset Filter P2EnhancedSingletonSignedAP Wu2008DoubleSieve
open P2EnhancedTwentyOneSameQWeighted P2EnhancedNativeLowerResidualFactor
open P5Z.OriginalOrdinaryBetaRegroup
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical Topology

private theorem short_crossing_budget (C : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℝ) ≤
      eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) := by
  have hloglimit : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, hloglimit.eventually
    (eventually_ge_atTop (2 * C / (eps * twinPrimeConstant)))] with N hN hlogbound
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hconst := twinPrimeConstant_pos
  have hnum : C ≤ eps * (twinPrimeConstant * Real.log (N : ℝ)) / 2 := by
    have h := (div_le_iff₀ (mul_pos heps hconst)).mp hlogbound
    linarith
  rw [Real.rpow_ofNat]
  calc
    _ ≤ (eps * (twinPrimeConstant * Real.log (N : ℝ)) / 2) * (N : ℝ) /
        Real.log (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg _)) (by positivity)
    _ = eps * ((N : ℝ) / (2 * Real.log (N : ℝ)) * twinPrimeConstant / Real.log (N : ℝ)) := by
      field_simp [hlog.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul (box_trueLi_lower hN) (twinPrimeConstant_le_singularSeries N) hconst.le
        ((by positivity : 0 ≤ (N : ℝ) / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN))) hlog.le) heps.le

/-- The natural decreasing prime word of an original squarefree rough divisor. -/
def singletonRoughSlots (d r : ℕ) (i : Fin r) : ℕ := d.primeFactorsList.reverse.getD i.val 0

private theorem singletonRoughSlots_spec {d r : ℕ} (hsf : Squarefree d)
    (hr : d.primeFactors.card = r) :
    (∀ i, (singletonRoughSlots d r i).Prime) ∧ StrictAnti (singletonRoughSlots d r) ∧
      (∏ i, singletonRoughSlots d r i) = d := by
  let L := d.primeFactorsList.reverse
  have hlen : L.length = r := by
    rw [← hr, show L.length = d.primeFactorsList.length from List.length_reverse]
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hsf.nodup_primeFactorsList]
  have helem (i : Fin r) : singletonRoughSlots d r i = L[i.val]'(by omega) := by
    apply List.getD_eq_getElem
  have hprime (i : Fin r) : (singletonRoughSlots d r i).Prime := by
    rw [helem]
    exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp (List.getElem_mem _))
  have hsort : L.Pairwise (· > ·) :=
    ((Nat.primeFactorsList_sorted d).reverse.pairwise.sortedGE.sortedGT_of_nodup
      (List.nodup_reverse.mpr hsf.nodup_primeFactorsList)).pairwise
  refine ⟨hprime, fun i j hij => ?_, ?_⟩
  · rw [helem, helem]
    exact (List.pairwise_iff_getElem.mp hsort) i j (by omega) (by omega) hij
  · rw [← List.prod_ofFn]
    have hlist : List.ofFn (singletonRoughSlots d r) = L := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using hlen.symm
      · intro i hi hi'
        rw [List.getElem_ofFn, helem]
    rw [hlist, List.prod_reverse]
    exact Nat.prod_primeFactorsList hsf.ne_zero

/-- Each fixed window and rank uses the same full grouped short error
as the masked estimate for its crossing rows. -/
private theorem exists_singleton_actual_crossing_long_abs_le_with_short {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (hgate : ∀ i, 2 ≤ s₀ * (1 - 1 / t i))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, ∀ i : Fin 3,
      ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
        ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
        ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ)
          (R : Finset (SingletonAtom ι)),
        let B := fun j => ∏ u, b j u
        let Q := (N : ℝ) ^ ell
        let w := (N : ℝ) ^ ρ
        let p := fun (a : SingletonAtom ι) => a.2.2.1
        let d := fun (a : SingletonAtom ι) => a.2.2.2
        let coeff := fun (a : SingletonAtom ι) =>
          lowerRoughWeight ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
            (Q / ((B a.1 * p a : ℕ) : ℝ)) (d a)
        Set.InjOn b (E : Set ι) →
        (∀ j ∈ E, |weight j| ≤ 1) →
        (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
        (∀ j ∈ E, w ≤ cutoff Q (B j) s₀) →
        (∀ a ∈ R, a.2.1 = i ∧ a ∈ singletonAtoms N cap Q s₀ t E B ∧
          (d a).primeFactors.card = r ∧ coeff a ≠ 0) →
        ∀ assign : SingletonAtom ι → Grid k r n,
        (∀ a ∈ R, actualPrimeTupleLog N (primeSlots (b a.1) (p a) (singletonRoughSlots (d a) r)) ∈
          logPrimeMeshCell 0 1 n (assign a)) →
        (|∑ a ∈ R.filter (fun a => assign a ∉ innerCells k r n ρ ell s₀ (t i)),
          weight a.1 * coeff a * singletonCellSmallTest N cap (panModulusCutoff N D)
            (d a).primeFactors.card Q w (fullModulus B a)| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ))) ∧
        (|∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter
            (fun m => m ≤ panModulusCutoff N D),
          groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N| ≤
          (eps / 3) * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ))) := by
  obtain ⟨D, hD, C, _, hShort⟩ := short_native_rough_rows_log_saving_with_grouped (ι := ι) (rank := k)
    (W := 1) (U := 3) hρ (by norm_num) (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro r i
  have hThird : 0 < eps / 3 := by positivity
  obtain ⟨n₁, N₁, hN₁, hCount⟩ := exists_singleton_crossing_signed_count_abs_le
    (k := k) (r := r) hρ hρ₁ ell s₀ (t i) hell hs (ht i) (hgate i) _ hThird
  obtain ⟨n₂, N₂, _, hCentre⟩ := exists_singleton_crossing_uncut_centre_le
    (k := k) (r := r) hρ hρ₁ ell s₀ (t i) hell.le hs (ht i) (hgate i) _ hThird
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hShort.and (short_crossing_budget C hThird))
  refine ⟨max n₁ n₂, max N₁ (max N₂ N₃), hN₁.trans (le_max_left _ _), ?_⟩
  intro n hn N hN hEven cap hcap E b weight R B Q w p d coeff hbInj hw hb hcut hR assign hmesh
  have hN₁' := (le_max_left N₁ (max N₂ N₃)).trans hN
  have hN₂' := (le_max_left N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hN)
  have hN₃' := (le_max_right N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hN)
  let S := R.filter (fun a => assign a ∉ innerCells k r n ρ ell s₀ (t i))
  let q := fun (a : SingletonAtom ι) => singletonRoughSlots (d a) r
  let A := fun (a : SingletonAtom ι) => weight a.1 * coeff a
  let P := fun a => singletonCellSignedCount N cap (d a).primeFactors.card Q w (fullModulus B a)
  let V := fun a => (logarithmicIntegral N / Nat.totient (fullModulus B a)) *
    singletonCellSmallDensity N cap (d a).primeFactors.card w (Q / (fullModulus B a : ℝ))
  let L := fun a => singletonCellSmallTest N cap (panModulusCutoff N D)
    (d a).primeFactors.card Q w (fullModulus B a)
  let H := logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)
  have hparent (a : SingletonAtom ι) (ha : a ∈ R) : a.1 ∈ E :=
    (mem_sigma.mp (hR a ha).2.1).1
  have hpwin (a : SingletonAtom ι) (ha : a ∈ R) : p a ∈
      primeWindow (B a.1 * N) (cutoff Q (B a.1) s₀) (cutoff Q (B a.1) (t i)) := by
    have h := (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp (hR a ha).2.1).2).2).1
    simpa only [(hR a ha).1] using h
  have hqdata (a : SingletonAtom ι) (ha : a ∈ R) :
      (∀ u, (q a u).Prime) ∧ StrictAnti (q a) ∧ (∏ u, q a u) = d a := by
    obtain ⟨hmem, _⟩ := lowerWeight_active (hR a ha).2.2.2
    have hdiv := (Nat.mem_divisors.mp hmem).1
    have hsq := roughProduct_squarefree ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
    exact singletonRoughSlots_spec (hsq.squarefree_of_dvd hdiv) (hR a ha).2.2.1
  have hinj : Set.InjOn (fun a : SingletonAtom ι => primeSlots (b a.1) (p a) (q a)) R := by
    intro a ha a' ha' h
    have hB : b a.1 = b a'.1 := funext fun u => by
      simpa only [primeSlots_old] using congrFun h (oldSlot (r := r) u)
    have hj := hbInj (hparent a ha) (hparent a' ha') hB
    have hi : a.2.1 = a'.2.1 := (hR a ha).1.trans (hR a' ha').1.symm
    have hp : p a = p a' := by simpa only [primeSlots_inserted] using congrFun h (insertedSlot k r)
    have hq : q a = q a' := funext fun u => by
      simpa only [primeSlots_rough] using congrFun h (roughSlot k u)
    have hd : d a = d a' := by rw [← (hqdata a ha).2.2, ← (hqdata a' ha').2.2, hq]
    exact Sigma.ext hj (heq_of_eq (Sigma.ext hi (heq_of_eq (Sigma.ext hp (heq_of_eq hd)))))
  have hab (a : SingletonAtom ι) (ha : a ∈ R) := hb _ (hparent a ha)
  have haw (a : SingletonAtom ι) (ha : a ∈ R) := hw _ (hparent a ha)
  have hap (a : SingletonAtom ι) (ha : a ∈ R) := (mem_primeWindow.mp (hpwin a ha)).1
  have haq (a : SingletonAtom ι) (ha : a ∈ R) := (hqdata a ha).1
  have ha (a : SingletonAtom ι) (ha : a ∈ R) :
      w ≤ cutoff Q (B a.1) s₀ ∧
        p a ∈ primeWindow (B a.1 * N) (cutoff Q (B a.1) s₀) (cutoff Q (B a.1) (t i)) ∧
        StrictAnti (q a) ∧ lowerRoughWeight ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
          (Q / ((B a.1 * p a : ℕ) : ℝ)) (∏ u, q a u) ≠ 0 := by
    rw [(hqdata a ha).2.2]
    exact ⟨hcut _ (hparent a ha), hpwin a ha, (hqdata a ha).2.1, (hR a ha).2.2.2⟩
  have hP := hCount n ((le_max_left _ _).trans hn) N hN₁' hEven cap hcap R
    (fun a => b a.1) p q assign (fun a => weight a.1) hinj haw hab hap haq ha hmesh
  have hV := hCentre n ((le_max_right _ _).trans hn) N hN₂' hEven cap hcap R
    (fun a => b a.1) p q assign (fun a => weight a.1) hinj haw hab hap haq ha hmesh
  have hrewrite (a : SingletonAtom ι) (ha : a ∈ S) : (∏ u, q a u) = d a :=
    (hqdata a (mem_filter.mp ha).1).2.2
  have hpmt : |∑ a ∈ S, A a * P a| ≤ (eps / 3) * H := by
    refine (Eq.trans ?_ rfl).le.trans hP
    apply congrArg abs
    apply sum_congr rfl
    intro a ha
    dsimp only [A, P, fullModulus, coeff, B, p, d, Q, w]
    rw [hrewrite a ha]
  have hvmt : |∑ a ∈ S, A a * V a| ≤ (eps / 3) * H := by
    refine (Eq.trans ?_ rfl).le.trans hV
    apply congrArg abs
    apply sum_congr rfl
    intro a ha
    dsimp only [A, V, fullModulus, coeff, B, p, d, Q, w]
    rw [hrewrite a ha]
    ring
  have hBpos (j : ι) (hj : j ∈ E) : 0 < B j := prod_pos fun u _ => (hb j hj u).1.pos
  have hB (j : ι) (hj : j ∈ E) : RoughPrimeSupportedAt w (B j) := by
    refine ⟨(hBpos j hj).ne', ?_⟩
    intro a ha'
    obtain ⟨hap', had, _⟩ := Nat.mem_primeFactors.mp ha'
    obtain ⟨u, _, hu⟩ := (hap'.prime.dvd_finsetProd_iff _).mp had
    have he := (Nat.prime_dvd_prime_iff_eq hap' (hb j hj u).1).mp hu
    exact he.symm ▸ (hb j hj u).2.2
  have hcop (j : ι) (hj : j ∈ E) : (B j).Coprime N := Nat.coprime_prod_left_iff.mpr
    (fun u _ => (hb j hj u).1.coprime_iff_not_dvd.mpr (hb j hj u).2.1)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ : Q ≤ (N : ℝ) := by
    simpa only [Q, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal hell.le
  have hr (a : SingletonAtom ι) (ha : a ∈ S) := hR a (mem_filter.mp ha).1
  have hS (a : SingletonAtom ι) (ha : a ∈ S) :
      a ∈ singletonAtoms N cap Q s₀ t E B ∧
        a.2.2.2 ∈ roughSupport ((B a.1 * a.2.2.1) * N) cap w (cutoff Q (B a.1) s₀) :=
    ⟨(hr a ha).2.1, (lowerWeight_active (hr a ha).2.2.2).1⟩
  have hshort := (hN₃ N hN₃').1 cap Q s₀ t E B weight b S hQ hbInj (fun _ _ => rfl)
    (fun j hj u => (hb j hj u).1) hcop (fun j hj u => (hb j hj u).2.2) hB hcut hw hS
  have hsmt : |∑ a ∈ S, A a * (P a - V a - L a)| ≤ (eps / 3) * H :=
    hshort.1.trans (hN₃ N hN₃').2
  have heq : (∑ a ∈ S, A a * L a) =
      (∑ a ∈ S, A a * P a) - (∑ a ∈ S, A a * V a) - (∑ a ∈ S, A a * (P a - V a - L a)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  refine ⟨?_, hshort.2.trans (hN₃ N hN₃').2⟩
  change |∑ a ∈ S, A a * L a| ≤ eps * H
  rw [heq]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hpmt hvmt)) hsmt) |>.trans_eq ?_
  ring

/-- One common Pan cutoff pays the short part uniformly in the residual
rank and window. The other two bounds are applied on the selected
native rows using their original marked slots. -/
theorem exists_singleton_actual_crossing_long_abs_le {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (hgate : ∀ i, 2 ≤ s₀ * (1 - 1 / t i))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, ∀ i : Fin 3,
      ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
        ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
        ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ)
          (R : Finset (SingletonAtom ι)),
        let B := fun j => ∏ u, b j u
        let Q := (N : ℝ) ^ ell
        let w := (N : ℝ) ^ ρ
        let p := fun (a : SingletonAtom ι) => a.2.2.1
        let d := fun (a : SingletonAtom ι) => a.2.2.2
        let coeff := fun (a : SingletonAtom ι) =>
          lowerRoughWeight ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
            (Q / ((B a.1 * p a : ℕ) : ℝ)) (d a)
        Set.InjOn b (E : Set ι) →
        (∀ j ∈ E, |weight j| ≤ 1) →
        (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
        (∀ j ∈ E, w ≤ cutoff Q (B j) s₀) →
        (∀ a ∈ R, a.2.1 = i ∧ a ∈ singletonAtoms N cap Q s₀ t E B ∧
          (d a).primeFactors.card = r ∧ coeff a ≠ 0) →
        ∀ assign : SingletonAtom ι → Grid k r n,
        (∀ a ∈ R, actualPrimeTupleLog N (primeSlots (b a.1) (p a) (singletonRoughSlots (d a) r)) ∈
          logPrimeMeshCell 0 1 n (assign a)) →
        |∑ a ∈ R.filter (fun a => assign a ∉ innerCells k r n ρ ell s₀ (t i)),
          weight a.1 * coeff a * singletonCellSmallTest N cap (panModulusCutoff N D)
            (d a).primeFactors.card Q w (fullModulus B a)| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) := by
  obtain ⟨D, hD, h⟩ := exists_singleton_actual_crossing_long_abs_le_with_short
    (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs t ht hgate eps heps
  refine ⟨D, hD, fun r i => ?_⟩
  obtain ⟨n₀, N₀, hN₀, h⟩ := h r i
  refine ⟨n₀, N₀, hN₀, ?_⟩
  intro n hn N hN hEven cap hcap E b weight R B Q w p d coeff hinj hw hb hcut hR assign hmesh
  exact (h n hn N hN hEven cap hcap E b weight R hinj hw hb hcut hR assign hmesh).1

/-- The original lower Rosser rough weight at a marked singleton
row's moving residual level. -/
def singletonRoughAtomWeight {ι : Type} (N cap : ℕ) (Q s₀ w : ℝ) (B : ι → ℕ)
    (a : SingletonAtom ι) : ℝ :=
  lowerRoughWeight ((B a.1 * a.2.2.1) * N) cap w (cutoff Q (B a.1) s₀)
    (Q / ((B a.1 * a.2.2.1 : ℕ) : ℝ)) a.2.2.2

/-- The nonzero rough states of the original, cutoff-separated long sum. -/
def singletonRoughAtoms {ι : Type} (N cap : ℕ) (Q s₀ w : ℝ) (t : Fin 3 → ℝ)
    (E : Finset ι) (B : ι → ℕ) : Finset (SingletonAtom ι) :=
  E.sigma fun j => (univ : Finset (Fin 3)).sigma fun i =>
    (primeWindow (B j * N) (cutoff Q (B j) s₀) (cutoff Q (B j) (t i))).sigma fun p =>
      (roughSupport ((B j * p) * N) cap w (cutoff Q (B j) s₀)).filter fun d =>
        singletonRoughAtomWeight N cap Q s₀ w B ⟨j, i, p, d⟩ ≠ 0

/-- One term of the original long sum on the active rough states. -/
def singletonRoughLongValue {ι : Type} (N cap X : ℕ) (Q s₀ w : ℝ) (B : ι → ℕ)
    (weight : ι → ℝ) (a : SingletonAtom ι) : ℝ :=
  weight a.1 * singletonRoughAtomWeight N cap Q s₀ w B a *
    singletonCellSmallTest N cap X a.2.2.2.primeFactors.card Q w (fullModulus B a)

/-- Exact regrouping of the already proved rough/small disintegration.
Only rough rows with zero weight are omitted. -/
theorem long_remainder_eq_sum_roughAtoms {ι : Type} (N cap X : ℕ) (Q s₀ w : ℝ)
    (t : Fin 3 → ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ)
    (hB : ∀ j ∈ E, RoughPrimeSupportedAt w (B j)) (hw : ∀ j ∈ E, w ≤ cutoff Q (B j) s₀) :
    (∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => X < m),
      groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N) =
      ∑ a ∈ singletonRoughAtoms N cap Q s₀ w t E B, singletonRoughLongValue N cap X Q s₀ w B weight a := by
  rw [long_remainder_eq_rough_small N cap X Q s₀ w t E B weight hB hw]
  simp only [singletonRoughAtoms, sum_sigma, singletonSplitTest, mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : singletonRoughAtomWeight N cap Q s₀ w B ⟨j, i, p, d⟩ ≠ 0
  · rw [if_pos hd]
    simp only [singletonRoughLongValue, singletonRoughAtomWeight, singletonCellSmallTest, fullModulus,
      mul_assoc, ← mul_sum]
  · simp only [if_neg hd, not_not] at hd ⊢
    simp only [singletonRoughAtomWeight] at hd
    simp only [hd, zero_mul, mul_zero, sum_const_zero]

/-- The same cutoff pays the full grouped short error and splits the
long error into whole cells and an arbitrarily small crossing sum. -/
theorem exists_singleton_grouped_short_and_long_cells {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (hgate : ∀ i, 2 ≤ s₀ * (1 - 1 / t i))
    (eps : ℝ) (heps : 0 < eps) :
    let J := Fin 3 × Fin (⌊1 / ρ⌋₊ + 1)
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ),
      let B := fun j => ∏ u, b j u
      let Q := (N : ℝ) ^ ell
      let w := (N : ℝ) ^ ρ
      let X := panModulusCutoff N D
      let R := fun u : J => (singletonRoughAtoms N cap Q s₀ w t E B).filter
        (fun a => a.2.1 = u.1 ∧ a.2.2.2.primeFactors.card = u.2.val)
      let F := singletonRoughLongValue N cap X Q s₀ w B weight
      Set.InjOn b (E : Set ι) →
      (∀ j ∈ E, |weight j| ≤ 1) →
      (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
      (∀ j ∈ E, w ≤ cutoff Q (B j) s₀) →
      (∃ assign : (u : J) → SingletonAtom ι → Grid k u.2.val n,
        (∀ u a, a ∈ R u → actualPrimeTupleLog N
          (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 u.2.val)) ∈
            logPrimeMeshCell 0 1 n (assign u a)) ∧
        let inner := fun u : J => innerCells k u.2.val n ρ ell s₀ (t u.1)
        let cross := ∑ u : J, ∑ a ∈ (R u).filter (fun a => assign u a ∉ inner u), F a
        (∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => X < m),
          groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N) =
          (∑ u : J, ∑ g ∈ inner u, ∑ a ∈ (R u).filter (fun a => assign u a = g), F a) + cross ∧
        |cross| ≤ eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ))) ∧
      (|∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => m ≤ X),
        groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N| ≤
        eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ))) := by
  let J := Fin 3 × Fin (⌊1 / ρ⌋₊ + 1)
  change ∃ D : ℝ, _
  let loss := eps / (Fintype.card J : ℝ)
  have hJ : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨⟨0, 0⟩⟩
  have hloss : 0 < loss := div_pos heps (Nat.cast_pos.mpr hJ)
  obtain ⟨D, hD, hFixed⟩ := exists_singleton_actual_crossing_long_abs_le_with_short
    (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs t ht hgate loss hloss
  have hper (u : J) := hFixed u.2.val u.1
  choose nᵤ Nᵤ hNu hper using hper
  let n₁ := (univ : Finset J).sup nᵤ
  let N₁ := max 4 ((univ : Finset J).sup Nᵤ)
  refine ⟨D, hD, n₁, N₁, le_max_left _ _, ?_⟩
  intro n hn N hN hEven cap hcap E b weight B Q w X R F hinj hw hb hcut
  have hn' (u : J) : nᵤ u ≤ n := (le_sup (f := nᵤ) (mem_univ u)).trans hn
  have hN' (u : J) : Nᵤ u ≤ N := (le_sup (f := Nᵤ) (mem_univ u)).trans
    ((le_max_right _ _).trans hN)
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNpos : 1 < N := by omega
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hNpos.le
  have hQ : Q ≤ (N : ℝ) := by
    simpa only [Q, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal hell.le
  have hB (j : ι) (hj : j ∈ E) : RoughPrimeSupportedAt w (B j) := by
    refine ⟨(prod_pos fun v _ => (hb j hj v).1.pos).ne', ?_⟩
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨v, _, hv⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hpp (hb j hj v).1).mp hv).symm ▸ (hb j hj v).2.2
  have hCoprime (j : ι) (hj : j ∈ E) : (B j).Coprime N := Nat.coprime_prod_left_iff.mpr
    (fun v _ => (hb j hj v).1.coprime_iff_not_dvd.mpr (hb j hj v).2.1)
  let A := singletonRoughAtoms N cap Q s₀ w t E B
  let m := fullModulus B
  let W := singletonRoughAtomWeight N cap Q s₀ w B
  let d := fun (a : SingletonAtom ι) => a.2.2.2
  let p := fun (a : SingletonAtom ι) => a.2.2.1
  let inner := fun u : J => innerCells k u.2.val n ρ ell s₀ (t u.1)
  have hA (a : SingletonAtom ι) (ha : a ∈ A) :
      a.1 ∈ E ∧ p a ∈ primeWindow (B a.1 * N) (cutoff Q (B a.1) s₀) (cutoff Q (B a.1) (t a.2.1)) ∧
      d a ∈ roughSupport ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀) ∧ W a ≠ 0 := by
    obtain ⟨hj, ha⟩ := mem_sigma.mp ha
    obtain ⟨_, ha⟩ := mem_sigma.mp ha
    obtain ⟨hp, hd⟩ := mem_sigma.mp ha
    exact ⟨hj, hp, (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  have hAtoms (a : SingletonAtom ι) (ha : a ∈ A) : a ∈ singletonAtoms N cap Q s₀ t E B :=
    active_rough_mem_singletonAtoms (hA a ha).1 (hA a ha).2.1 (hcut _ (hA a ha).1)
      (hA a ha).2.2.1 (hA a ha).2.2.2
  have hRank (a : SingletonAtom ι) (ha : a ∈ A) : (d a).primeFactors.card ≤ ⌊1 / ρ⌋₊ := by
    obtain ⟨hm0, hmQ, _⟩ := activeAtom_modulus (hAtoms a ha) (fun j hj => Nat.pos_of_ne_zero (hB j hj).1) hCoprime
    have hmN : m a ≤ N := by exact_mod_cast hmQ.le.trans hQ
    have hds : (d a).primeFactors ⊆ (m a).primeFactors.filter (fun p : ℕ => w ≤ p) := by
      intro p hp
      exact mem_filter.mpr ⟨Nat.primeFactors_mono (dvd_mul_left _ _) hm0.ne' hp,
        (roughSupport_rough (hA a ha).2.2.1).2 p hp⟩
    exact (card_le_card hds).trans (largePrimeDivisors_card_le hNpos hm0 hmN hρ)
  let index := fun a : SingletonAtom ι =>
    if ha : a ∈ A then (⟨a.2.1, ⟨(d a).primeFactors.card, Nat.lt_succ_of_le (hRank a ha)⟩⟩ : J) else ⟨0, 0⟩
  have hindex (a : SingletonAtom ι) (ha : a ∈ A) (u : J) :
      index a = u ↔ a.2.1 = u.1 ∧ (d a).primeFactors.card = u.2.val := by
    rcases u with ⟨i, j⟩
    simp only [index, dif_pos ha, Prod.mk.injEq, Fin.ext_iff]
  have hsum : (∑ a ∈ A, F a) = ∑ u : J, ∑ a ∈ R u, F a := by
    rw [← sum_fiberwise_of_maps_to (s := A) (t := univ) (g := index) (fun a _ => mem_univ (index a)) F]
    apply sum_congr rfl
    intro u _
    have heq : A.filter (fun a => index a = u) = R u := by
      ext a
      change (a ∈ A.filter (fun a => index a = u)) ↔
        a ∈ A.filter (fun a => a.2.1 = u.1 ∧ (d a).primeFactors.card = u.2.val)
      simp only [mem_filter]
      exact and_congr_right fun ha => hindex a ha u
    rw [heq]
  have hR (u : J) (a : SingletonAtom ι) (ha : a ∈ R u) :
      a.2.1 = u.1 ∧ a ∈ A ∧ (d a).primeFactors.card = u.2.val := by
    obtain ⟨ha, hi, hr⟩ := mem_filter.mp ha
    exact ⟨hi, ha, hr⟩
  have hq (u : J) (a : SingletonAtom ι) (ha : a ∈ R u) :
      (∀ i, (singletonRoughSlots (d a) u.2.val i).Prime) ∧ StrictAnti (singletonRoughSlots (d a) u.2.val) ∧
      (∏ i, singletonRoughSlots (d a) u.2.val i) = d a := by
    have hdiv := (Nat.mem_divisors.mp (hA a (hR u a ha).2.1).2.2.1).1
    have hsq := roughProduct_squarefree ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
    exact singletonRoughSlots_spec (hsq.squarefree_of_dvd hdiv) (hR u a ha).2.2
  have hcells (u : J) : ∃ assign : SingletonAtom ι → Grid k u.2.val n,
      (∀ a ∈ R u, actualPrimeTupleLog N (primeSlots (b a.1) (p a) (singletonRoughSlots (d a) u.2.val)) ∈
        logPrimeMeshCell 0 1 n (assign a)) ∧
      (∑ a ∈ R u, F a) = (∑ g ∈ inner u, ∑ a ∈ (R u).filter (fun a => assign a = g), F a) +
        ∑ a ∈ (R u).filter (fun a => assign a ∉ inner u), F a := by
    let q := fun a => singletonRoughSlots (d a) u.2.val
    have hwin (a : SingletonAtom ι) (ha : a ∈ R u) :
        p a ∈ primeWindow (B a.1 * N) (cutoff Q (B a.1) s₀) (cutoff Q (B a.1) (t u.1)) := by
      simpa only [(hR u a ha).1] using (hA a (hR u a ha).2.1).2.1
    have haa (a : SingletonAtom ι) (ha : a ∈ R u) :
        p a ∈ primeWindow (B a.1 * N) (cutoff Q (B a.1) s₀) (cutoff Q (B a.1) (t u.1)) ∧
        StrictAnti (q a) ∧ lowerRoughWeight ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
          (Q / ((B a.1 * p a : ℕ) : ℝ)) (∏ i, q a i) ≠ 0 := by
      rw [(hq u a ha).2.2]
      exact ⟨hwin a ha, (hq u a ha).2.1, (hA a (hR u a ha).2.1).2.2.2⟩
    obtain ⟨assign, hmesh, _, hsplit⟩ := signed_rows_inner_plus_crossing (X := X) hNpos (R u)
      (fun a => b a.1) p q (fun a => weight a.1) ρ ell s₀ (t u.1) n hell.le hs (ht u.1)
      (fun a ha i => (hb a.1 (hA a (hR u a ha).2.1).1 i).1.pos)
      (fun a ha => (mem_primeWindow.mp (hwin a ha)).1) (fun a ha => (hq u a ha).1) haa
    refine ⟨assign, hmesh, ?_⟩
    dsimp only at hsplit
    have heq (a : SingletonAtom ι) (ha : a ∈ R u) :
        weight a.1 * (lowerRoughWeight ((B a.1 * p a) * N) cap w (cutoff Q (B a.1) s₀)
          (Q / ((B a.1 * p a : ℕ) : ℝ)) (∏ i, q a i) *
           singletonCellSmallTest N cap X (∏ i, q a i).primeFactors.card Q w ((B a.1 * p a) * ∏ i, q a i)) = F a := by
      rw [(hq u a ha).2.2]
      exact (mul_assoc _ _ _).symm
    rw [sum_congr rfl heq] at hsplit
    refine hsplit.trans ?_
    congr 1
    · exact sum_congr rfl fun g _ => sum_congr rfl fun a ha => heq a (mem_filter.mp ha).1
    · exact sum_congr rfl fun a ha => heq a (mem_filter.mp ha).1
  choose assign hmesh hsplit using hcells
  have hpay (u : J) :=
    hper u n (hn' u) N (hN' u) hEven cap hcap E b weight (R u) hinj hw hb hcut
      (fun a ha => ⟨(hR u a ha).1, hAtoms a (hR u a ha).2.1, (hR u a ha).2.2,
        (hA a (hR u a ha).2.1).2.2.2⟩) (assign u) (hmesh u)
  refine ⟨⟨assign, hmesh, ?_, ?_⟩, ?_⟩
  · rw [long_remainder_eq_sum_roughAtoms N cap X Q s₀ w t E B weight hB hcut, hsum]
    rw [sum_congr rfl (fun u _ => hsplit u), sum_add_distrib]
  · let H := logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)
    let sums := fun u : J => ∑ a ∈ (R u).filter (fun a => assign u a ∉ inner u), F a
    change |∑ u : J, sums u| ≤ eps * H
    have hcross (u : J) : |sums u| ≤ loss * H := (hpay u).1
    calc
      _ ≤ ∑ u : J, |sums u| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : J, loss * H := sum_le_sum fun u _ => hcross u
      _ = eps * H := by
        simp only [sum_const, card_univ, nsmul_eq_mul, loss]
        field_simp [Nat.cast_ne_zero.mpr hJ.ne']
  · have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hNpos)
    have hli : 0 ≤ logarithmicIntegral N :=
      (by positivity : 0 ≤ (N : ℝ) / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN4)
    have hCard : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    have hLoss : loss / 3 ≤ eps := by
      have h := div_le_self heps.le hCard
      change loss ≤ eps at h
      linarith
    exact (hpay (0, 0)).2.trans (mul_le_mul_of_nonneg_right hLoss
      (div_nonneg (mul_nonneg hli (singularSeries_pos N).le) hlog.le))

/-- On all three original windows and all occurring residual ranks, the
literal long grouped error is the whole-cell sum plus a crossing sum
that is arbitrarily small in the main-term normalization. -/
theorem exists_singleton_long_grouped_eq_cells_add_crossing {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 < t i) (hgate : ∀ i, 2 ≤ s₀ * (1 - 1 / t i))
    (eps : ℝ) (heps : 0 < eps) :
    let J := Fin 3 × Fin (⌊1 / ρ⌋₊ + 1)
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ),
      let B := fun j => ∏ u, b j u
      let Q := (N : ℝ) ^ ell
      let w := (N : ℝ) ^ ρ
      let X := panModulusCutoff N D
      let R := fun u : J => (singletonRoughAtoms N cap Q s₀ w t E B).filter
        (fun a => a.2.1 = u.1 ∧ a.2.2.2.primeFactors.card = u.2.val)
      let F := singletonRoughLongValue N cap X Q s₀ w B weight
      Set.InjOn b (E : Set ι) →
      (∀ j ∈ E, |weight j| ≤ 1) →
      (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
      (∀ j ∈ E, w ≤ cutoff Q (B j) s₀) →
      ∃ assign : (u : J) → SingletonAtom ι → Grid k u.2.val n,
        (∀ u a, a ∈ R u → actualPrimeTupleLog N
          (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 u.2.val)) ∈
            logPrimeMeshCell 0 1 n (assign u a)) ∧
        let inner := fun u : J => innerCells k u.2.val n ρ ell s₀ (t u.1)
        let cross := ∑ u : J, ∑ a ∈ (R u).filter (fun a => assign u a ∉ inner u), F a
        (∑ m ∈ ((singletonAtoms N cap Q s₀ t E B).image (fullModulus B)).filter (fun m => X < m),
          groupedCoeff N cap Q s₀ t E B weight m * primeAPError N m N) =
          (∑ u : J, ∑ g ∈ inner u, ∑ a ∈ (R u).filter (fun a => assign u a = g), F a) + cross ∧
        |cross| ≤ eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) := by
  obtain ⟨D, hD, n₀, N₀, hN₀, h⟩ := exists_singleton_grouped_short_and_long_cells
    (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs t ht hgate eps heps
  refine ⟨D, hD, n₀, N₀, hN₀, ?_⟩
  intro n hn N hN hEven cap hcap E b weight B Q w X R F hinj hw hb hcut
  exact (h n hn N hN hEven cap hcap E b weight hinj hw hb hcut).1

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
