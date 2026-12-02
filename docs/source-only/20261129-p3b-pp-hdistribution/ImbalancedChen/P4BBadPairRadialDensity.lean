import ImbalancedChen.RealHalfProductMassSuppliers
import ImbalancedChen.P4BBadPairLogRadialGeometry

/-!
# Prime-product mass on positive logarithmic and radial rectangles

The two coordinates are the original labels of the prime pair. Both
intervals are strict at the lower endpoint and closed at the upper
endpoint. The rectangle limit uses the same real PNT and weighted prime
reciprocal supplier as the ordered source mass.
-/

namespace ImbalancedChen

noncomputable section

open Filter Topology Asymptotics
open scoped BigOperators

private def logarithmicPrimes (a b : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime

private def radialPrimePrefix (a b c : ℝ) (N : ℕ) : ℝ :=
  (∑ r ∈ logarithmicPrimes a b N, (Nat.primeCounting ⌊c * (N : ℝ) / r⌋₊ : ℝ)) /
    ((N : ℝ) / Real.log (N : ℝ))

private theorem eventually_radialPrefix_term_error
    {a b c ε : ℝ} (hb : b < 1) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r ∈ logarithmicPrimes a b N,
      |(Nat.primeCounting ⌊c * (N : ℝ) / r⌋₊ : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) -
        c * ((1 / (1 - Real.log (r : ℝ) / Real.log (N : ℝ))) / (r : ℝ))| ≤
        ε * (1 / (r : ℝ)) := by
  let g := 1 - b
  have hg : 0 < g := sub_pos.mpr hb
  let d := min (g / 2) (ε * g ^ 2 / (4 * c))
  have hd : 0 < d := lt_min (half_pos hg) (by positivity)
  have hdg : d ≤ g / 2 := min_le_left _ _
  have hde : d ≤ ε * g ^ 2 / (4 * c) := min_le_right _ _
  obtain ⟨f, hf, hcount⟩ := realHalfProduct_primeCounting_asymptotic_real
  have hsmall : ∀ᶠ x : ℝ in atTop, |f x| ≤ d := by
    simpa only [Real.norm_eq_abs, abs_one, mul_one] using hf.bound hd
  obtain ⟨X, hX⟩ := eventually_atTop.mp hsmall
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hXlarge : Tendsto (fun N : ℕ => c * (N : ℝ) ^ g) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 ((tendsto_rpow_atTop hg).comp hnat)
  have hlog := Real.tendsto_log_atTop.comp hnat
  filter_upwards [hXlarge.eventually_ge_atTop X, hlog.eventually_ge_atTop (|Real.log c| / d),
    hnat.eventually_gt_atTop (1 : ℝ)] with N hNX hNlog hN
  intro r hr
  obtain ⟨hrI, hrP⟩ := Finset.mem_filter.mp hr
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans hN
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hrP.pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hrP.pos)
  have hrpow : (r : ℝ) ≤ (N : ℝ) ^ b :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hrI).2).trans (Nat.floor_le (Real.rpow_nonneg hNpos.le _))
  let x := c * (N : ℝ) / r
  have hx : X ≤ x := by
    apply hNX.trans
    apply (le_div_iff₀ hrpos).2
    calc
      (c * (N : ℝ) ^ g) * r ≤ (c * (N : ℝ) ^ g) * (N : ℝ) ^ b :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = c * (N : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hNpos, show g + b = 1 by dsimp [g]; ring, Real.rpow_one]
  have hfx := hX x hx
  let L := Real.log (N : ℝ)
  have hLp : 0 < L := Real.log_pos hN
  let s := 1 - Real.log (r : ℝ) / L
  let e := Real.log c / L
  have hgs : g ≤ s := by
    have hlogR := Real.log_le_log hrpos hrpow
    rw [Real.log_rpow hNpos] at hlogR
    have hdiv := (div_le_iff₀ hLp).2 hlogR
    change 1 - b ≤ 1 - Real.log (r : ℝ) / L
    linarith only [hdiv]
  have hs1 : s ≤ 1 := sub_le_self _ (div_nonneg (Real.log_nonneg hr1) hLp.le)
  have hsp : 0 < s := hg.trans_le hgs
  have he : |e| ≤ d := by
    change |Real.log c / L| ≤ d
    rw [abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
    have hh := (div_le_iff₀ hd).1 hNlog
    exact hh.trans_eq (mul_comm L d)
  have hse : g / 2 ≤ s + e := by linarith only [hgs, hdg, (abs_le.mp he).1]
  have hsep : 0 < s + e := (half_pos hg).trans_le hse
  have hlogx : Real.log x = L * (s + e) := by
    change Real.log (c * (N : ℝ) / r) =
      L * ((1 - Real.log (r : ℝ) / L) + Real.log c / L)
    rw [Real.log_div (mul_pos hc hNpos).ne' hrpos.ne', Real.log_mul hc.ne' hNpos.ne']
    change Real.log c + L - Real.log (r : ℝ) = _
    field_simp [hLp.ne'] ; ring
  have hid :
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / ((N : ℝ) / L) - c * ((1 / s) / (r : ℝ)) =
        (c / (r : ℝ)) * ((f x * s - e) / (s * (s + e))) := by
    rw [hcount x, hlogx]
    have hxdef : x = c * (N : ℝ) / r := rfl
    rw [hxdef]
    field_simp [hNpos.ne', hLp.ne', hrpos.ne', hsp.ne', hsep.ne'] ; ring
  have hnum : |f x * s - e| ≤ 2 * d := by
    calc
      _ ≤ |f x * s| + |e| := abs_sub _ _
      _ = |f x| * s + |e| := by rw [abs_mul, abs_of_pos hsp]
      _ ≤ d * 1 + d := add_le_add (mul_le_mul hfx hs1 hsp.le hd.le) he
      _ = _ := by ring
  have hden : g * (g / 2) ≤ s * (s + e) :=
    mul_le_mul hgs hse (half_pos hg).le hsp.le
  have hsden : 0 < g * (g / 2) := mul_pos hg (half_pos hg)
  have hconstant : 4 * c * d / g ^ 2 ≤ ε := by
    apply (div_le_iff₀ (sq_pos_of_pos hg)).2
    have hde' := (le_div_iff₀ (by positivity : 0 < 4 * c)).1 hde
    nlinarith only [hde']
  change |(Nat.primeCounting ⌊x⌋₊ : ℝ) / ((N : ℝ) / L) -
      c * ((1 / s) / (r : ℝ))| ≤ _
  rw [hid, abs_mul, abs_of_pos (div_pos hc hrpos), abs_div,
    abs_of_pos (mul_pos hsp hsep)]
  calc
    _ ≤ (c / (r : ℝ)) * (2 * d / (g * (g / 2))) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hc.le hrpos.le)
      exact (div_le_div_of_nonneg_right hnum (mul_pos hsp hsep).le).trans
        (div_le_div_of_nonneg_left (by positivity) hsden hden)
    _ = (4 * c * d / g ^ 2) / (r : ℝ) := by
      field_simp [hg.ne', hrpos.ne'] ; ring
    _ ≤ _ := by simpa only [mul_one_div] using div_le_div_of_nonneg_right hconstant hrpos.le

private theorem tendsto_radialPrimePrefix {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hc : 0 < c) :
    Tendsto (radialPrimePrefix a b c) atTop
      (𝓝 (c * ∫ u in a..b, (1 / (1 - u)) / u)) := by
  let f : ℝ → ℝ := fun u => 1 / (1 - u)
  have hf : ContinuousOn f (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun u hu => by linarith [hu.2])
  have hweighted :=
    MathlibNt.SieveTheory.MertensTheorem.tendsto_weightedPrimeReciprocalLogSum ha hab hf
  have hrecip :=
    MathlibNt.SieveTheory.MertensTheorem.tendsto_weightedPrimeReciprocalLogSum ha hab
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a b))
  simp only [← realPrimeReciprocalLogIntervalSum_eq_weightedPrimeReciprocalLogSum] at hweighted hrecip
  let C := |∫ u in a..b, (1 : ℝ) / u| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hbound := hrecip.eventually (gt_mem_nhds
    (lt_of_le_of_lt (le_abs_self (∫ u in a..b, (1 : ℝ) / u)) (lt_add_one _)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / (2 * C) := by positivity
  have hnear := (Metric.tendsto_nhds.mp (hweighted.const_mul c)) (ε / 2) (half_pos hε)
  filter_upwards [eventually_radialPrefix_term_error (a := a) hb hc hδ, hbound, hnear]
    with N hterms hRec hW
  let W := c * realPrimeReciprocalLogIntervalSum f N a b
  have hclose : |radialPrimePrefix a b c N - W| < ε / 2 := by
    have hdiff : |radialPrimePrefix a b c N - W| ≤
        (ε / (2 * C)) * realPrimeReciprocalLogIntervalSum (fun _ => 1) N a b := by
      simp only [radialPrimePrefix, W, realPrimeReciprocalLogIntervalSum, logarithmicPrimes,
        Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, f]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterms)
    calc
      _ ≤ _ := hdiff
      _ < ε / (2 * C) * C := mul_lt_mul_of_pos_left hRec hδ
      _ = _ := by field_simp [hC.ne']
  rw [Real.dist_eq] at hW ⊢
  change |W - c * ∫ u in a..b, f u / u| < ε / 2 at hW
  have hadd := abs_add_le (radialPrimePrefix a b c N - W)
    (W - c * ∫ u in a..b, f u / u)
  dsimp only [f] at hW hadd
  have heq : radialPrimePrefix a b c N - W + (W - c * ∫ u in a..b, (1 / (1 - u)) / u) =
      radialPrimePrefix a b c N - c * ∫ u in a..b, (1 / (1 - u)) / u := by ring
  rw [heq] at hadd
  linarith only [hadd, hclose, hW]

/-- The literal prime pairs on a rectangle in the original log and radial coordinates. -/
def primeProductRadialRectangle (a b η c : ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  ((logarithmicPrimes a b N).sigma fun r =>
      (Nat.primesLE ⌊c * (N : ℝ) / r⌋₊) \ (Nat.primesLE ⌊η * (N : ℝ) / r⌋₊)).map
    ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩

theorem mem_primeProductRadialRectangle
    {a b η c : ℝ} {N r q : ℕ} (hN : 1 < N) (hη : 0 ≤ η) (hc : 0 ≤ c) :
    (r, q) ∈ primeProductRadialRectangle a b η c N ↔
      r.Prime ∧ q.Prime ∧
        a < Real.log (r : ℝ) / Real.log (N : ℝ) ∧
        Real.log (r : ℝ) / Real.log (N : ℝ) ≤ b ∧
        η < ((r * q : ℕ) : ℝ) / (N : ℝ) ∧ ((r * q : ℕ) : ℝ) / (N : ℝ) ≤ c := by
  have hrp (hr : r.Prime) : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hleft (hr : r.Prime) : (N : ℝ) ^ a < (r : ℝ) ↔
      a < Real.log (r : ℝ) / Real.log (N : ℝ) := by
    rw [lt_div_iff₀ hL, ← Real.log_rpow hNp, Real.log_lt_log_iff (Real.rpow_pos_of_pos hNp _) (hrp hr)]
  have hright (hr : r.Prime) : (r : ℝ) ≤ (N : ℝ) ^ b ↔
      Real.log (r : ℝ) / Real.log (N : ℝ) ≤ b := by
    rw [div_le_iff₀ hL, ← Real.log_rpow hNp, Real.log_le_log_iff (hrp hr) (Real.rpow_pos_of_pos hNp _)]
  have hmem :
      (r, q) ∈ primeProductRadialRectangle a b η c N ↔
      r ∈ logarithmicPrimes a b N ∧ q ≤ ⌊c * (N : ℝ) / r⌋₊ ∧
        q.Prime ∧ ¬ q ≤ ⌊η * (N : ℝ) / r⌋₊ := by
    unfold primeProductRadialRectangle
    simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨r', q'⟩, ⟨hr', ⟨⟨hqu, hq⟩, hnot⟩⟩, h⟩
      change (r', q') = (r, q) at h
      injection h with hrq hqq
      subst r'
      subst q'
      exact ⟨hr', hqu, hq, fun hh => hnot ⟨hh, hq⟩⟩
    · rintro ⟨hr, hqu, hq, hl⟩
      exact ⟨⟨r, q⟩, ⟨hr, ⟨⟨hqu, hq⟩, fun h => hl h.1⟩⟩, rfl⟩
  rw [hmem]
  constructor
  · rintro ⟨hr, hqu, hq, hql⟩
    obtain ⟨hrI, hr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrl, hru⟩ := Finset.mem_Ioc.mp hrI
    have hqq := (Nat.le_floor_iff (by positivity : 0 ≤ c * (N : ℝ) / r)).mp hqu
    have hq' := not_le.mp (fun hl => hql ((Nat.le_floor_iff (by positivity :
      0 ≤ η * (N : ℝ) / r)).2 hl))
    rw [le_div_iff₀ (hrp hr)] at hqq
    rw [div_lt_iff₀ (hrp hr)] at hq'
    refine ⟨hr, hq, (hleft hr).1 ((Nat.floor_lt (Real.rpow_nonneg hNp.le _)).1 hrl),
      (hright hr).1 ((Nat.le_floor_iff (Real.rpow_nonneg hNp.le _)).1 hru), ?_, ?_⟩
    · rw [Nat.cast_mul, lt_div_iff₀ hNp, mul_comm (r : ℝ)]
      exact hq'
    · rw [Nat.cast_mul, div_le_iff₀ hNp, mul_comm (r : ℝ)]
      exact hqq
  · rintro ⟨hr, hq, hrl, hru, hradialL, hradialU⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt (Real.rpow_nonneg hNp.le _)).2 ((hleft hr).2 hrl), Nat.le_floor ((hright hr).2 hru)⟩, hr⟩,
      ?_, hq, ?_⟩
    · apply Nat.le_floor
      rw [le_div_iff₀ (hrp hr)]
      rw [Nat.cast_mul, div_le_iff₀ hNp, mul_comm (r : ℝ)] at hradialU
      exact hradialU
    · intro hfloor
      have hle := (Nat.le_floor_iff (by positivity : 0 ≤ η * (N : ℝ) / r)).1 hfloor
      rw [le_div_iff₀ (hrp hr)] at hle
      rw [Nat.cast_mul, lt_div_iff₀ hNp, mul_comm (r : ℝ)] at hradialL
      exact (not_le_of_gt hradialL) hle

/-- On compact positive exponent and radial intervals the original labelled
prime-product counts have density `dt dy / (t(1-t))` after normalization. -/
theorem tendsto_primeProductRadialRectangle {a b η c : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hη : 0 < η) (hηc : η < c) :
    Tendsto (fun N : ℕ =>
      ((primeProductRadialRectangle a b η c N).card : ℝ) / ((N : ℝ) / Real.log (N : ℝ)))
      atTop (𝓝 ((c - η) * ∫ u in a..b, 1 / (u * (1 - u)))) := by
  have hc : 0 < c := hη.trans hηc
  have hEq : ∀ N : ℕ, ((primeProductRadialRectangle a b η c N).card : ℝ) /
      ((N : ℝ) / Real.log (N : ℝ)) = radialPrimePrefix a b c N - radialPrimePrefix a b η N := by
    intro N
    rw [primeProductRadialRectangle, Finset.card_map, Finset.card_sigma, Nat.cast_sum,
      radialPrimePrefix, radialPrimePrefix, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have hsub : Nat.primesLE ⌊η * (N : ℝ) / r⌋₊ ⊆ Nat.primesLE ⌊c * (N : ℝ) / r⌋₊ :=
      Nat.primesLE_mono (Nat.floor_mono
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hηc.le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)))
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hIntegral : (∫ u in a..b, (1 / (1 - u)) / u) =
      (∫ u in a..b, 1 / (u * (1 - u))) := by
    apply intervalIntegral.integral_congr
    intro u _
    change ((1 : ℝ) / (1 - u)) / u = 1 / (u * (1 - u))
    rw [div_div, mul_comm (1 - u)]
  have h := (tendsto_radialPrimePrefix ha hab hb hc).sub (tendsto_radialPrimePrefix ha hab hb hη)
  rw [← sub_mul, hIntegral] at h
  exact h.congr' (Eventually.of_forall fun N => (hEq N).symm)


/-- Interior rectangles in the manuscript's bad region lie in the literal
strict source at the moving cutoff. This applies the exact coordinate
sandwich to the same labelled pair as in the rectangle density theorem. -/
theorem eventually_primeProductRadialRectangle_subset_strict_badPairs
    {p a b η c κ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ha : p / (1 + p) < a) (hb : b < 1 / 2) (hη : 0 < η)
    (hηc : η < c) (hc : c < 1) (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, primeProductRadialRectangle a b η c N ⊆
      (realHalfProductPairs p N (manuscriptHalfProductCutoff κ N)).filter
        (fun s => s.1 * s.2 < N) := by
  let ε := (1 / 2 - b) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hb)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_strict_realHalfProductPairs_logRadial_sandwich hp hp1 hη hε,
    eventually_manuscriptHalfProductCutoff_add_one_le_massScale hκ η hη,
    hlog.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℕ)] with N hbox hcut hL hN
  rintro ⟨r, q⟩ hpair
  obtain ⟨hr, hq, htL, htU, hyL, hyU⟩ :=
    (mem_primeProductRadialRectangle hN hη.le (hη.trans hηc).le).mp hpair
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hN)
  have hT : manuscriptHalfProductCutoff κ N ≤ (r * q : ℕ) := by
    calc
      _ ≤ manuscriptHalfProductCutoff κ N + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ η * ((N : ℝ) / Real.log (N : ℝ)) := hcut
      _ ≤ η * (N : ℝ) := mul_le_mul_of_nonneg_left (div_le_self hNp.le hL) hη.le
      _ ≤ _ := ((lt_div_iff₀ hNp).mp hyL).le
  have ht : Real.log (r : ℝ) / Real.log (N : ℝ) < 1 / 2 - ε := by
    dsimp only [ε]
    linarith only [htU, hb]
  exact Finset.mem_filter.mpr ((hbox r q (manuscriptHalfProductCutoff κ N)
    hr hq hT hyL.le (hyU.trans_lt hc)).1 ⟨ha.trans htL, ht⟩)

end
end ImbalancedChen
