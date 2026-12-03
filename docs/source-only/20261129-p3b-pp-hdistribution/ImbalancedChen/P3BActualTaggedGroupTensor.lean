import ImbalancedChen.P3BActualTaggedUnitSlots

/-! F043: original multiplicities and the fixed three groups on each
active tagged word. The history condition is evaluated on the same
physical modulus after the small-prime factor has been attached. -/
namespace ImbalancedChen.P3BActualTaggedGroupTensor

noncomputable section
open Classical Finset
open scoped BigOperators List
open P4AUpperTaggedParityCompiler P3BActualTaggedHighRank P3BActualTaggedRankTwo
open P5Z.ActualCompactWeightedSlots Part3.MarkedWholeBoxTensor
open private box_cons from ImbalancedChen.P3BActualCompactSelectedWordMedium
open private box_eq_pi three_group_mode_attached from ImbalancedChen.P3BActualCompactWeightedSlots

abbrev Key := List Bool × List ℤ

/-- The half-open logarithmic labels, read as natural labels on primes. -/
def word (key : Key) : List ℕ := key.2.map Int.toNat

private theorem log_nat_mono : Monotone fun p : ℕ => Real.log (p : ℝ) := by
  intro a b hab
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      rfl
    · change Real.log ((0 : ℕ) : ℝ) ≤ Real.log (b : ℝ)
      rw [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  · exact Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)

private theorem primeLabel_nonneg {N p : ℕ} (hN : 1 < N) (hp : p.Prime)
    {tau : ℝ} (ht : 0 < tau) : 0 ≤ primeLabel N tau p := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact Int.floor_nonneg.mpr
    (div_nonneg (div_nonneg (Real.log_nonneg hp1) (Real.log_nonneg hN1)) ht.le)

private theorem prime_own_bin {N p : ℕ} (hN : 1 < N)
    {tau : ℝ} (ht : 0 < tau) (hp : p.Prime) (hco : ¬ p ∣ N) :
    p ∈ actualPrimeFineLabelFinset N tau (primeLabel N tau p).toNat := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcast : ((primeLabel N tau p).toNat : ℝ) = (primeLabel N tau p : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (primeLabel_nonneg hN hp ht)
  obtain ⟨hlo, hhi⟩ := P2LowerFiniteCellRounding.primeLabel_halfopen N ht p
  change (primeLabel N tau p : ℝ)*tau ≤ _ at hlo
  change _ < ((primeLabel N tau p : ℝ)+1)*tau at hhi
  have hpow : (N:ℝ) ^ (Real.log (p:ℝ)/Real.log (N:ℝ)) = p := by
    rw [Real.rpow_def_of_pos hNp, mul_div_cancel₀ _ (Real.log_pos hNr).ne', Real.exp_log hpR]
  refine mem_actualPrimeFineLabelFinset.mpr ⟨hp, hco, ?_, ?_⟩
  · rw [hcast, ← hpow]
    exact Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith only [hlo])
  · rw [hcast, ← hpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith only [hhi])

private theorem box_word {N : ℕ} (hN : 1 < N) {tau : ℝ} (ht : 0 < tau)
    (J ps : List ℕ) :
    ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) J →
      ps.map (fun p => (primeLabel N tau p).toNat) = J := by
  have hN1 : 1 ≤ N := hN.le
  induction J generalizing ps with
  | nil => simp [actualPrimeSlotBox]
  | cons j J ih =>
    intro h
    obtain ⟨⟨p, qs⟩, hm, rfl⟩ := mem_image.mp h
    obtain ⟨hp, hqs⟩ := mem_product.mp hm
    have hp' := mem_actualPrimeFineLabelFinset.mp hp
    have hsame : (primeLabel N tau p).toNat = j := by
      by_contra hne
      exact (disjoint_left.mp (actualPrimeFineLabelFinset_disjoint hN1 ht.le hne))
        (prime_own_bin hN ht hp'.1 hp'.2.1) hp
    simp only [List.map_cons, hsame, ih qs hqs]

private theorem mapped_word_box {N : ℕ} (hN : 1 < N) {tau : ℝ} (ht : 0 < tau)
    (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime ∧ ¬ p ∣ N) :
    ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
      (ps.map fun p => (primeLabel N tau p).toNat) := by
  induction ps with
  | nil => simp [actualPrimeSlotBox]
  | cons p ps ih =>
    have h := hp p (by simp)
    exact mem_image.mpr ⟨(p, ps), mem_product.mpr ⟨prime_own_bin hN ht h.1 h.2,
      ih (fun q hq => hp q (List.mem_cons_of_mem p hq))⟩, rfl⟩

private theorem recover_word {N d : ℕ} (hN : 1 < N) {tau : ℝ} (ht : 0 < tau) :
    ((primeWordLabel N tau d).map Int.toNat).map Int.ofNat = primeWordLabel N tau d := by
  simp only [primeWordLabel, P2LowerFiniteCellRounding.label, List.map_map]
  apply List.map_congr_left
  intro p hp
  exact Int.toNat_of_nonneg
    (primeLabel_nonneg hN (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)) ht)

private theorem word_descending {N d : ℕ} (hN : 1 < N) {tau : ℝ} (ht : 0 < tau) :
    ((primeWordLabel N tau d).map Int.toNat).Pairwise (· ≥ ·) := by
  have hlog := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have hmono : Monotone fun p : ℕ => (primeLabel N tau p).toNat := by
    intro p q hpq
    apply Int.toNat_le_toNat
    apply Int.floor_mono
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (log_nat_mono hpq) hlog.le) ht.le
  simp only [primeWordLabel, P2LowerFiniteCellRounding.label, List.map_map, List.pairwise_map]
  exact (Nat.primeFactorsList_sorted d).reverse.pairwise.imp (fun h => hmono h)

private theorem sorted_box_iff {N cap d : ℕ} (hN : 1 < N) {w z tau : ℝ}
    (ht : 0 < tau) (hd : d ∈ «universe» N cap w z) (J : List ℕ) :
    d ∈ ((actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) J).filter
      List.SortedGT).image List.prod ↔ (primeWordLabel N tau d).map Int.toNat = J := by
  have hs := P2LowerFiniteCellRounding.universe_squarefree N cap w z hd
  constructor
  · intro h
    obtain ⟨ps, hps, hprod⟩ := mem_image.mp h
    obtain ⟨hbox, hsort⟩ := mem_filter.mp hps
    have hp := actualPrimeSlotBox_prime _ J
      (fun _ _ _ hp => (mem_actualPrimeFineLabelFinset.mp hp).1) ps hbox
    have hperm := (Nat.primeFactorsList_unique hprod hp).trans
      (List.reverse_perm d.primeFactorsList).symm
    have hcanon := hperm.eq_of_pairwise' (hsort.pairwise.imp (fun h => h.le))
      (Nat.primeFactorsList_sorted d).reverse.pairwise
    simpa only [hcanon, primeWordLabel, P2LowerFiniteCellRounding.label, List.map_map,
      Function.comp_def] using box_word hN ht J ps hbox
  · intro h
    let ps := d.primeFactorsList.reverse
    have hc := P4AUpperTaggedBetaAttachment.universe_coprime_target N cap w z hd
    have hp (p : ℕ) (hp : p ∈ ps) : p.Prime ∧ ¬ p ∣ N := by
      have hp := List.mem_reverse.mp hp
      exact ⟨Nat.prime_of_mem_primeFactorsList hp,
        fun hn => (Nat.prime_of_mem_primeFactorsList hp).not_dvd_one
          (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactorsList hp) hn)⟩
    have hbox := mapped_word_box hN ht ps hp
    simp only [primeWordLabel, P2LowerFiniteCellRounding.label, List.map_map, Function.comp_def] at h
    rw [h] at hbox
    have hge : ps.Pairwise (· ≥ ·) := (Nat.primeFactorsList_sorted d).reverse.pairwise
    have hnd : ps.Nodup := List.nodup_reverse.mpr hs.nodup_primeFactorsList
    have hgt : ps.Pairwise (· > ·) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      have hle := (List.pairwise_iff_getElem.mp hge) i j hi hj hij
      have hne := (List.pairwise_iff_getElem.mp hnd) i j hi hj hij
      omega
    exact mem_image.mpr ⟨ps, mem_filter.mpr ⟨hbox, List.sortedGT_iff_pairwise.mpr hgt⟩,
      (List.prod_reverse _).trans (Nat.prod_primeFactorsList hs.ne_zero)⟩

private theorem normalized_box {N : ℕ} (hN : 1 < N) {tau : ℝ} (ht : 0 < tau)
    (J : List ℕ) (hJ : J.Pairwise (· ≥ ·)) (U : Finset ℕ)
    (hU : ∀ q ∈ U, Squarefree q) (F : ℕ → ℂ) :
    let B := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) J
    let G := (B.filter List.SortedGT).image List.prod
    ((actualPrimeFineWordMultiplicity J : ℂ)⁻¹ *
      ∑ ps ∈ B, if ps.prod ∈ U then F ps.prod else 0) =
        ∑ q ∈ G ∩ U, F q := by
  intro B G
  let M := actualPrimeFineWordMultiplicity J
  let X := B.image List.prod
  have hM : M ≠ 0 := (Finset.prod_pos (fun _ _ => Nat.factorial_pos _)).ne'
  have hsub : G ∩ U ⊆ X :=
    inter_subset_left.trans (image_mono List.prod (filter_subset _ _))
  have heq :
      (∑ ps ∈ B, if ps.prod ∈ U then F ps.prod else 0) = (M:ℂ)*∑ q ∈ G ∩ U, F q := by
    rw [← sum_fiberwise_of_maps_to (s := B) (t := X) (g := List.prod)
      (fun x hx => mem_image_of_mem _ hx) (fun ps => if ps.prod ∈ U then F ps.prod else 0)]
    rw [mul_sum, show G ∩ U = X.filter (fun q => q ∈ G ∩ U) from by
      ext q
      exact ⟨fun h => mem_filter.mpr ⟨hsub h, h⟩, fun h => (mem_filter.mp h).2⟩, sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hq : q ∈ U
    · have hf := actualPrimeFineWord_literal_multiplicity hN.le ht.le J hJ q
      change (if Squarefree q then (actualPrimeTupleCoefficient B q : ℝ) else 0) =
        (M : ℝ)*(if q ∈ G then 1 else 0) at hf
      simp only [if_pos (hU q hq)] at hf
      have hsum : (∑ ps ∈ B with ps.prod = q, if ps.prod ∈ U then F ps.prod else 0) =
          (actualPrimeTupleCoefficient B q : ℂ) * F q := by
        rw [← nsmul_eq_mul, actualPrimeTupleCoefficient, ← sum_const]
        exact sum_congr rfl (fun ps hp => by rw [(mem_filter.mp hp).2, if_pos hq])
      rw [hsum]
      by_cases hg : q ∈ G
      · have hc : actualPrimeTupleCoefficient B q = M := by
          have hf' := show (actualPrimeTupleCoefficient B q : ℝ) = M by simpa only [if_pos hg, mul_one] using hf
          exact_mod_cast hf'
        simp only [if_pos (mem_inter.mpr ⟨hg, hq⟩), hc]
      · have hc : actualPrimeTupleCoefficient B q = 0 := by
          have hf' := show (actualPrimeTupleCoefficient B q : ℝ) = 0 by simpa only [if_neg hg, mul_zero] using hf
          exact_mod_cast hf'
        simp only [if_neg (fun hh => hg (mem_inter.mp hh).1), hc, Nat.cast_zero, zero_mul]
    · rw [if_neg (fun hh => hq (mem_inter.mp hh).2)]
      exact sum_eq_zero (fun ps hp => by rw [(mem_filter.mp hp).2, if_neg hq])
  rw [heq, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hM), one_mul]

/-- The true tagged cell has the original normalized ordered-tuple
expansion with the full tag test evaluated on the rough product. -/
theorem tagged_cell_normalized {N cap : ℕ} (hN : 1 < N)
    {w z tau : ℝ} (ht : 0 < tau)
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : Key}
    (hk : key ∈ highCells keep tag N cap w z tau) (F : ℕ → ℂ) :
    let U := «universe» N cap w z
    let B := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) (word key)
    (∑ d ∈ U with label tag N tau d = key, F d) =
      (actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
        ∑ ps ∈ B, if ps.prod ∈ U ∧ tag ps.prod = key.1 then F ps.prod else 0 := by
  intro U B
  obtain ⟨e, _, hkey, _⟩ := high_cell_upper_endpoint (by omega : 2 ≤ N) ht hk
  have hj : word key = (primeWordLabel N tau e).map Int.toNat := by rw [← hkey]; rfl
  have hJ : (word key).Pairwise (· ≥ ·) := hj.symm ▸ word_descending hN ht
  have hrecover : (word key).map Int.ofNat = key.2 := by
    rw [hj, recover_word hN ht, ← hkey]
    rfl
  have hcell :
      U.filter (fun d => label tag N tau d = key) =
      (((B.filter List.SortedGT).image List.prod) ∩ U).filter (fun d => tag d = key.1) := by
    ext d
    simp only [mem_filter, mem_inter]
    constructor
    · intro ⟨hd, hk⟩
      exact ⟨⟨(sorted_box_iff hN ht hd (word key)).mpr
        (congrArg (fun k : Key => word k) hk), hd⟩, congrArg Prod.fst hk⟩
    · intro ⟨⟨hb, hd⟩, htag⟩
      have h := congrArg (List.map Int.ofNat) ((sorted_box_iff hN ht hd (word key)).mp hb)
      rw [recover_word hN ht, hrecover] at h
      exact ⟨hd, Prod.ext htag h⟩
  rw [hcell, sum_filter, ← normalized_box hN ht (word key) hJ U
    (fun _ hd => P2LowerFiniteCellRounding.universe_squarefree N cap w z hd)]
  congr 1
  apply sum_congr rfl
  intro ps _
  by_cases h : ps.prod ∈ U <;> simp [h]


/-- The same prime bin restricted to the physical rough-prime cutoff. -/
def roughBin (N : ℕ) (tau w : ℝ) (j : ℕ) : Finset ℕ :=
  (actualPrimeFineLabelFinset N tau j).filter fun p => w ≤ (p : ℝ)

def indexedBins (N : ℕ) (tau w : ℝ) (key : Key) :
    Fin (word key).length → Finset ℕ :=
  fun i => roughBin N tau w ((word key).get i)

private theorem filtered_box (N : ℕ) (tau : ℝ) (P : ℕ → Prop) [DecidablePred P]
    (J : List ℕ) (ps : List ℕ) :
    ps ∈ actualPrimeSlotBox (fun j => (actualPrimeFineLabelFinset N tau j).filter P) J ↔
      ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) J ∧ ∀ p ∈ ps, P p := by
  induction J generalizing ps with
  | nil => cases ps <;> simp [actualPrimeSlotBox]
  | cons j J ih =>
    constructor
    · intro h
      rw [actualPrimeSlotBox] at h
      obtain ⟨⟨p, qs⟩, hmem, rfl⟩ := mem_image.mp h
      obtain ⟨hp, hqs⟩ := mem_product.mp hmem
      obtain ⟨hp, hw⟩ := mem_filter.mp hp
      obtain ⟨hqs, hws⟩ := (ih qs).mp hqs
      exact ⟨mem_image.mpr ⟨(p, qs), mem_product.mpr ⟨hp, hqs⟩, rfl⟩,
        fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hw) (hws q)⟩
    · rintro ⟨h, hw⟩
      rw [actualPrimeSlotBox] at h
      obtain ⟨⟨p, qs⟩, hmem, rfl⟩ := mem_image.mp h
      obtain ⟨hp, hqs⟩ := mem_product.mp hmem
      exact mem_image.mpr ⟨(p, qs), mem_product.mpr
        ⟨mem_filter.mpr ⟨hp, hw p (by simp)⟩,
          (ih qs).mpr ⟨hqs, fun q hq => hw q (List.mem_cons_of_mem p hq)⟩⟩, rfl⟩

private theorem rough_box (N : ℕ) (tau w : ℝ) (J : List ℕ) (ps : List ℕ) :
    ps ∈ actualPrimeSlotBox (roughBin N tau w) J ↔
      ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) J ∧ ∀ p ∈ ps, w ≤ (p : ℝ) :=
  filtered_box N tau (fun p => w ≤ (p : ℝ)) J ps

private theorem box_map {ι κ : Type*} (B : κ → Finset ℕ) (f : ι → κ) (J : List ι) :
    actualPrimeSlotBox B (J.map f) = actualPrimeSlotBox (fun i => B (f i)) J := by
  induction J with
  | nil => rfl
  | cons i J ih => simp only [List.map_cons, actualPrimeSlotBox, ih]

private theorem indexed_box_map (B : ℕ → Finset ℕ) (key : Key) :
    actualPrimeSlotBox B (word key) =
      (Fintype.piFinset (fun i : Fin (word key).length => B ((word key).get i))).image List.ofFn := by
  have h : (List.finRange (word key).length).map (word key).get = word key := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  rw [← box_eq_pi]
  calc
    _ = actualPrimeSlotBox B ((List.finRange (word key).length).map (word key).get) := by rw [h]
    _ = _ := box_map B (word key).get _

private theorem indexed_box (N : ℕ) (tau w : ℝ) (key : Key) :
    actualPrimeSlotBox (roughBin N tau w) (word key) =
      (Fintype.piFinset (indexedBins N tau w key)).image List.ofFn :=
  indexed_box_map (roughBin N tau w) key

/-- Original rough-prime carrier imposed on each slot of the same fine word. -/
def physicalIndexedBins (N cap : ℕ) (w z tau : ℝ) (key : Key) :
    Fin (word key).length → Finset ℕ :=
  fun i => (actualPrimeFineLabelFinset N tau ((word key).get i)).filter
    fun p => p ∈ roughPrimeUniverse N cap w z

private theorem physical_indexed_box (N cap : ℕ) (w z tau : ℝ) (key : Key) (ps : List ℕ) :
    ps ∈ actualPrimeSlotBox (physicalIndexedBins N cap w z tau key)
        (List.finRange (word key).length) ↔
      ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) (word key) ∧
        ∀ p ∈ ps, p ∈ roughPrimeUniverse N cap w z := by
  rw [box_eq_pi (physicalIndexedBins N cap w z tau key)]
  unfold physicalIndexedBins
  rw [← indexed_box_map (fun j => (actualPrimeFineLabelFinset N tau j).filter
    fun p => p ∈ roughPrimeUniverse N cap w z) key]
  exact filtered_box N tau (fun p => p ∈ roughPrimeUniverse N cap w z) _ ps

/-- The original tag lies on the unique rough part of the physical
modulus. The same carrier and small/rough factorization are used. -/
def tagAtPhysical (N cap : ℕ) (w z : ℝ) (tag : ℕ → List Bool)
    (mark : List Bool) (q : ℕ) : Prop :=
  ∃ a ∈ actualSmallRosserSupport N cap w, ∃ d ∈ «universe» N cap w z,
    q = a*d ∧ tag d = mark

private theorem tagAtPhysical_mul {N cap a d : ℕ} {w z : ℝ}
    (tag : ℕ → List Bool) (mark : List Bool)
    (ha : a ∈ actualSmallRosserSupport N cap w) (hd : RoughPrimeSupportedAt w d) :
    tagAtPhysical N cap w z tag mark (a*d) ↔
      d ∈ «universe» N cap w z ∧ tag d = mark := by
  constructor
  · rintro ⟨a', ha', d', hd', hp, htag⟩
    have h := smallRough_factorization_unique (d := (a, d)) (e := (a', d'))
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha) hd
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha')
      (P2LowerFiniteCellRounding.universe_rough N cap w z hd') hp
    have hdEq : d = d' := congrArg Prod.snd h
    exact hdEq ▸ ⟨hd', htag⟩
  · rintro ⟨hd, htag⟩
    exact ⟨a, ha, d, hd, rfl, htag⟩

open private groupSupport_rough from ImbalancedChen.P3BMarkedWholeBoxTensor

/-- A fixed partition of the labelled slots gives the exact three-group
expression for the actual tagged cell. The coefficient of the third
group includes the original signed small-prime factor. -/
private theorem tagged_cell_three_groups_filtered {N cap : ℕ} (hN : 1 < N)
    {w z tau L : ℝ} (ht : 0 < tau)
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : Key}
    (hk : key ∈ highCells keep tag N cap w z tau)
    (J₁ J₂ J₃ : List (Fin (word key).length))
    (hp : (List.finRange (word key).length).Perm (J₁ ++ J₂ ++ J₃)) (F : ℕ → ℂ)
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ {p d : ℕ}, d ∈ «universe» N cap w z → p ∈ d.primeFactors → P p)
    (hRough : ∀ {p : ℕ}, P p → w ≤ (p : ℝ)) :
    let U := «universe» N cap w z
    let B := fun i : Fin (word key).length => (actualPrimeFineLabelFinset N tau ((word key).get i)).filter P
    let g : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
    (∑ a ∈ actualSmallRosserSupport N cap w, ∑ d ∈ U with label tag N tau d = key,
      signedSmall N cap w L (word key).length a * F (a*d)) =
      (((actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
        (J₁.length.factorial : ℂ)) * J₂.length.factorial * J₃.length.factorial) *
        ∑ q₁ ∈ groupSupport B J₁, ∑ q₂ ∈ groupSupport B J₂,
          ∑ q₃ ∈ attachedGroupSupport B J₃ N cap w,
            coefficient B g J₁ q₁ * coefficient B g J₂ q₂ *
              attachedCoefficient B g J₃ N cap w L (word key).length q₃ *
                (if tagAtPhysical N cap w z tag key.1 (q₁*q₂*q₃) then F (q₁*q₂*q₃) else 0) := by
  intro U B g
  let K (q : ℕ) := if tagAtPhysical N cap w z tag key.1 q then F q else 0
  let X := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) (word key)
  let Y := actualPrimeSlotBox (fun j => (actualPrimeFineLabelFinset N tau j).filter P) (word key)
  let M := (actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹
  let S := actualSmallRosserSupport N cap w
  have hsub : Y ⊆ X := fun _ h => ((filtered_box N tau P _ _).mp h).1
  have hX (ps : List ℕ) (hx : ps ∈ X) (hu : ps.prod ∈ U) : ps ∈ Y := by
    apply (filtered_box N tau P _ _).mpr
    refine ⟨hx, ?_⟩
    have hPrime := actualPrimeSlotBox_prime _ (word key)
      (fun _ _ _ h => (mem_actualPrimeFineLabelFinset.mp h).1) ps hx
    have hd := P2LowerFiniteCellRounding.universe_rough N cap w z hu
    intro p hp
    exact hP hu ((hPrime p hp).mem_primeFactors (List.dvd_prod hp) hd.1)
  have hY (ps : List ℕ) (hy : ps ∈ Y) : RoughPrimeSupportedAt w ps.prod :=
    groupSupport_rough (fun j => (actualPrimeFineLabelFinset N tau j).filter P) (word key) (fun _ _ _ h => by
      obtain ⟨h, hw⟩ := mem_filter.mp h
      exact ⟨(mem_actualPrimeFineLabelFinset.mp h).1, hRough hw⟩) (mem_image_of_mem List.prod hy)
  have hsum (a : ℕ) (ha : a ∈ S) :
      (∑ ps ∈ X, if ps.prod ∈ U ∧ tag ps.prod = key.1 then
        signedSmall N cap w L (word key).length a * F (a*ps.prod) else 0) =
      ∑ ps ∈ Y, signedSmall N cap w L (word key).length a * K (a*ps.prod) := by
    calc
      _ = ∑ ps ∈ Y, if ps.prod ∈ U ∧ tag ps.prod = key.1 then
          signedSmall N cap w L (word key).length a * F (a*ps.prod) else 0 := by
        symm
        apply sum_subset hsub
        intro ps hx hy
        exact if_neg (fun h => hy (hX ps hx h.1))
      _ = _ := by
        apply sum_congr rfl
        intro ps hy
        have h := tagAtPhysical_mul (z := z) tag key.1 ha (hY ps hy)
        by_cases hd : ps.prod ∈ U ∧ tag ps.prod = key.1
        · simp only [if_pos hd, K, if_pos (h.mpr hd)]
        · simp only [if_neg hd, K, if_neg (fun hn => hd (h.mp hn)), mul_zero]
  calc
    _ = M * ∑ a ∈ S, ∑ ps ∈ Y, signedSmall N cap w L (word key).length a * K (a*ps.prod) := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [tagged_cell_normalized hN ht hk, hsum a ha]
    _ = M * ∑ a ∈ S, ∑ p ∈ Fintype.piFinset B,
        (∏ i, g i (p i)) *
          (signedSmall N cap w L (word key).length a * K (a * ∏ i, p i)) := by
      congr 1
      apply sum_congr rfl
      intro a _
      rw [show Y = (Fintype.piFinset B).image List.ofFn from indexed_box_map (fun j => (actualPrimeFineLabelFinset N tau j).filter P) key,
        sum_image (fun _ _ _ _ h => List.ofFn_injective h)]
      simp [g, List.prod_ofFn]
    _ = _ := by
      rw [three_group_mode_attached B g J₁ J₂ J₃ hp N cap w L K]
      simp only [M, K, mul_assoc]

theorem tagged_cell_three_groups {N cap : ℕ} (hN : 1 < N)
    {w z tau L : ℝ} (ht : 0 < tau)
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : Key}
    (hk : key ∈ highCells keep tag N cap w z tau)
    (J₁ J₂ J₃ : List (Fin (word key).length))
    (hp : (List.finRange (word key).length).Perm (J₁ ++ J₂ ++ J₃)) (F : ℕ → ℂ) :
    let U := «universe» N cap w z
    let B := indexedBins N tau w key
    let g : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
    (∑ a ∈ actualSmallRosserSupport N cap w, ∑ d ∈ U with label tag N tau d = key,
      signedSmall N cap w L (word key).length a * F (a*d)) =
      (((actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
        (J₁.length.factorial : ℂ)) * J₂.length.factorial * J₃.length.factorial) *
        ∑ q₁ ∈ groupSupport B J₁, ∑ q₂ ∈ groupSupport B J₂,
          ∑ q₃ ∈ attachedGroupSupport B J₃ N cap w,
            coefficient B g J₁ q₁ * coefficient B g J₂ q₂ *
              attachedCoefficient B g J₃ N cap w L (word key).length q₃ *
                (if tagAtPhysical N cap w z tag key.1 (q₁*q₂*q₃) then F (q₁*q₂*q₃) else 0) := by
  exact tagged_cell_three_groups_filtered hN ht hk J₁ J₂ J₃ hp F
    (fun p => w ≤ (p : ℝ))
    (fun hd hp => (P2LowerFiniteCellRounding.universe_rough N cap w z hd).2 _ hp) id

/-- The same signed coefficient tensor with the exact per-prime rough carrier. -/
theorem tagged_cell_physical_groups {N cap : ℕ} (hN : 1 < N)
    {w z tau L : ℝ} (ht : 0 < tau)
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : Key}
    (hk : key ∈ highCells keep tag N cap w z tau)
    (J₁ J₂ J₃ : List (Fin (word key).length))
    (hp : (List.finRange (word key).length).Perm (J₁ ++ J₂ ++ J₃)) (F : ℕ → ℂ) :
    let U := «universe» N cap w z
    let B := physicalIndexedBins N cap w z tau key
    let g : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
    (∑ a ∈ actualSmallRosserSupport N cap w, ∑ d ∈ U with label tag N tau d = key,
      signedSmall N cap w L (word key).length a * F (a*d)) =
      (((actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
        (J₁.length.factorial : ℂ)) * J₂.length.factorial * J₃.length.factorial) *
        ∑ q₁ ∈ groupSupport B J₁, ∑ q₂ ∈ groupSupport B J₂,
          ∑ q₃ ∈ attachedGroupSupport B J₃ N cap w,
            coefficient B g J₁ q₁ * coefficient B g J₂ q₂ *
              attachedCoefficient B g J₃ N cap w L (word key).length q₃ *
                (if tagAtPhysical N cap w z tag key.1 (q₁*q₂*q₃) then F (q₁*q₂*q₃) else 0) := by
  refine tagged_cell_three_groups_filtered hN ht hk J₁ J₂ J₃ hp F
    (fun p => p ∈ roughPrimeUniverse N cap w z) ?_ (fun hp => mem_roughPrimeUniverse_lower hp)
  intro p d hd hp
  let U := roughPrimeUniverse N cap w z
  have hprod : (∏ p ∈ U.toFinset, p) = P2LowerFiniteCellRounding.roughProduct N cap w z := by
    simpa only [U, P2LowerFiniteCellRounding.roughProduct, List.map_id_fun', id_eq] using
      List.prod_toFinset (fun p : ℕ => p) (roughPrimeUniverse_nodup N cap w z)
  have hpf := Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1
    (P2LowerFiniteCellRounding.roughProduct_squarefree N cap w z).ne_zero hp
  have hU : (∏ p ∈ U.toFinset, p).primeFactors = U.toFinset :=
    Nat.primeFactors_prod (fun p hp => mem_roughPrimeUniverse_prime (List.mem_toFinset.mp hp))
  rw [← hprod, hU] at hpf
  exact List.mem_toFinset.mp hpf

set_option maxHeartbeats 1000000 in
/-- The original high-rank physical remainder, including its exact
short-modulus cut, on any common partitions of the active tagged words.
Further F040 modulus filters can be included in the same kernel F. -/
theorem sum_nonpaid_tagged_eq_grouped {N cap : ℕ} (hN : 2 ≤ N)
    {w tau ell : ℝ} (ht : 0 < tau) (hell : ell ≤ 1/1000)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (J₁ J₂ J₃ : (key : Key) → List (Fin (word key).length))
    (hpart : ∀ key ∈ highCells keep tag N cap w ((N:ℝ)^(19/96:ℝ)) tau,
      (List.finRange (word key).length).Perm (J₁ key ++ J₂ key ++ J₃ key)) (F : ℕ → ℂ) :
    let z := (N : ℝ) ^ (19/96:ℝ)
    let L := (N : ℝ)^ell
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    (∑ q ∈ Q \ paidModuli N cap w z, (ρ q : ℂ) * F q) =
      ∑ key ∈ highCells keep tag N cap w z tau,
        let B := indexedBins N tau w key
        let g : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
        let C : ℂ := (actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
          (J₁ key).length.factorial * (J₂ key).length.factorial * (J₃ key).length.factorial
        C * ∑ q₁ ∈ groupSupport B (J₁ key), ∑ q₂ ∈ groupSupport B (J₂ key),
          ∑ q₃ ∈ attachedGroupSupport B (J₃ key) N cap w,
            coefficient B g (J₁ key) q₁ * coefficient B g (J₂ key) q₂ *
              attachedCoefficient B g (J₃ key) N cap w L (word key).length q₃ *
            (if tagAtPhysical N cap w z tag key.1 (q₁*q₂*q₃) ∧
              (N : ℝ)^(21/100:ℝ) < (↑(q₁*q₂*q₃) : ℝ) then F (q₁*q₂*q₃) else 0) := by
  intro z L Q ρ
  rw [sum_nonpaid_tagged_eq_cells hN hell keep tag F]
  apply sum_congr rfl
  intro key hk
  let K (q : ℕ) := if (N : ℝ)^(21/100:ℝ) < (q : ℝ) then F q else 0
  have hlen : (word key).length = key.2.length := by simp only [word, List.length_map]
  calc
    _ = ∑ a ∈ actualSmallRosserSupport N cap w, ∑ d ∈ «universe» N cap w z
          with label tag N tau d = key, signedSmall N cap w L (word key).length a * K (a*d) := by
      simp only [K, signedSmall, hlen, mul_ite, mul_zero, z, L]
    _ = _ := by
      rw [tagged_cell_three_groups (by omega : 1 < N) ht hk
        (J₁ key) (J₂ key) (J₃ key) (hpart key hk) K]
      simp only [K, ite_and, z]

end
end ImbalancedChen.P3BActualTaggedGroupTensor
