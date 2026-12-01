import ImbalancedChen.P2OriginalLowerWRoundedSignedRegroup

/-!
The actual lower W rough-cell cutoff becomes three separate cutoffs on
the same rough carrier. The original label condition is automatic on the
three grouped slot boxes. The full Möbius sign removes the products with
a repeated prime before the separate divisor conditions are combined.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedCarrierRegroup

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label primeLabel cell «universe» roughProduct roughProduct_squarefree)
open P2LowerCapPlanIntegerRetention (coordinate coordinate_power)
open P2LowerFiniteCellBetaCompiler (rho)
open P5OriginalStartsCommonBetaCount (commonCap commonPresieve commonBetaLevel)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open P2OriginalLowerWRoundedGroups (original_rough_modulus_mem_fine_box)
open P2OriginalLowerWRoundedSignedRegroup (original_rounded_word_order original_rounded_W_cell_signed_regroup)
open Part3.ActualWFineWordAdapter (flatten atom_perm)

private theorem prime_native_label_eq {N p j : ℕ} (hN : 1 < (N : ℝ))
    {tau : ℝ} (htau : 0 < tau) (hp : p ∈ actualPrimeFineLabelFinset N tau j) :
    primeLabel N tau p = (j : ℤ) := by
  obtain ⟨hp', _, hlow, hupper⟩ := mem_actualPrimeFineLabelFinset.mp hp
  rw [← coordinate_power hN hp'.pos] at hlow hupper
  have hlo := (Real.rpow_le_rpow_left_iff hN).mp hlow
  have hhi := (Real.rpow_lt_rpow_left_iff hN).mp hupper
  unfold primeLabel
  apply Int.floor_eq_iff.mpr
  constructor
  · rw [Int.cast_natCast]
    apply (le_div_iff₀ htau).mpr
    rwa [mul_comm]
  · rw [Int.cast_natCast]
    apply (div_lt_iff₀ htau).mpr
    rwa [mul_comm]

private theorem fine_box_native_labels {N : ℕ} (hN : 1 < (N : ℝ)) {tau : ℝ}
    (htau : 0 < tau) (word ps : List ℕ)
    (hbox : ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word) :
    ps.map (primeLabel N tau) = word.map (fun n : ℕ => (n : ℤ)) := by
  induction word generalizing ps with
  | nil =>
      have hp : ps = [] := by simpa [actualPrimeSlotBox] using hbox
      simp [hp]
  | cons j word ih =>
      obtain ⟨⟨p, qs⟩, hmem, rfl⟩ := Finset.mem_image.mp hbox
      obtain ⟨hp, hqs⟩ := Finset.mem_product.mp hmem
      rw [List.map_cons, List.map_cons, prime_native_label_eq hN htau hp, ih qs hqs]

private theorem fine_product_native_labels {N r : ℕ} (hN : 1 < (N : ℝ)) {tau : ℝ}
    (htau : 0 < tau) (word ps : List ℕ) (horder : word.Pairwise (· ≥ ·))
    (hbox : ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word)
    (hprod : ps.prod = r) : label N tau r = word.map (fun n : ℕ => (n : ℤ)) := by
  let blocks := actualPrimeFineLabelBlocksOfWord word
  have hword : actualPrimeLabelBlocksWord blocks = word := actualPrimeFineLabelBlocksOfWord_word word
  have hblocks : blocks.Pairwise (fun b c => c.1 < b.1) := actualPrimeFineLabelBlocksOfWord_order word horder
  have hNat : 1 ≤ N := by exact_mod_cast hN.le
  obtain ⟨qs, hqs, hperm, hsorted⟩ := actualPrimeFineLabelBlocks_sort hNat htau.le blocks hblocks
    ps (by rwa [hword])
  rw [hword] at hqs
  have hp := actualPrimeSlotBox_prime (actualPrimeFineLabelFinset N tau) word
    (fun _ _ _ hh => (mem_actualPrimeFineLabelFinset.mp hh).1) qs hqs
  have hqprod := hperm.prod_eq.trans hprod
  have hcanonical : qs = r.primeFactorsList.reverse := by
    have hcanonPerm := (Nat.primeFactorsList_unique hqprod hp).trans
      (List.reverse_perm r.primeFactorsList).symm
    exact List.Perm.eq_of_sortedGE hsorted (Nat.primeFactorsList_sorted r).reverse hcanonPerm
  have hlabels := fine_box_native_labels hN htau word qs hqs
  simpa only [hcanonical, label] using hlabels

/-- Every squarefree product of the original frozen W slot groups has the
correct actual rounded word. The literal cell cutoff then reduces to the
three separate memberships in the compiler's actual rough carrier. -/
theorem rounded_W_group_cell_iff_carrier {N cap d a b c : ℕ} {w z tau A B C : ℝ}
    (hN : 1 < (N : ℝ)) (htau : 0 < tau) (hd : d ∈ «universe» N cap w z)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (ha : a ∈ (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
      (roundedWBins N tau A B C d).left).image List.prod)
    (hb : b ∈ (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
      (roundedWBins N tau A B C d).middle).image List.prod)
    (hc : c ∈ (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau)
      (roundedWBins N tau A B C d).right).image List.prod)
    (hsf : Squarefree (a * b * c)) :
    a * b * c ∈ cell N cap w z tau d ↔
      a ∈ «universe» N cap w z ∧ b ∈ «universe» N cap w z ∧ c ∈ «universe» N cap w z := by
  let g := roundedWBins N tau A B C d
  let slots := actualPrimeFineLabelFinset N tau
  let word := (label N tau d).map Int.toNat
  have hlabels : label N tau (a * b * c) = label N tau d := by
    obtain ⟨ls, hl, hla⟩ := Finset.mem_image.mp ha
    obtain ⟨ms, hm, hmb⟩ := Finset.mem_image.mp hb
    obtain ⟨rs, hr, hrc⟩ := Finset.mem_image.mp hc
    have hleft : ls ++ ms ∈ actualPrimeSlotBox slots (g.left ++ g.middle) :=
      (actualPrimeSlotBox_mem_append slots g.left g.middle _).mpr ⟨ls, hl, ms, hm, rfl⟩
    have hbox : ls ++ ms ++ rs ∈ actualPrimeSlotBox slots (flatten g) :=
      (actualPrimeSlotBox_mem_append slots (g.left ++ g.middle) g.right _).mpr
        ⟨ls ++ ms, hleft, rs, hr, rfl⟩
    obtain ⟨ps, hps, hpperm⟩ := atom_perm slots hperm _ hbox
    have hpProd : ps.prod = a * b * c := by
      simpa only [List.prod_append, hla, hmb, hrc] using hpperm.prod_eq
    have hbLabel := fine_product_native_labels hN htau word ps (original_rounded_word_order hN htau)
      hps hpProd
    have hdLabel := fine_box_native_labels hN htau word d.primeFactorsList.reverse
      (original_rough_modulus_mem_fine_box hN htau hd)
    exact hbLabel.trans hdLabel.symm
  have hnonzero := (roughProduct_squarefree N cap w z).ne_zero
  constructor
  · intro hr
    have hdiv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
    have ha' : a ∣ a * b * c := (dvd_mul_right a b).trans (dvd_mul_right (a * b) c)
    have hb' : b ∣ a * b * c := (dvd_mul_left b a).trans (dvd_mul_right (a * b) c)
    exact ⟨Nat.mem_divisors.mpr ⟨ha'.trans hdiv, hnonzero⟩,
      Nat.mem_divisors.mpr ⟨hb'.trans hdiv, hnonzero⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left c (a * b)).trans hdiv, hnonzero⟩⟩
  · rintro ⟨ha', hb', hc'⟩
    have hab : a * b ∣ roughProduct N cap w z :=
      (Nat.coprime_of_squarefree_mul hsf.of_mul_left).mul_dvd_of_dvd_of_dvd
        (Nat.mem_divisors.mp ha').1 (Nat.mem_divisors.mp hb').1
    have hdiv := (Nat.coprime_of_squarefree_mul hsf).mul_dvd_of_dvd_of_dvd
      hab (Nat.mem_divisors.mp hc').1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hnonzero⟩, hlabels⟩

/-- The original normalized tuple count restricted to the compiler's
literal rough carrier, for one of the same frozen W groups. -/
def carrierGroupCoefficient (N cap : ℕ) (w z : ℝ) (T : Finset (List ℕ)) (rank n : ℕ) : ℝ :=
  if n ∈ «universe» N cap w z then actualNormalizedPrimeTupleCoefficient T rank n else 0

/-- For an active fixed small factor the signed sum uses a separate
original-carrier cutoff in each normalized group, with the whole-product
Möbius weight and no additional product-level cell test. -/
theorem original_rounded_W_cell_carrier_regroup
    (retain : List ℕ → Bool) {N : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C : ℝ) (htau : 0 < tau) {small d : ℕ}
    (hs : small ∈ actualSmallRosserSupport N (commonCap N) (commonPresieve epsilon N))
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hactive : rho retain N (commonCap N) (commonPresieve epsilon N) z tau
      (commonBetaLevel epsilon N) (small * d) ≠ 0)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm ((label N tau d).map Int.toNat))
    (H : ℕ → ℝ) :
    let g := roundedWBins N tau A B C d
    let word := (label N tau d).map Int.toNat
    let F := cell N (commonCap N) (commonPresieve epsilon N) z tau d
    let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
    let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
    let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
    let G := carrierGroupCoefficient N (commonCap N) (commonPresieve epsilon N) z
    (∑ r ∈ F, rho retain N (commonCap N) (commonPresieve epsilon N) z tau
        (commonBetaLevel epsilon N) (small * r) * H (small * r)) =
      ∑ a ∈ T₁.image List.prod, ∑ b ∈ T₂.image List.prod, ∑ c ∈ T₃.image List.prod,
        ((1 / (actualPrimeFineWordMultiplicity word : ℝ)) * (g.left.length.factorial : ℝ) *
          (g.middle.length.factorial : ℝ) * (g.right.length.factorial : ℝ)) *
        G T₁ g.left.length a * G T₂ g.middle.length b * G T₃ g.right.length c *
        ((ArithmeticFunction.moebius (small * (a * b * c)) : ℝ) * H (small * (a * b * c))) := by
  dsimp only
  rw [original_rounded_W_cell_signed_regroup retain hN epsilon z tau A B C htau hs hd hactive hperm H]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hmu : (ArithmeticFunction.moebius (small * (a * b * c)) : ℝ) = 0
  · simp [hmu]
  · have hsf : Squarefree (a * b * c) := by
      have hmu' : ArithmeticFunction.moebius (small * (a * b * c)) ≠ 0 := by
        intro hzero
        exact hmu (by exact_mod_cast hzero)
      exact (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu').squarefree_of_dvd
        (dvd_mul_left (a * b * c) small)
    have hgate := rounded_W_group_cell_iff_carrier hN htau hd hperm ha hb hc hsf
    by_cases hcell : a * b * c ∈ cell N (commonCap N) (commonPresieve epsilon N) z tau d
    · obtain ⟨ha', hb', hc'⟩ := hgate.mp hcell
      simp [carrierGroupCoefficient, hcell, ha', hb', hc']
    · have hnot := (not_congr hgate).mp hcell
      have hcases : a ∉ «universe» N (commonCap N) (commonPresieve epsilon N) z ∨
          b ∉ «universe» N (commonCap N) (commonPresieve epsilon N) z ∨
          c ∉ «universe» N (commonCap N) (commonPresieve epsilon N) z := by tauto
      rcases hcases with ha' | hb' | hc'
      · simp [carrierGroupCoefficient, hcell, ha']
      · simp [carrierGroupCoefficient, hcell, hb']
      · simp [carrierGroupCoefficient, hcell, hc']

end

end ImbalancedChen.P2OriginalLowerWRoundedCarrierRegroup
