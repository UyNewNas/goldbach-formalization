import ImbalancedChen.ActualSmallRosser
import ImbalancedChen.SmallRoughAttachment

/-!
The exact small/rough split of the native Rosser carrier and the prefix
filters shared by both parities. The cutoff belongs to the rough side.
-/

namespace ImbalancedChen.P5Z.OriginalOrdinaryBetaRegroup

noncomputable section
open scoped BigOperators Classical

def roughProduct (N cap : ℕ) (w Z : ℝ) : ℕ :=
  (roughPrimeFinset N cap w Z).prod id

def roughSupport (N cap : ℕ) (w Z : ℝ) : Finset ℕ :=
  (roughProduct N cap w Z).divisors

theorem prime_partition (N cap : ℕ) {w Z : ℝ} (hwZ : w ≤ Z) :
    actualSmallPrimeFinset N cap Z =
      actualSmallPrimeFinset N cap w ∪ roughPrimeFinset N cap w Z := by
  ext p
  simp only [mem_actualSmallPrimeFinset, Finset.mem_union, mem_roughPrimeFinset]
  constructor
  · rintro ⟨hp,hprime,hcop,hZ⟩
    by_cases hw : (p : ℝ) < w
    · exact Or.inl ⟨hp,hprime,hcop,hw⟩
    · exact Or.inr ⟨hp,hprime,hcop,le_of_not_gt hw,hZ⟩
  · rintro (⟨hp,hprime,hcop,hw⟩ | ⟨hp,hprime,hcop,_,hZ⟩)
    · exact ⟨hp,hprime,hcop,hw.trans_le hwZ⟩
    · exact ⟨hp,hprime,hcop,hZ⟩

theorem prime_partition_disjoint (N cap : ℕ) (w Z : ℝ) :
    Disjoint (actualSmallPrimeFinset N cap w) (roughPrimeFinset N cap w Z) := by
  apply Finset.disjoint_left.mpr
  intro p hs hr
  exact (not_lt_of_ge (mem_roughPrimeFinset.mp hr).2.2.2.1)
    (mem_actualSmallPrimeFinset.mp hs).2.2.2

theorem product_partition (N cap : ℕ) {w Z : ℝ} (hwZ : w ≤ Z) :
    actualSmallPrimeProduct N cap Z =
      actualSmallPrimeProduct N cap w * roughProduct N cap w Z := by
  unfold actualSmallPrimeProduct roughProduct
  rw [prime_partition N cap hwZ, Finset.prod_union (prime_partition_disjoint N cap w Z)]

theorem roughProduct_squarefree (N cap : ℕ) (w Z : ℝ) :
    Squarefree (roughProduct N cap w Z) := by
  apply MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.primeProduct_squarefree
  intro p hp
  exact (mem_roughPrimeFinset.mp hp).2.1

theorem roughSupport_rough {N cap d : ℕ} {w Z : ℝ}
    (hd : d ∈ roughSupport N cap w Z) : RoughPrimeSupportedAt w d := by
  have hM := roughProduct_squarefree N cap w Z
  have hdM : d ∣ roughProduct N cap w Z := (Nat.mem_divisors.mp hd).1
  have hd0 := (Squarefree.squarefree_of_dvd hdM hM).ne_zero
  refine ⟨hd0,?_⟩
  intro p hp
  have hpM := Nat.primeFactors_mono hdM hM.ne_zero hp
  have hprime : ∀ p ∈ roughPrimeFinset N cap w Z, Nat.Prime p :=
    fun p hp => (mem_roughPrimeFinset.mp hp).2.1
  have heq : (roughProduct N cap w Z).primeFactors = roughPrimeFinset N cap w Z := by
    simpa only [roughProduct,id_eq] using Nat.primeFactors_prod hprime
  rw [heq] at hpM
  exact (mem_roughPrimeFinset.mp hpM).2.2.2.1

/-- Exact divisor carrier, including the empty rough range and divisor 1.
The presieve wall belongs to the rough range. -/
theorem nativeSupport_eq_products (N cap : ℕ) {w Z : ℝ} (hwZ : w ≤ Z) :
    actualSmallRosserSupport N cap Z =
      smallRoughModuli (actualSmallRosserSupport N cap w) (roughSupport N cap w Z) := by
  have hs0 := actualSmallPrimeProduct_ne_zero N cap w
  have hr0 := (roughProduct_squarefree N cap w Z).ne_zero
  have hp := product_partition N cap hwZ
  ext d
  constructor
  · intro hd
    have hdM := (Nat.mem_divisors.mp hd).1
    rw [hp] at hdM
    obtain ⟨e,r,he,hr,her⟩ := Nat.dvd_mul.mp hdM
    exact Finset.mem_image.mpr ⟨(e,r),Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨he,hs0⟩,Nat.mem_divisors.mpr ⟨hr,hr0⟩⟩,her⟩
  · intro hd
    obtain ⟨⟨e,r⟩,her,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨he,hr⟩ := Finset.mem_product.mp her
    apply Nat.mem_divisors.mpr
    refine ⟨?_,actualSmallPrimeProduct_ne_zero N cap Z⟩
    rw [hp]
    exact mul_dvd_mul (Nat.mem_divisors.mp he).1 (Nat.mem_divisors.mp hr).1

/-- Both parities use the same exact carrier reindexing. -/
theorem native_carrier_sum_split (N cap : ℕ) {w Z : ℝ} (hwZ : w ≤ Z)
    (F : ℕ → ℝ) :
    (∑ q ∈ actualSmallRosserSupport N cap Z, F q) =
      ∑ e ∈ actualSmallRosserSupport N cap w, ∑ d ∈ roughSupport N cap w Z, F (e * d) := by
  rw [nativeSupport_eq_products N cap hwZ]
  rw [sum_smallRoughModuli
    (fun d hd => actualSmallRosserSupport_smallPrimeSupportedAt N cap w hd)
    (fun d hd => roughSupport_rough hd)]
  exact Finset.sum_product _ _ _

/-- Full signed disintegration. The native coefficient is evaluated at
the full product e*d, with every Rosser prefix test unchanged. -/
theorem native_sum_split (N cap : ℕ) {w Z : ℝ} (hwZ : w ≤ Z)
    (L : ℝ) (F : ℕ → ℝ) :
    (∑ q ∈ actualSmallRosserSupport N cap Z,
      actualSmallRosserPlus N cap Z L q * F q) =
    ∑ e ∈ actualSmallRosserSupport N cap w, ∑ d ∈ roughSupport N cap w Z,
      actualSmallRosserPlus N cap Z L (e*d) * F (e*d) :=
  native_carrier_sum_split N cap hwZ (fun q => actualSmallRosserPlus N cap Z L q * F q)

end
end ImbalancedChen.P5Z.OriginalOrdinaryBetaRegroup

namespace ImbalancedChen.P5Z.OriginalOrdinaryConditionalPrefix

noncomputable section
open scoped Classical

/-- At a rough prime, the small part contributes nothing to the prefix. -/
theorem rough_prefix_filter {A B : Finset ℕ} {w : ℝ}
    (hA : ∀ q∈A,w≤(q:ℝ)) (hB : ∀ q∈B,(q:ℝ)<w)
    {p : ℕ} (hp : p∈A) :
    (A∪B).filter (fun q=>p≤q)=A.filter (fun q=>p≤q) := by
  ext q
  simp only [Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨hq,hpq⟩
    rcases hq with hq|hq
    · exact ⟨hq,hpq⟩
    · have hpqR : (p:ℝ)≤q := by exact_mod_cast hpq
      exact ((not_lt_of_ge ((hA p hp).trans hpqR)) (hB q hq)).elim
  · rintro ⟨hq,hpq⟩
    exact ⟨Or.inl hq,hpq⟩

/-- At a small prime, the whole rough part is already in the prefix. -/
theorem small_prefix_filter {A B : Finset ℕ} {w : ℝ}
    (hA : ∀ q∈A,w≤(q:ℝ)) (hB : ∀ q∈B,(q:ℝ)<w)
    {p : ℕ} (hp : p∈B) :
    (A∪B).filter (fun q=>p≤q)=A∪B.filter (fun q=>p≤q) := by
  ext q
  simp only [Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨hq,hpq⟩
    exact hq.elim Or.inl (fun hq=>Or.inr ⟨hq,hpq⟩)
  · rintro (hq|⟨hq,hpq⟩)
    · refine ⟨Or.inl hq,?_⟩
      have h : (p:ℝ)<q := (hB p hp).trans_le (hA q hq)
      exact_mod_cast h.le
    · exact ⟨Or.inr hq,hpq⟩

theorem separated_disjoint {A B : Finset ℕ} {w : ℝ}
    (hA : ∀ q∈A,w≤(q:ℝ)) (hB : ∀ q∈B,(q:ℝ)<w) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro p hpA hpB
  exact (not_lt_of_ge (hA p hpA)) (hB p hpB)

end
end ImbalancedChen.P5Z.OriginalOrdinaryConditionalPrefix

namespace ImbalancedChen.P5Z.OriginalOrdinaryResidualArithmeticFactor

noncomputable section
open OriginalOrdinaryBetaRegroup
open scoped Classical

/-- Separation determines support exactly, even for nonsquarefree factors.
This is the reason no omitted or repeated-prime row can survive the split. -/
theorem separated_support_iff {N cap e d : ℕ} {w Z : ℝ}
    (hwZ : w≤Z) (he : SmallPrimeSupportedAt w e) (hd : RoughPrimeSupportedAt w d) :
    e*d∈actualSmallRosserSupport N cap Z ↔
      e∈actualSmallRosserSupport N cap w ∧ d∈roughSupport N cap w Z := by
  rw [nativeSupport_eq_products N cap hwZ]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,hprod⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hp : (a,b)=(e,d) := smallRough_factorization_unique
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
      (roughSupport_rough hb) he hd hprod
    have haeq : a=e := congrArg Prod.fst hp
    have hbeq : b=d := congrArg Prod.snd hp
    exact ⟨by simpa only [haeq] using ha,by simpa only [hbeq] using hb⟩
  · rintro ⟨he,hd⟩
    exact Finset.mem_image.mpr ⟨(e,d),Finset.mem_product.mpr ⟨he,hd⟩,rfl⟩

theorem redundant_cutoff_factor {c r u v : Prop}
    [Decidable c] [Decidable r] [Decidable u] [Decidable v]
    (h : c → r) (a b : ℝ) :
    (if c ∧ u ∧ v then a * b else 0) =
      (if r ∧ u then a else 0) * (if c ∧ v then b else 0) := by
  by_cases hc : c
  · have hr := h hc
    by_cases hu : u <;> by_cases hv : v <;> simp [hc,hr,hu,hv]
  · simp [hc]

end
end ImbalancedChen.P5Z.OriginalOrdinaryResidualArithmeticFactor
