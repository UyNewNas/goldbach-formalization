import ImbalancedChen.P2EnhancedLiteralSieveError

/-!
The four types of count in the twenty-one terms use the literal
rough cofactor, at the original cutoff and with the original labels.
-/

namespace ImbalancedChen.P2EnhancedLiteralTwentyOneTerms

noncomputable section

open Finset Wu2008DoubleSieve
open P2EnhancedLiteralSieveError P2EnhancedOrderedReciprocalBudget
open P2EnhancedPrefixMaskDefect P2EnhancedTwentyOneQuotientFinite
open scoped Classical

private theorem source_eq_residual (N d a : ℕ) (z : ℝ) (ha : Sifted (d * N) a z) :
    (sourceSieveCarrier N (d * a) (d * N) z) = sieveCarrier N (d * a) (d * N) z := by
  have hd : Sifted (d * N) d z := by
    intro q hq hqM _ hqd
    exact (hq.coprime_iff_not_dvd.mp hqM) (hqd.trans (dvd_mul_right d N))
  rw [sourceSieveCarrier_eq_ite, if_pos ((sifted_mul_iff _ _ _ _).mpr ⟨hd, ha⟩)]

theorem literal_base_difference {N d : ℕ} {eta z : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta) :
    |(sourceSieveCount N d (d * N) z : ℝ) - literalCount N d z| ≤
      (exceptionalOutputs N d).card := by
  have h := masked_tuple_sum_difference (d := d) (r := 0)
    ({()} : Finset Unit) (fun _ j => Fin.elim0 j) (fun _ => 1) (fun _ => z)
    hN he hd heta (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ _ j => Fin.elim0 j)
  simpa only [sum_singleton, mul_one, Fin.forall_fin_zero, if_true, pow_zero, one_mul,
    sourceSieveCount, Int.cast_natCast, (source_double_sieve_carriers N d z).1] using h

def literalSingle (N d : ℕ) (a u : ℝ) : ℝ :=
  ∑ q ∈ primeWindow 1 a u, literalCount N (d * q) a

theorem literal_single_difference {N d : ℕ} {eta a u : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hcut : (N : ℝ) ^ eta ≤ a) :
    |fourthRowMotherSingle N d N a u - literalSingle N d a u| ≤
      (1 / eta) * (exceptionalOutputs N d).card := by
  let X := primeWindow 1 a u
  have h := masked_tuple_sum_difference (r := 1) (d := d) X (fun q _ => q) id
    (fun _ => a) hN he hd heta (fun _ _ _ _ h => congrFun h 0)
    (fun q hq _ => ⟨(mem_primeWindow.mp hq).1, dvd_refl q,
      hcut.trans (mem_primeWindow.mp hq).2.2.1⟩)
  have hX : X.filter (fun q => q.Coprime N) = primeWindow N a u := by
    ext q
    simp only [X, mem_filter, mem_primeWindow]
    have hc := Nat.coprime_one_right q
    tauto
  simp only [Fin.forall_fin_one, id_eq, pow_one] at h
  rw [← sum_filter, hX] at h
  have hs : (∑ q ∈ primeWindow N a u, ((sieveCarrier N (d * q) (d * N) a).card : ℝ)) =
      fourthRowMotherSingle N d N a u := by
    unfold fourthRowMotherSingle
    apply sum_congr rfl
    intro q hq
    obtain ⟨hp, _, ha, _⟩ := mem_primeWindow.mp hq
    simp only [sourceSieveCount, Int.cast_natCast, source_eq_residual N d q a
      (sifted_prime_of_le hp ha)]
  rw [hs] at h
  exact h

def literalPair (N d : ℕ) (a u v w : ℝ) : ℝ :=
  ∑ q ∈ primeWindow 1 v w, ∑ p ∈ primeWindow 1 a u,
    if p < q then literalCount N (d * p * q) a else 0

theorem literal_pair_difference {N d : ℕ} {eta a u v w : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hcut : (N : ℝ) ^ eta ≤ a) (hav : a ≤ v) :
    |fourthRowMotherPair N d N a u v w - literalPair N d a u v w| ≤
      (1 / eta) ^ 2 * (exceptionalOutputs N d).card := by
  let X := (primeWindow 1 v w ×ˢ primeWindow 1 a u).filter
    (fun pq : ℕ × ℕ => pq.2 < pq.1)
  let t : (ℕ × ℕ) → Fin 2 → ℕ := fun pq j => if j = 0 then pq.2 else pq.1
  have ht (pq : ℕ × ℕ) (hq : pq ∈ X) :
      pq.1 ∈ primeWindow 1 v w ∧ pq.2 ∈ primeWindow 1 a u :=
    mem_product.mp (mem_filter.mp hq).1
  have h := masked_tuple_sum_difference (d := d) X t (fun pq => pq.2 * pq.1)
    (fun _ => a) hN he hd heta
    (by
      intro p hp q hq heq
      exact Prod.ext (by simpa [t] using congrFun heq 1)
        (by simpa [t] using congrFun heq 0))
    (by
      intro pq hpq
      obtain ⟨hq, hp⟩ := ht pq hpq
      obtain ⟨hp', _, hpa, _⟩ := mem_primeWindow.mp hp
      obtain ⟨hq', _, hqv, _⟩ := mem_primeWindow.mp hq
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.forall_fin_two]
      dsimp only [t]
      rw [if_pos rfl, if_neg h10]
      exact ⟨⟨hp', dvd_mul_right _ _, hcut.trans hpa⟩,
        ⟨hq', dvd_mul_left _ _, hcut.trans (hav.trans hqv)⟩⟩)
  have hX : X.filter (fun pq => ∀ j, (t pq j).Coprime N) =
      (primeWindow N v w ×ˢ primeWindow N a u).filter (fun pq : ℕ × ℕ => pq.2 < pq.1) := by
    ext pq
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [X, t, Fin.forall_fin_two, if_true, if_neg h10,
      mem_filter, mem_product, mem_primeWindow]
    have h1 := Nat.coprime_one_right pq.1
    have h2 := Nat.coprime_one_right pq.2
    tauto
  rw [← sum_filter, hX] at h
  have hs : (∑ pq ∈ (primeWindow N v w ×ˢ primeWindow N a u).filter
        (fun pq : ℕ × ℕ => pq.2 < pq.1),
        ((sieveCarrier N (d * (pq.2 * pq.1)) (d * N) a).card : ℝ)) =
      fourthRowMotherPair N d N a u v w := by
    unfold fourthRowMotherPair
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro p hp
    obtain ⟨hp', _, hpa, _⟩ := mem_primeWindow.mp hp
    obtain ⟨hq', _, hqv, _⟩ := mem_primeWindow.mp hq
    have hprod := (sifted_mul_iff (d * N) p q a).mpr
      ⟨sifted_prime_of_le hp' hpa, sifted_prime_of_le hq' (hav.trans hqv)⟩
    simp only [sourceSieveCount, Int.cast_natCast, mul_assoc d p q,
      source_eq_residual N d (p * q) a hprod]
  have hl : (∑ pq ∈ X, literalCount N (d * (pq.2 * pq.1)) a) =
      literalPair N d a u v w := by
    simp only [X, literalPair, sum_filter, sum_product, mul_assoc]
  rwa [hs, hl] at h

def literalWord (N d : ℕ) (a b c e f : ℝ) (cs : List ℕ) : ℝ :=
  ∑ l ∈ secondFunctionalMotherTuples (primeWindow 1 a f) cs.length,
    if l.map (secondFunctionalMotherColour b c e) = cs then
      literalCount N (d * l.prod) (l.getD (l.length - 2) 0) else 0

theorem literal_word_difference {N d : ℕ} {eta a b c e f : ℝ} (cs : List ℕ)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hcut : (N : ℝ) ^ eta ≤ a) :
    |quotientPrefixTerm N d N a b c e f cs - literalWord N d a b c e f cs| ≤
      (1 / eta) ^ cs.length * (exceptionalOutputs N d).card := by
  let P := primeWindow 1 a f
  let X := (secondFunctionalMotherTuples P cs.length).filter
    (fun l => l.map (secondFunctionalMotherColour b c e) = cs)
  let t := coordinates cs.length
  have h := masked_tuple_sum_difference (d := d) X t List.prod
    (fun l => l.getD (l.length - 2) 0) hN he hd heta
    (by
      intro l hl l' hl' heq
      have hsub := (tupleEmbedding P cs.length).injective
        (show tupleEmbedding P cs.length ⟨l, (mem_filter.mp hl).1⟩ =
          tupleEmbedding P cs.length ⟨l', (mem_filter.mp hl').1⟩ from
            funext fun j => Subtype.ext (congrFun heq j))
      exact congrArg Subtype.val hsub)
    (by
      intro l hl j
      have hp := (tupleEmbedding P cs.length ⟨l, (mem_filter.mp hl).1⟩ j).property
      change t l j ∈ primeWindow 1 a f at hp
      obtain ⟨hp', _, hap, _⟩ := mem_primeWindow.mp hp
      have hlen := ((secondFunctionalMother_tuple_mem P cs.length l).mp
        (mem_filter.mp hl).1).1
      have hj : j.val < l.length := by simpa only [hlen] using j.isLt
      have hm : t l j ∈ l := by
        change l.getD j.val 0 ∈ l
        simpa only [List.getD_eq_getElem _ _ hj] using (List.getElem_mem hj)
      exact ⟨hp', List.dvd_prod hm, hcut.trans hap⟩)
  have hX : X.filter (fun l => ∀ j, (t l j).Coprime N) =
      (secondFunctionalMotherTuples (primeWindow N a f) cs.length).filter
        (fun l => l.map (secondFunctionalMotherColour b c e) = cs) := by
    ext l
    simp only [X, mem_filter, secondFunctionalMother_tuple_mem]
    constructor
    · rintro ⟨⟨⟨hlen, hord, hmem⟩, hcol⟩, hc⟩
      refine ⟨⟨hlen, hord, ?_⟩, hcol⟩
      intro p hp
      obtain ⟨hp', _, ha, hf⟩ := mem_primeWindow.mp (hmem p hp)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hcoord := hc ⟨j, by simpa only [hlen] using hj⟩
      change (l.getD j 0).Coprime N at hcoord
      rw [List.getD_eq_getElem _ _ hj] at hcoord
      exact mem_primeWindow.mpr ⟨hp', hcoord, ha, hf⟩
    · rintro ⟨⟨hlen, hord, hmem⟩, hcol⟩
      refine ⟨⟨⟨hlen, hord, ?_⟩, hcol⟩, ?_⟩
      · intro p hp
        obtain ⟨hp', _, ha, hf⟩ := mem_primeWindow.mp (hmem p hp)
        exact mem_primeWindow.mpr ⟨hp', Nat.coprime_one_right _, ha, hf⟩
      · intro j
        have hj : j.val < l.length := by simpa only [hlen] using j.isLt
        change (l.getD j.val 0).Coprime N
        rw [List.getD_eq_getElem _ _ hj]
        exact (mem_primeWindow.mp (hmem _ (List.getElem_mem hj))).2.1
  rw [← sum_filter, hX] at h
  simpa only [X, sum_filter, quotientPrefixTerm, quotientCarrier, literalWord] using h

end

end ImbalancedChen.P2EnhancedLiteralTwentyOneTerms
