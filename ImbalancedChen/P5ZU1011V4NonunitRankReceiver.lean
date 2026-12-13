import ImbalancedChen.P5ZU1011V4MarkedProductBound
import ImbalancedChen.P5U6ManuscriptSwitchedPositive

/-! F086 V4: same nonunit labels in the original rank-indexed prime-word
receiver. Only the elementary auxiliary costs are paid here; the
physical coefficient density and signed PP remain separate obligations.
SOURCE_ONLY pending strict compilation and kernel replay. -/
namespace ImbalancedChen.P5U1011JointOverlap
noncomputable section
open Classical Filter Topology
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
open Wu2008DoubleSieve
open P5U6CausalLevelGeometry
  (manuscript_marked_word_rank_product_sum eventually_marked_switch_auxiliary_costs)

theorem markedFactors_admitted {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E)
    {l : Σ _ : Label, ℕ} (hl : l ∈ unsiftedNonunitLabels N S) :
    (markedFactors l).prod < N ∧
    (∀ p ∈ markedFactors l, p.Prime ∧ (N : ℝ)^(417/5000 : ℝ) ≤ (p : ℝ)) ∧
    (markedFactors l).length ≤ 11 := by
  obtain ⟨ht,hq⟩ := Finset.mem_sigma.mp hl
  obtain ⟨_,hq1,hprod,hr⟩ := Finset.mem_filter.mp hq
  obtain ⟨h1,h2,h3,h4,h12,h23,h34⟩ := joint_carrier_order (hS ht)
  have ha := (joint_band_and_mask (hS ht)).1
  have hb : (N : ℝ)^(417/5000 : ℝ) ≤ (l.1.1.2 : ℝ) :=
    ha.trans (by exact_mod_cast h12.le)
  have hc : (N : ℝ)^(417/5000 : ℝ) ≤ (l.1.2.1 : ℝ) :=
    hb.trans (by exact_mod_cast h23.le)
  have hd : (N : ℝ)^(417/5000 : ℝ) ≤ (l.1.2.2 : ℝ) :=
    hc.trans (by exact_mod_cast h34.le)
  refine ⟨?_,?_,?_⟩
  · have hp := (markedFactors_perm hS hl).prod_eq
    have hpos : markedNonunitProduct l ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (joint_multiplier_pos (hS ht)) (by omega))
    rw [Nat.prod_primeFactorsList hpos] at hp
    exact hp.trans_lt (markedNonunitProduct_lt hl)
  · intro p hp
    simp only [markedFactors,List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hp
    · exact ⟨(mem_chenAdditivePrimeCarrier.mp h1).2.1,ha⟩
    · exact ⟨(mem_chenAdditivePrimeCarrier.mp h2).2.1,hb⟩
    · exact ⟨(mem_chenAdditivePrimeCarrier.mp h3).2.1,hc⟩
    · exact ⟨(mem_chenAdditivePrimeCarrier.mp h4).2.1,hd⟩
    · have hp' := Nat.prime_of_mem_primeFactorsList hp
      exact ⟨hp',hb.trans (hr p hp' (Nat.dvd_of_mem_primeFactorsList hp))⟩
  · rw [(markedFactors_perm hS hl).length_eq]
    exact markedNonunitProduct_rank_le hN hS hl

theorem markedFactors_injOn (N : ℕ) (S : Finset Label) :
    Set.InjOn markedFactors (↑(unsiftedNonunitLabels N S) : Set (Σ _ : Label, ℕ)) := by
  rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,q⟩ hq ⟨⟨⟨a',b'⟩,⟨c',d'⟩⟩,r⟩ hr he
  obtain ⟨_,hq'⟩ := Finset.mem_sigma.mp hq
  obtain ⟨_,hr'⟩ := Finset.mem_sigma.mp hr
  have hq0 : q ≠ 0 := by have h := (Finset.mem_filter.mp hq').2.1; omega
  have hr0 : r ≠ 0 := by have h := (Finset.mem_filter.mp hr').2.1; omega
  change a :: b :: c :: d :: q.primeFactorsList =
    a' :: b' :: c' :: d' :: r.primeFactorsList at he
  simp only [List.cons.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl,htail⟩ := he
  have h := congrArg List.prod htail
  rw [Nat.prod_primeFactorsList hq0,Nat.prod_primeFactorsList hr0] at h
  subst r
  rfl

def nonunitRankWeight (N : ℕ) (S : Finset Label) (k : ℕ)
    (u : Fin k → Fin (N+1)) : ℝ :=
  if ∃ l ∈ unsiftedNonunitLabels N S, markedFactors l = List.ofFn (fun i => (u i).val)
  then 1 else 0

theorem nonunitRankWeight_support {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E)
    {k : ℕ} {u : Fin k → Fin (N+1)} (hu : nonunitRankWeight N S k u ≠ 0) :
    nonunitRankWeight N S k u = 1 ∧ Part3.labelledProduct u < N ∧
    (∀ i, (u i).val.Prime ∧ (N : ℝ)^(417/5000 : ℝ) ≤ ((u i).val : ℝ)) ∧ k ≤ 11 := by
  unfold nonunitRankWeight at hu ⊢
  split_ifs with h
  · obtain ⟨l,hl,hw⟩ := h
    obtain ⟨hp,hs,hk⟩ := markedFactors_admitted hN hS hl
    rw [hw,List.prod_ofFn] at hp
    rw [hw,List.length_ofFn] at hk
    exact ⟨rfl,hp,fun i => hs _ (hw.symm ▸ List.mem_ofFn.mpr ⟨i,rfl⟩),hk⟩
  · exact (hu (if_neg h)).elim

theorem nonunitRankWeight_product_sum {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.range 12, ∑ u ∈ Part3.labelledPrimeTuples k N,
      nonunitRankWeight N S k u * F (Part3.labelledProduct u)) =
      ∑ l ∈ unsiftedNonunitLabels N S, F (markedNonunitProduct l) := by
  have hrank (k : ℕ) :
      (∑ u ∈ Part3.labelledPrimeTuples k N,
        nonunitRankWeight N S k u * F (Part3.labelledProduct u)) =
      ∑ l ∈ (unsiftedNonunitLabels N S).filter (fun l => (markedFactors l).length = k),
        F (markedFactors l).prod :=
    manuscript_marked_word_rank_product_sum _ markedFactors F
      (fun _ hl => (markedFactors_admitted hN hS hl).1)
      (fun _ hl p hp => ((markedFactors_admitted hN hS hl).2.1 p hp).1)
      (markedFactors_injOn N S)
  simp only [hrank]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ hl => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (markedFactors_admitted hN hS hl).2.2))]
  apply Finset.sum_congr rfl
  intro l hl
  have hp := (markedFactors_perm hS hl).prod_eq
  obtain ⟨ht,hq⟩ := Finset.mem_sigma.mp hl
  have hq1 := (Finset.mem_filter.mp hq).2.1
  have hpos : markedNonunitProduct l ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (joint_multiplier_pos (hS ht)) (by omega))
  rw [Nat.prod_primeFactorsList hpos] at hp
  exact congrArg F hp

theorem eventually_nonunitRank_auxiliary_costs
    (E : ℕ → ℕ × ℕ → Prop) (S : ℕ → Finset Label)
    (hS : ∀ N, S N ⊆ jointSelector N (E N))
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ, ∀ rho : ℕ → ℝ,
      Q ⊆ Finset.Icc 1 N → (∀ q ∈ Q, |rho q| ≤ 1) →
      (∑ k ∈ Finset.range 12,
        (|p5z_labelledCoprimeCorrection (Part3.labelledPrimeTuples k N)
          Part3.labelledProduct (nonunitRankWeight N (S N) k) Q rho| +
        p5z_labelledSmallPrimeMass (Part3.labelledPrimeTuples k N)
          Part3.labelledProduct (nonunitRankWeight N (S N) k) N
          ⌈(N : ℝ)^thirdPrefixRho⌉₊)) ≤ epsilon * singularNormalization N := by
  have hd : 0 < epsilon / 12 := by positivity
  have haux := (eventually_all_finset (Finset.range 12)).mpr (fun k _ =>
    eventually_marked_switch_auxiliary_costs k
      (fun N => nonunitRankWeight N (S N) k) (417/5000) (epsilon/12)
      (by norm_num) hd
      (fun N u => by unfold nonunitRankWeight; split_ifs <;> norm_num)
      (fun N hN u hu =>
        ⟨(nonunitRankWeight_support hN (hS N) hu).2.1,
          (nonunitRankWeight_support hN (hS N) hu).2.2.1⟩))
  filter_upwards [haux] with N hN Q rho hQ hrho
  calc
    _ ≤ ∑ _k ∈ Finset.range 12, (epsilon/12) * singularNormalization N :=
      Finset.sum_le_sum (fun k hk => hN k hk Q rho hQ hrho)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring

end
end ImbalancedChen.P5U1011JointOverlap
