import ImbalancedChen.P5ZU1011OriginalDescendantMovingShortBV
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

open Classical Finset
noncomputable section
open Filter Wu2008DoubleSieve
open scoped Topology
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open scoped BigOperators

private abbrev MovingParent (k : Fin 5) :=
  Fin (7^k.val) × (Fin (4+2*k.val) → ℕ)

private def movingSlots {k : Fin 5} (u : Fin (4+2*k.val) → ℕ) (p : ℕ × ℕ) :
    Fin (6+2*k.val) → ℕ :=
  fun i => Fin.append u ![p.1,p.2] (Fin.cast (by omega) i)

private theorem movingSlots_left {k : Fin 5} (u : Fin (4+2*k.val) → ℕ)
    (p : ℕ × ℕ) (i : Fin (4+2*k.val)) :
    movingSlots u p (Fin.cast (by omega) (Fin.castAdd 2 i)) = u i := by
  simp [movingSlots, Fin.append_left]

private theorem movingSlots_right {k : Fin 5} (u : Fin (4+2*k.val) → ℕ)
    (p : ℕ × ℕ) (i : Fin 2) :
    movingSlots u p (Fin.cast (by omega) (Fin.natAdd (4+2*k.val) i)) = ![p.1,p.2] i := by
  simp [movingSlots, Fin.append_right]

private theorem movingSlots_first_inserted {k : Fin 5} (u : Fin (4+2*k.val) → ℕ)
    (p : ℕ × ℕ) :
    movingSlots u p ⟨4+2*k.val, by omega⟩ = p.1 := by
  have h := movingSlots_right u p (0 : Fin 2)
  exact h

private theorem movingSlots_prod {k : Fin 5} (u : Fin (4+2*k.val) → ℕ)
    (p : ℕ × ℕ) :
    ∏ i, movingSlots u p i = (∏ i, u i)*p.1*p.2 := by
  calc
    (∏ i, movingSlots u p i) =
        ∏ i : Fin ((4+2*k.val)+2), Fin.append u ![p.1,p.2] i := by
      apply Fintype.prod_equiv (finCongr (by omega))
      intro i
      rfl
    _ = _ := by
      rw [Fin.prod_univ_add]
      simp [Fin.append_left, Fin.append_right, Fin.prod_univ_two, mul_assoc]

private theorem movingSlots_all {k : Fin 5} (u : Fin (4+2*k.val) → ℕ)
    (p : ℕ × ℕ) (P : ℕ → Prop) (hu : ∀ i, P (u i))
    (h1 : P p.1) (h2 : P p.2) : ∀ i, P (movingSlots u p i) := by
  have hh (i : Fin ((4+2*k.val)+2)) : P (Fin.append u ![p.1,p.2] i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact hu j
    · intro j
      rw [Fin.append_right]
      fin_cases j <;> assumption
  intro i
  exact hh _

private def movingLabelEmbedding (k : Fin 5) :
    (Σ _ : MovingParent k × Fin 2, ℕ × ℕ) ↪
      (Fin (2*7^k.val) × (Fin (6+2*k.val) → ℕ)) :=
  ⟨fun a => (finProdFinEquiv (a.1.2, a.1.1.1), movingSlots a.1.1.2 a.2), by
    intro a b hab
    have ht := finProdFinEquiv.injective (congrArg Prod.fst hab)
    have hs := congrArg Prod.snd hab
    have hu : a.1.1.2 = b.1.1.2 := by
      funext i
      simpa only [movingSlots_left] using congrFun hs (Fin.cast (by omega) (Fin.castAdd 2 i))
    have hp1 : a.2.1 = b.2.1 := by
      simpa only [movingSlots_first_inserted] using congrFun hs ⟨4+2*k.val, by omega⟩
    have hp2 : a.2.2 = b.2.2 := by
      have hh := congrFun hs (Fin.cast (by omega) (Fin.natAdd (4+2*k.val) (1 : Fin 2)))
      simpa only [movingSlots_right, Matrix.cons_val_one, Matrix.cons_val_zero] using hh
    have ha : a.1 = b.1 :=
      Prod.ext (Prod.ext (congrArg Prod.snd ht) hu) (congrArg Prod.fst ht)
    exact Sigma.ext ha (heq_of_eq (Prod.ext hp1 hp2))⟩


set_option maxHeartbeats 1000000 in
/-- Short BV on the nested labelled moving-pair sum at one of the four
original feedback depths. The retained window W is consumed without
collapsing parents with equal products, or collapsing the two windows.
The actual caller supplies the original retained complement and the
already required prime floor and coprimality on its occurrences. -/
theorem exists_descendant_moving_short_BV_on_parent_labels (k : Fin 5) :
    ∃ X C : ℝ, 0 < X ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (Q beta : ℝ)
        (E : Finset (Fin (7^k.val) × (Fin (4+2*k.val) → ℕ)))
        (W : ℕ → Fin 2 → Finset (ℕ × ℕ)),
        let e : ℝ := (417 / (5000 * 5^4 : ℝ)) / (227/50)
        let b := fun j : Fin (7^k.val) × (Fin (4+2*k.val) → ℕ) => ∏ i, j.2 i
        let w := (N:ℝ)^(beta^2)
        let L := (N:ℝ)^beta
        (∀ j ∈ E, ∀ i, (j.2 i).Prime ∧ (N:ℝ)^e ≤ (j.2 i:ℝ)) →
        (∀ j ∈ E, (b j).Coprime N) →
        (∀ j ∈ E, ∀ i : Fin 2, ∀ p ∈ W (b j) i,
          ((p.1.Prime ∧ (N:ℝ)^e ≤ (p.1:ℝ)) ∧ p.1.Coprime N) ∧
          ((p.2.Prime ∧ (N:ℝ)^e ≤ (p.2:ℝ)) ∧ p.2.Coprime N)) →
        |∑ j ∈ E, ∑ i : Fin 2, ∑ p ∈ W (b j) i,
          let m := b j*p.1*p.2
          let R := Q/(m:ℝ)
          let z := min (p.1:ℝ) (R^(1/2:ℝ))
          ∑ d ∈ actualSmallRoughModuli (ordinaryParityRosserPolicy false R false) N N w z,
            if m*d ≤ panModulusCutoff N X then
              actualSmallRoughRho (ordinaryParityRosserPolicy false R false) N N w z L d *
                primeAPError N (m*d) N else 0| ≤
          C * (N:ℝ) / Real.log (N:ℝ)^(3:ℝ) := by
  obtain ⟨X,C,hX,hC,hBV⟩ := exists_descendant_moving_short_BV k
  refine ⟨X,C,hX,hC,?_⟩
  filter_upwards [hBV] with N hBV
  intro Q beta E W e b w L hparent hcop hpair
  let P : Finset (MovingParent k × Fin 2) := E ×ˢ univ
  let F : MovingParent k × Fin 2 → Finset (ℕ × ℕ) := fun a => W (b a.1) a.2
  let S := P.sigma F
  let Z := S.map (movingLabelEmbedding k)
  have hZprime (j) (hj : j ∈ Z) : ∀ i, (j.2 i).Prime ∧ (N:ℝ)^e ≤ (j.2 i:ℝ) := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    obtain ⟨haP,haF⟩ := mem_sigma.mp ha
    have haE : a.1.1 ∈ E := (mem_product.mp haP).1
    have hp := hpair a.1.1 haE a.1.2 a.2 haF
    exact movingSlots_all a.1.1.2 a.2
      (fun p => p.Prime ∧ (N:ℝ)^e ≤ (p:ℝ))
      (hparent _ haE) hp.1.1 hp.2.1
  have hZcop (j) (hj : j ∈ Z) : (∏ i, j.2 i).Coprime N := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    obtain ⟨haP,haF⟩ := mem_sigma.mp ha
    have haE : a.1.1 ∈ E := (mem_product.mp haP).1
    have hp := hpair a.1.1 haE a.1.2 a.2 haF
    change (∏ i, movingSlots a.1.1.2 a.2 i).Coprime N
    rw [movingSlots_prod]
    exact ((hcop _ haE).mul_left hp.1.2).mul_left hp.2.2
  have h := hBV Q beta Z hZprime hZcop
  have hslots (a : Σ _ : MovingParent k × Fin 2, ℕ × ℕ) :
      (movingLabelEmbedding k a).2 = movingSlots a.1.1.2 a.2 := rfl
  simpa only [Z, S, P, F, sum_map, sum_sigma, sum_product, hslots,
    movingSlots_prod, movingSlots_first_inserted, b] using h

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
