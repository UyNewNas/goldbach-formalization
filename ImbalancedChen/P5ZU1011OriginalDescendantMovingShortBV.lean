import ImbalancedChen.P2EnhancedSingletonSignedShort
import ImbalancedChen.ActualSmallRoughAttachment
import ImbalancedChen.FinitePrimeGeometryCore

/-! F086, four original feedback rounds only.
Each label retains the initial four prime slots, all ordered feedback
pairs and their window choices, and the current Gamma7/Gamma8 pair.
The last two slots are the current pair, in smaller/larger order.
The coefficient is the original attached moving upper coefficient
(ordinaryRetainOdd R = ordinaryParityRosserPolicy false R false).
No long-modulus cancellation is claimed here. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section
open Classical Finset Filter Wu2008DoubleSieve
open scoped BigOperators Topology
open P2EnhancedSingletonSignedAP (largePrimeDivisors_card_le)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

set_option maxHeartbeats 1000000 in
/-- Short-modulus payment for the exact moving attached coefficient on
a finite collection of fully labelled depth-k occurrences. The caller
must enumerate the actual seven-window histories without losing their
multiplicities; the tag has 7^k possible histories and two current
windows. No assumption of pointwise AP cancellation is needed. -/
theorem exists_descendant_moving_short_BV (k : Fin 5) :
    ∃ X C : ℝ, 0 < X ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (Q beta : ℝ)
        (E : Finset (Fin (2 * 7^k.val) × (Fin (6+2*k.val) → ℕ))),
        let e : ℝ := (417 / (5000 * 5^4 : ℝ)) / (227/50)
        let m := fun j : Fin (2 * 7^k.val) × (Fin (6+2*k.val) → ℕ) => ∏ i, j.2 i
        let R := fun j => Q / (m j : ℝ)
        let z := fun j => min (j.2 ⟨4+2*k.val, by omega⟩ : ℝ) ((R j)^(1/2:ℝ))
        let w := (N:ℝ)^(beta^2)
        let L := (N:ℝ)^beta
        let A := fun j => actualSmallRoughModuli (ordinaryParityRosserPolicy false (R j) false) N N w (z j)
        let rho := fun j => actualSmallRoughRho (ordinaryParityRosserPolicy false (R j) false) N N w (z j) L
        (∀ j ∈ E, ∀ i, (j.2 i).Prime ∧ (N:ℝ)^e ≤ (j.2 i:ℝ)) →
        (∀ j ∈ E, (m j).Coprime N) →
        |∑ j ∈ E, ∑ d ∈ A j,
          if m j*d ≤ panModulusCutoff N X then rho j d * primeAPError N (m j*d) N else 0| ≤
          C * (N:ℝ) / Real.log (N:ℝ)^(3:ℝ) := by
  let e : ℝ := (417 / (5000 * 5^4 : ℝ)) / (227/50)
  have he : 0 < e := by norm_num [e]
  obtain ⟨X,hX,K,hK,hBV⟩ := richert418 (3:ℝ) (by norm_num)
  let M : ℝ := ((2 * 7^k.val * ⌊1/e⌋₊ ^ (6+2*k.val) : ℕ) : ℝ) + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨X,M*K,hX,mul_pos hM hK,?_⟩
  filter_upwards [hBV,eventually_ge_atTop (2:ℕ),
    hlogTop.eventually (eventually_ge_atTop (1:ℝ))] with N hBVN hN2 hlog
  intro Q beta E e' m R z w L A rho hprime hcop
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  let x := panModulusCutoff N X
  have hxN : x ≤ N := by
    have hp : (N : ℝ) ^ (1/2 : ℝ) ≤ (N : ℝ) := by
      calc
        _ ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
        _ = _ := Real.rpow_one _
    apply Nat.floor_le_of_le
    exact (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.one_le_rpow hlog hX.le)).trans hp
  let B := E.sigma A
  let mod (j : Σ _ : Fin (2*7^k.val) × (Fin (6+2*k.val) → ℕ), ℕ) : ℕ := m j.1*j.2
  let S := B.filter (fun j => mod j ≤ x)
  let T := S.image mod
  let f (j : Σ _ : Fin (2*7^k.val) × (Fin (6+2*k.val) → ℕ), ℕ) : ℝ := rho j.1 j.2 * primeAPError N (mod j) N
  have hbase (j : Fin (2*7^k.val) × (Fin (6+2*k.val) → ℕ)) (hj : j ∈ E) :
      0 < m j := Finset.prod_pos (fun i _ => (hprime j hj i).1.pos)
  have hmod (q : ℕ) (hq : q ∈ T) : 0 < q ∧ q ≤ x ∧ q.Coprime N := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    obtain ⟨hjB,hjx⟩ := mem_filter.mp hj
    obtain ⟨hjE,hjA⟩ := mem_sigma.mp hjB
    have hd := actualSmallRoughModuli_squarefree
      (ordinaryParityRosserPolicy false (R j.1) false) N N w (z j.1) hjA
    have hc := actualSmallRoughModuli_coprime_target
      (ordinaryParityRosserPolicy false (R j.1) false) N N w (z j.1) hjA
    exact ⟨Nat.mul_pos (hbase _ hjE) (Nat.pos_of_ne_zero hd.ne_zero),hjx,
      (hcop _ hjE).mul_left hc⟩
  have hfibre (q : ℕ) (hq : q ∈ T) :
      ((S.filter (fun j => mod j = q)).card : ℝ) ≤ M := by
    let F := S.filter (fun j => mod j = q)
    let P := q.primeFactors.filter (fun p : ℕ => (N:ℝ)^e ≤ (p:ℝ))
    have hE (j : F) : j.val.1 ∈ E :=
      (mem_sigma.mp (mem_filter.mp (mem_filter.mp j.property).1).1).1
    have hfull (j : F) : m j.val.1*j.val.2 = q := (mem_filter.mp j.property).2
    have hslot (j : F) (i : Fin (6+2*k.val)) : j.val.1.2 i ∈ P := by
      obtain ⟨hp,hlo⟩ := hprime _ (hE j) i
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,?_,(hmod q hq).1.ne'⟩,?_⟩
      · rw [← hfull j]
        exact (dvd_prod_of_mem j.val.1.2 (mem_univ i)).trans (dvd_mul_right _ _)
      · exact hlo
    let enc : F → Fin (2*7^k.val) × (Fin (6+2*k.val) → P) :=
      fun j => ⟨j.val.1.1,fun i => ⟨j.val.1.2 i,hslot j i⟩⟩
    have hinj : Function.Injective enc := by
      intro j l h
      have htag : j.val.1.1 = l.val.1.1 := congrArg (fun a : Fin (2*7^k.val) × (Fin (6+2*k.val) → P) => a.1) h
      have hslots : j.val.1.2 = l.val.1.2 := by
        funext i
        exact congrArg (fun a : Fin (2*7^k.val) × (Fin (6+2*k.val) → P) => (a.2 i).val) h
      have hj : j.val.1 = l.val.1 := Prod.ext htag hslots
      have hd : j.val.2 = l.val.2 := by
        apply Nat.eq_of_mul_eq_mul_left (hbase _ (hE j))
        rw [hfull j,hj,hfull l]
      exact Subtype.ext (Sigma.ext hj (heq_of_eq hd))
    have hcard : F.card ≤ (2*7^k.val) * P.card^(6+2*k.val) := by
      simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_pi_const,Fintype.card_coe] using
        Fintype.card_le_of_injective enc hinj
    have hP := largePrimeDivisors_card_le hN (hmod q hq).1 ((hmod q hq).2.1.trans hxN) he
    have hF := hcard.trans (Nat.mul_le_mul_left (2*7^k.val) (Nat.pow_le_pow_left hP _))
    change (F.card : ℝ) ≤ M
    exact (show (F.card:ℝ) ≤ ((2*7^k.val*⌊1/e⌋₊^(6+2*k.val):ℕ):ℝ) by exact_mod_cast hF).trans
      (le_add_of_nonneg_right zero_le_one)
  have hsum : (∑ j ∈ S, f j) =
      ∑ j ∈ E, ∑ d ∈ A j, if m j*d ≤ x then rho j d*primeAPError N (m j*d) N else 0 := by
    simp only [S,sum_filter,B,sum_sigma,f,mod]
  change |∑ j ∈ E, ∑ d ∈ A j, if m j*d ≤ x then rho j d*primeAPError N (m j*d) N else 0| ≤ _
  rw [← hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := mod)
    (fun j hj => mem_image_of_mem _ hj) (fun j => |f j|)]
  calc
    _ ≤ ∑ q ∈ T, M*primeAPPrefixMaxError N q := by
      apply sum_le_sum
      intro q hq
      let F := S.filter (fun j => mod j = q)
      have hcoeff : (∑ j ∈ F, |rho j.1 j.2|) ≤ M := by
        calc
          _ ≤ ∑ _j ∈ F,(1:ℝ) := sum_le_sum (fun j _ =>
            actualSmallRoughRho_abs_le_one (ordinaryParityRosserPolicy false (R j.1) false)
              N N w (z j.1) L j.2)
          _ = (F.card:ℝ) := by simp
          _ ≤ M := hfibre q hq
      have heq : (∑ j ∈ F, |f j|) =
          (∑ j ∈ F,|rho j.1 j.2|)*|primeAPError N q N| := by
        rw [sum_mul]
        exact sum_congr rfl (fun j hj => by simp only [f,abs_mul,(mem_filter.mp hj).2])
      change (∑ j ∈ F, |f j|) ≤ _
      rw [heq]
      exact mul_le_mul hcoeff
        (abs_primeAPError_le_prefix N q hN2 (hmod q hq).1 (hmod q hq).2.2.symm)
        (abs_nonneg _) hM.le
    _ ≤ M * ∑ q ∈ Icc 1 x,primeAPPrefixMaxError N q := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (fun q hq => mem_Icc.mpr ⟨(hmod q hq).1,(hmod q hq).2.1⟩)
        (fun q _ _ => primeAPPrefixMaxError_nonneg N q)) hM.le
    _ ≤ M*(K*(N:ℝ)/Real.log (N:ℝ)^(3:ℝ)) :=
      mul_le_mul_of_nonneg_left (hBVN hN2) hM.le
    _ = _ := by ring

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
