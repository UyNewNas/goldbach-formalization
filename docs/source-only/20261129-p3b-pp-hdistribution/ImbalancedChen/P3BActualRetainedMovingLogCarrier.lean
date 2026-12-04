import ImbalancedChen.P3BActualRetainedMovingFineEndpoints

/-! Exact common-carrier signed sum for the retained Gamma7/Gamma8
moving family. Every moving rough admission test is an affine log gate;
the sign and the small beta weight depend only on the rough rank.
The original retained-pair mask and full physical modulus cut are kept. -/
namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed
noncomputable section
open Classical Finset Wu2008DoubleSieve
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples)
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryBetaRegroup OriginalOrdinaryResidualArithmeticFactor
open P5U1011JointOverlap
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open P2EnhancedTwentyOneSameQWeighted (cutoff)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open private movingChildCutoff movingPair_child_geometry from ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs

/-- On the common squarefree rough carrier, the exact moving-cutoff
admission. The sums over the descending prefix and the total word are
the original upper Rosser tests, not substitutes by full-square tests.
Logs are unnormalized; division by log N is a common positive scale. -/
def retainedMovingRoughLogGate (Q : ℝ) (b : ℕ) (p : ℕ × ℕ) (d : ℕ) : Prop :=
  let L := Real.log Q - Real.log ((b*p.1*p.2:ℕ):ℝ)
  (∀ r ∈ d.primeFactors, Real.log (r:ℝ) < Real.log (p.1:ℝ) ∧
    2*Real.log (r:ℝ) < L) ∧
  (∑ r ∈ d.primeFactors, Real.log (r:ℝ)) < L ∧
  ∀ r ∈ d.primeFactors, ¬ Even ((d.primeFactors.filter (fun s => r ≤ s)).card) →
    (∑ s ∈ d.primeFactors with r ≤ s, Real.log (s:ℝ)) + 2*Real.log (r:ℝ) < L

private theorem rough_product_primeFactors (N : ℕ) (w Z : ℝ) :
    (roughProduct N N w Z).primeFactors = roughPrimeFinset N N w Z := by
  simpa only [roughProduct,id_eq] using
    (Nat.primeFactors_prod (fun r hr => (mem_roughPrimeFinset.mp hr).2.1))

private theorem rough_divisor_gate {N d : ℕ} {w Z : ℝ} (_hZ : Z ≤ (N:ℝ))
    (hd : d∈roughSupport N N w N) :
    d∈roughSupport N N w Z ↔ ∀ r∈d.primeFactors, (r:ℝ) < Z := by
  have hsf := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
    (roughProduct_squarefree N N w N)
  have hsub := Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1
    (roughProduct_squarefree N N w N).ne_zero
  rw [rough_product_primeFactors] at hsub
  constructor
  · intro hz r hr
    have h := Nat.primeFactors_mono (Nat.mem_divisors.mp hz).1
      (roughProduct_squarefree N N w Z).ne_zero hr
    rw [rough_product_primeFactors] at h
    exact (mem_roughPrimeFinset.mp h).2.2.2.2
  · intro hz
    apply Nat.mem_divisors.mpr
    refine ⟨?_,(roughProduct_squarefree N N w Z).ne_zero⟩
    rw [←Nat.prod_primeFactors_of_squarefree hsf]
    unfold roughProduct
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    have h := mem_roughPrimeFinset.mp (hsub hr)
    exact mem_roughPrimeFinset.mpr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hz r hr⟩

private theorem log_prime_product (s : Finset ℕ) (hp : ∀ r∈s,0 < r) :
    Real.log ((∏ r∈s,r:ℕ):ℝ) = ∑ r∈s,Real.log (r:ℝ) := by
  rw [Nat.cast_prod,Real.log_prod]
  intro r hr
  exact (Nat.cast_pos.mpr (hp r hr)).ne'

/-- Exact rough weight, including zero weights and every strict wall.
The common prime carrier is independent of the moving marks. -/
theorem retained_moving_roughWeight_logGate {N b d : ℕ} {Q w : ℝ} {p : ℕ×ℕ}
    (hQ : 0 < Q) (hb : 0 < b) (hp1 : 0 < p.1) (hp2 : 0 < p.2)
    (hzN : movingChildCutoff Q b p ≤ (N:ℝ))
    (hd : d∈roughSupport N N w N) :
    let m := b*p.1*p.2
    let R := Q/(m:ℝ)
    roughWeight N N w (movingChildCutoff Q b p) R d =
      if retainedMovingRoughLogGate Q b p d then (-1:ℝ)^d.primeFactors.card else 0 := by
  intro m R
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hb hp1) hp2
  have hR : 0 < R := div_pos hQ hm
  have hlogR : Real.log R=Real.log Q-Real.log (m:ℝ) := Real.log_div hQ.ne' hm.ne'
  have hsf := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
    (roughProduct_squarefree N N w N)
  have hdpos : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsf.ne_zero)
  have hp (r : ℕ) (hr : r∈d.primeFactors) : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  have hcut (r : ℕ) (hr : r∈d.primeFactors) :
      (r:ℝ) < movingChildCutoff Q b p ↔
      Real.log (r:ℝ) < Real.log (p.1:ℝ) ∧ 2*Real.log (r:ℝ) < Real.log R := by
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (hp r hr)
    have hp' : (0:ℝ) < p.1 := Nat.cast_pos.mpr hp1
    unfold movingChildCutoff
    change (r:ℝ) < min (p.1:ℝ) (R^(1/2:ℝ)) ↔ _
    rw [lt_min_iff,←Real.log_lt_log_iff hr' hp',
      ←Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos hR _),Real.log_rpow hR]
    exact and_congr_right (fun _=>by constructor <;> intro h <;> linarith)
  have htotal : (d:ℝ) < R ↔ (∑ r∈d.primeFactors, Real.log (r:ℝ)) < Real.log R := by
    rw [←Real.log_lt_log_iff hdpos hR]
    conv_lhs => rw [←Nat.prod_primeFactors_of_squarefree hsf,log_prime_product _ hp]
  have hcubes : UpperAdmissibleSet R d.primeFactors ↔
      ∀ r∈d.primeFactors, ¬ Even ((d.primeFactors.filter (fun s=>r ≤ s)).card) →
        (∑ s∈d.primeFactors with r ≤ s,Real.log (s:ℝ))+2*Real.log (r:ℝ) < Real.log R := by
    unfold UpperAdmissibleSet
    apply forall_congr'
    intro r
    apply imp_congr_right
    intro hr
    apply imp_congr_right
    intro hodd
    let F := d.primeFactors.filter (fun s=>r ≤ s)
    have hf (s : ℕ) (hs : s∈F) : 0 < s := hp s (mem_filter.mp hs).1
    have hprod : (0:ℝ) < (∏ s∈F,s:ℕ) := Nat.cast_pos.mpr (Finset.prod_pos (fun s hs=>hf s hs))
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (hp r hr)
    change ((∏ s∈F,s:ℕ):ℝ)*(r:ℝ)^2 < R ↔ _
    rw [←Real.log_lt_log_iff (mul_pos hprod (sq_pos_of_pos hr')) hR,
      Real.log_mul hprod.ne' (pow_ne_zero _ hr'.ne'),Real.log_pow,log_prime_product F hf]
    norm_num only [Nat.cast_ofNat]
    rfl
  have hgate :
      (d∈(roughProduct N N w (movingChildCutoff Q b p)).divisors ∧
        (d:ℝ) < R ∧ UpperAdmissibleSet R d.primeFactors) ↔
      retainedMovingRoughLogGate Q b p d := by
    change (d∈roughSupport N N w (movingChildCutoff Q b p) ∧
      (d:ℝ) < R ∧ UpperAdmissibleSet R d.primeFactors) ↔ _
    have hcutAll :
        (∀ r∈d.primeFactors, (r:ℝ) < movingChildCutoff Q b p) ↔
          (∀ r∈d.primeFactors, Real.log (r:ℝ) < Real.log (p.1:ℝ) ∧
            2*Real.log (r:ℝ) < Real.log R) := by
      exact forall_congr' (fun r => imp_congr_right (hcut r))
    rw [rough_divisor_gate hzN hd,hcutAll,htotal,hcubes]
    unfold retainedMovingRoughLogGate
    simp only [hlogR]
    rfl
  rw [roughWeight,upperWeight_apply]
  by_cases h : retainedMovingRoughLogGate Q b p d
  · rw [if_pos (hgate.mpr h),if_pos h]
  · rw [if_neg (fun hn=>h (hgate.mp hn)),if_neg h]

/-- This is the independent small coefficient of a fixed rough rank.
It includes the rough sign; there is no dependence on the moving cutoff. -/
def retainedMovingRankBeta (N : ℕ) (w B : ℝ) (r e : ℕ) : ℝ :=
  signAttachedCoefficient ((-1:ℝ)^r)
    (actualSmallRosserMinus N N w B e) (actualSmallRosserPlus N N w B e)

set_option maxHeartbeats 1000000 in
/-- The literal AP sum on the retained family, rewritten on a common
rough divisor carrier independent of all six marked primes. The original
coefficient is preserved, including the zero rows, beta sign, original
feedback mask, and the cut on the complete physical modulus. -/
theorem seedRetainedMovingPresievedAPPart_common_log_carrier {n N : ℕ}
    (hN : 1 < N) (E : ℕ×ℕ→Prop) {eta : ℚ} (heta : 0 < eta)
    (j : Grid n) (hordinary : chosenTag (gridBox n j)≠0)
    (beta : ℝ) (keep : ℕ→Prop) [DecidablePred keep] :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta:ℝ)-20*(delta p B eta:ℝ)
    level-(∑ i : Fin 4,(B.lo i:ℝ)) ≤ (11/5:ℝ)*(cutoffExponent p B eta:ℝ) →
    let Q := (N:ℝ)^level
    let S := (ordinaryTuples n N E).filter (fun t=>coordinates N t∈cell n j)
    let D := S.image fullPrefix
    let w := (N:ℝ)^(beta^2)
    let Bsmall := (N:ℝ)^beta
    seedRetainedMovingPresievedAPPart N Q D beta keep =
      ∑ b∈D, ∑ i : Fin 2, ∑ p∈seedRetainedPairComplement true N Q b i,
        ∑ e∈actualSmallRosserSupport N N w,
        ∑ d∈roughSupport N N w N,
          if retainedMovingRoughLogGate Q b p d ∧ keep (b*p.1*p.2*(e*d)) then
            retainedMovingRankBeta N w Bsmall d.primeFactors.card e *
              primeAPError N (b*p.1*p.2*(e*d)) N else 0 := by
  intro B policy level hshort Q S D w Bsmall
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hQ : 0 < Q := Real.rpow_pos_of_pos (zero_lt_one.trans hn) _
  obtain ⟨hprofile,hlevel⟩ := cell_level_bounds heta j hordinary
  have hQN : Q ≤ N := (Real.rpow_le_rpow_of_exponent_le hn.le
    (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  unfold seedRetainedMovingPresievedAPPart
  apply sum_congr rfl
  intro b hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  have hsource : t∈P5U1011JointOverlap.jointSelector N E :=
    (mem_filter.mp (mem_filter.mp ht).1).1
  have hbpos : 0 < fullPrefix t := prod_pos (fun i _=>slots_pos hsource i)
  have hf := (cell_row_bounds hN E heta j ht hprofile hshort).1
  have hU : 1 < Q/(fullPrefix t:ℝ) :=
    (Real.one_lt_rpow hn (by norm_num)).trans_le hf
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p hp
  have hp' := seedMovingPairPrimes_subset hU.le i (mem_sdiff.mp hp).1
  obtain ⟨hm,hmN,hR,hRN,hzfloor,hzN,hzR,hslo,hshi⟩ :=
    movingPair_child_geometry hN hbpos hQN hf hp'
  obtain ⟨hw,_⟩ := mem_filter.mp hp'
  obtain ⟨h1,h2⟩ := mem_product.mp hw
  have hp1 := (mem_primeWindow.mp h1).1.pos
  have hp2 := (mem_primeWindow.mp h2).1.pos
  let b := fullPrefix t
  let m := b*p.1*p.2
  let z := movingChildCutoff Q b p
  let R := Q/(m:ℝ)
  let C := roughSupport N N w N
  let F (k : ℕ) : ℝ := if keep (m*k) then primeAPError N (m*k) N else 0
  have hcover : fixedRoughSupport (ordinaryRetainOdd R) N N w z ⊆ C := by
    intro d hd
    have hh := ordinary_rough_support_subset hR hd
    apply Nat.mem_divisors.mpr
    refine ⟨(Nat.mem_divisors.mp hh).1.trans ?_,(roughProduct_squarefree N N w N).ne_zero⟩
    unfold roughProduct
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    have h := mem_roughPrimeFinset.mp hr
    exact mem_roughPrimeFinset.mpr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.trans_le hzN⟩
  have heq :
      (∑ k∈actualSmallRoughModuli (ordinaryRetainOdd R) N N w z,
        if keep (m*k) then actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k *
          primeAPError N (m*k) N else 0) =
      ∑ k∈actualSmallRoughModuli (ordinaryRetainOdd R) N N w z,
        actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k*F k := by
    apply sum_congr rfl
    intro k _
    by_cases h : keep (m*k) <;> simp [F,h]
  change _ = ∑ e∈actualSmallRosserSupport N N w, ∑ d∈C,
    if retainedMovingRoughLogGate Q b p d ∧ keep (m*(e*d)) then
      retainedMovingRankBeta N w Bsmall d.primeFactors.card e * primeAPError N (m*(e*d)) N else 0
  rw [heq,←sum_actualSmallRoughRho_mul_eq_on_common_carrier _ _ _ _ _ _ C hcover F,
    sum_smallRoughRho_mul
      (fun e he=>actualSmallRosserSupport_smallPrimeSupportedAt N N w he)
      (fun d hd=>roughSupport_rough hd)]
  rw [smallRoughPairs,sum_product]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro d hd
  unfold smallRoughPairCoefficient
  rw [ordinary_rough_coefficient N N w z R hR d,
    retained_moving_roughWeight_logGate hQ hbpos hp1 hp2 hzN hd]
  by_cases h : retainedMovingRoughLogGate Q (fullPrefix t) p d
  · have h' : retainedMovingRoughLogGate Q b p d := h
    by_cases hk : keep (m*(e*d)) <;> simp [F,retainedMovingRankBeta,h,h',hk]
  · have h' : ¬ retainedMovingRoughLogGate Q b p d := h
    simp [F,h,h',signAttachedCoefficient]

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
