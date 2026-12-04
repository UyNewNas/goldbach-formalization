import ImbalancedChen.P3BActualRetainedMovingFactorSupport

/-! Uniform fine-endpoint square support on the actual retained moving
pair. Keep both appended marked slots and the literal residual rough
word; only upper endpoints are inflated. -/
namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed
noncomputable section
open Classical Finset U11Integral Wu2008DoubleSieve
open scoped BigOperators
open U1011OriginalFifteenNativeGridCells U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples rowZ)
open U1011OriginalSixteenArithmeticEligibility
open U1011OriginalW16AttachedWellSupport (specified specified_product)
open P5U1011JointOverlap OriginalOrdinaryCommonBetaModel OriginalOrdinaryResidualArithmeticFactor
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open private movingChildCutoff from ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs

-- Original selected-mask summands; the two new marks are never selected.
private theorem masked_endpoint_le (P : Fin 4 → Prop) [DecidablePred P]
    (u v : LogFour) {h : ℝ} (hh : 0≤h) (hu : ∀ i, u i ≤ v i+h) :
    (∑ i : Fin 4, if P i then u i else 0) ≤
      (∑ i : Fin 4, if P i then v i else 0)+4*h := by
  have hs : (∑ i : Fin 4, if P i then u i else 0) ≤
      ∑ i : Fin 4, ((if P i then v i else 0)+h) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hp : P i <;> simp only [hp,if_true,if_false] <;> linarith [hu i]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using hs

private theorem masked_endpoint_ge (P : Fin 4 → Prop) [DecidablePred P]
    (u v : LogFour) (hu : ∀ i, v i ≤ u i) :
    (∑ i : Fin 4, if P i then v i else 0) ≤
      (∑ i : Fin 4, if P i then u i else 0) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : P i <;> simp only [hp,if_true,if_false] <;> linarith [hu i]

private theorem sum_log_prime_vector {N : ℕ} (l : List ℕ)
    (hp : ∀ q∈l, 0<q) :
    (l.map (fun q : ℕ => Real.log (q:ℝ)/Real.log (N:ℝ))).sum =
      Real.log (l.prod:ℝ)/Real.log (N:ℝ) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq : (0:ℝ)<q := by exact_mod_cast hp q (by simp)
    have hl : 0<l.prod := List.prod_pos (fun x hx=>hp x (List.mem_cons_of_mem _ hx))
    have hl' : (0:ℝ)<l.prod := by exact_mod_cast hl
    simp only [List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_mul,
      Real.log_mul hq.ne' hl'.ne',add_div]
    rw [ih (fun x hx=>hp x (List.mem_cons_of_mem _ hx))]

set_option maxHeartbeats 1200000 in
/-- The literal nonzero attached coefficient has a real endpoint license
on every sufficiently fine common upper word containing it.
The old selected square tests and the appended squares are explicit,
at the fixed run level. No odd-cube condition on the two new marks
is assumed. The common beta factor remains separate. -/
theorem actual_retained_moving_fine_endpoint_gates {n N k : ℕ} (hN : 1<N)
    {E : ℕ×ℕ→Prop} {eta : ℚ} (heta : 0<eta) (j : Grid n)
    (hordinary : chosenTag (gridBox n j)≠0) {t : Four}
    (ht : t∈(ordinaryTuples n N E).filter (fun u=>coordinates N u∈cell n j))
    (i : Fin 2) (q : ℕ×ℕ) (beta : ℝ) :
    let B := gridBox n j
    let p := boxPolicy B
    let θ := (nu p B eta:ℝ)
    let δ := (delta p B eta:ℝ)
    let level := θ-20*δ
    let Q := (N:ℝ)^level
    let b := fullPrefix t
    let m := b*q.1*q.2
    let z := movingChildCutoff Q b q
    let R := Q/(m:ℝ)
    let w := (N:ℝ)^(beta^2)
    let Bsmall := (N:ℝ)^beta
    level-(∑ i : Fin 4,(B.lo i:ℝ))≤(11/5:ℝ)*(cutoffExponent p B eta:ℝ) →
    q∈seedRetainedPairComplement true N Q b i →
    actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k≠0 →
    ∃ e∈actualSmallRosserSupport N N w,
      ∃ d∈fixedRoughSupport (ordinaryRetainOdd R) N N w z,
        k=e*d ∧ (e:ℝ)<Bsmall ∧
        actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k =
          roughWeight N N w z R d * commonSmallWeight N N w z R Bsmall d e ∧
        let tail := [q.2,q.1]++d.primeFactorsList.reverse
        ∀ (h : ℝ) (u : LogFour) (v : Fin tail.length→ℝ),
          0≤h → ((tail.length:ℝ)+6)*h≤δ →
          (∀ r, coordinates N t r≤u r ∧ u r≤coordinates N t r+h) →
          (∀ r, Real.log ((tail[r.val]'r.isLt:ℕ):ℝ)/Real.log (N:ℝ)≤v r ∧
            v r≤Real.log ((tail[r.val]'r.isLt:ℕ):ℝ)/Real.log (N:ℝ)+h) →
          θ+60*δ≤cap p u ∧
          (∀ r : Fin 4, fullSquare r u≤θ-2*δ) ∧
          (p.val<15 → ∀ r : Fin 4, ¬Selected p r → selectedSquare p r u≤θ-2*δ) ∧
          (∀ r : Fin tail.length,
            (∑ s : Fin 4,u s)+(∑ s : Fin tail.length with s.val<r.val,v s)+2*v r≤θ-2*δ) := by
  intro B p θ δ level Q b m z R w Bsmall hshort hq hk
  obtain ⟨e,he,d,hd,hkd,heB,hcoef,htailProd,htailPrime,hfull,hprod,hsel,htailSq⟩ :=
    actual_retained_moving_rough_support hN heta j hordinary ht i q beta hshort hq hk
  refine ⟨e,he,d,hd,hkd,heB,hcoef,?_⟩
  intro tail h u v hh hwidth hu hv
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have hlogN := Real.log_pos hn
  have htest := (boxPolicy_certificate B hordinary).2
  have hvalid : B.Valid := gridBox_valid n j
  have hpositive : 0<B.lo 3 := gridBox_lower_positive n j 3
  have hbox : coordinates N t∈B.region := cell_subset_closed_box n j (mem_filter.mp ht).2
  have hδ : 0<δ := by
    change (0:ℝ)<(delta p B eta:ℝ)
    exact_mod_cast (rational_parameters p B eta hvalid hpositive htest heta).2.2.1
  have hM := whole_box_nearcap_margins p B eta hvalid hpositive htest heta (coordinates N t) hbox
  have hwidth' : 6*h≤δ := by
    have ht0 : (0:ℝ)≤tail.length := by positivity
    nlinarith only [hwidth,mul_nonneg ht0 hh]
  have hs := masked_endpoint_le (Selected p) u (coordinates N t) hh (fun r=>(hu r).2)
  have hs' := masked_endpoint_ge (Selected p) u (coordinates N t) (fun r=>(hu r).1)
  have hcap : θ+60*δ≤cap p u := by
    have hcap0 := hM.2.2.1
    change θ+64*δ≤cap p (coordinates N t) at hcap0
    by_cases hp : p.val<15
    · simp only [cap,if_pos hp] at hcap0 ⊢
      apply le_min
      · have h := hcap0.trans (min_le_left _ _)
        unfold selectedMass at h ⊢
        linarith only [h,hs',hδ]
      · have h := hcap0.trans (min_le_right _ _)
        unfold selectedMass at h ⊢
        linarith only [h,hs,hwidth',hδ]
    · simp only [cap,if_neg hp] at hcap0 ⊢
      linarith only [hcap0,(hu 2).2,hwidth',hδ]
  have hfull' (r : Fin 4) : fullSquare r u≤θ-2*δ := by
    have h := masked_endpoint_le (fun s : Fin 4=>s.val<r.val) u (coordinates N t) hh (fun r=>(hu r).2)
    have h0 := hM.2.2.2.1 r
    change fullSquare r (coordinates N t)+64*δ≤θ at h0
    unfold fullSquare at h0 ⊢
    linarith only [h,h0,(hu r).2,hwidth',hδ]
  have hsel' (hp : p.val<15) (r : Fin 4) (hr : ¬Selected p r) :
      selectedSquare p r u≤θ-2*δ := by
    have h0 : ∀ r : Fin 4, ¬Selected p r →
      selectedSquare p r (coordinates N t)+64*δ≤θ := by
      simpa only [if_pos hp] using hM.2.2.2.2
    have h := h0 r hr
    have hx := masked_endpoint_le (fun s : Fin 4=>s.val<r.val ∧ ¬Selected p s)
      u (coordinates N t) hh (fun r=>(hu r).2)
    unfold selectedSquare selectedMass at h ⊢
    linarith only [h,hx,hs,(hu r).2,hwidth',hδ]
  refine ⟨hcap,hfull',hsel',?_⟩
  intro r
  have hsource : t∈P5U1011JointOverlap.jointSelector N E :=
    (mem_filter.mp (mem_filter.mp ht).1).1
  have hb : 0<b := prod_pos (fun i _=>slots_pos hsource i)
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hprime (x : ℕ) (hx : x∈tail) : 0<x := (htailPrime x hx).1.pos
  have hpre : (∑ s : Fin 4,coordinates N t s)=Real.log (b:ℝ)/Real.log (N:ℝ) := by
    have h := U1011OriginalSixteenInteriorArithmetic.fullPrefix_rpow hN hsource
    have heq : U11SelectedLargest.prefixSum (coordinates N t) =
        ∑ s : Fin 4,coordinates N t s := by simp [U11SelectedLargest.prefixSum,Fin.sum_univ_four]
    rw [heq] at h
    have hh := congrArg Real.log h
    rw [Real.log_rpow hn0] at hh
    apply (eq_div_iff hlogN.ne').mpr
    linarith only [hh]
  let v0 (s : Fin tail.length) := Real.log ((tail[s.val]'s.isLt:ℕ):ℝ)/Real.log (N:ℝ)
  have htake : (∑ s : Fin tail.length with s.val<r.val,v0 s) =
      ((tail.take r.val).map (fun x : ℕ=>Real.log (x:ℝ)/Real.log (N:ℝ))).sum := by
    have hlen : (tail.take r.val).length=r.val := by
      rw [List.length_take,min_eq_left r.isLt.le]
    rw [←List.ofFn_getElem_eq_map (tail.take r.val)
      (fun x : ℕ=>Real.log (x:ℝ)/Real.log (N:ℝ)), List.sum_ofFn]
    symm
    refine Finset.sum_bij (fun s _ => (⟨s.val,by exact (s.isLt.trans_le hlen.le).trans r.isLt⟩ : Fin tail.length)) ?_ ?_ ?_ ?_
    · intro s _
      exact mem_filter.mpr ⟨mem_univ _,by exact s.isLt.trans_le hlen.le⟩
    · intro s _ t _ h
      exact Fin.ext (congrArg (fun z : Fin tail.length => z.val) h)
    · intro s hs
      have hs' := (mem_filter.mp hs).2
      exact ⟨⟨s.val,by rw [hlen]; exact hs'⟩,mem_univ _,Fin.ext rfl⟩
    · intro s _
      simp only [v0,List.getElem_take]
  have htp : 0<(tail.take r.val).prod :=
    List.prod_pos (fun x hx=>hprime x (List.mem_of_mem_take hx))
  have htp' : (0:ℝ)<(tail.take r.val).prod := by exact_mod_cast htp
  have hrp : (0:ℝ)<tail[r.val] := by exact_mod_cast hprime _ (List.getElem_mem r.isLt)
  have hsq := htailSq r.val r.isLt
  rw [actualNatList_cast_prod] at hsq
  have hlog := Real.log_le_log (by positivity :
      0<(b:ℝ)*((tail.take r.val).prod:ℝ)*(tail[r.val]:ℝ)^2) hsq
  rw [Real.log_mul (mul_ne_zero hb'.ne' htp'.ne') (pow_ne_zero _ hrp.ne'),
    Real.log_mul hb'.ne' htp'.ne',Real.log_pow] at hlog
  change _≤Real.log ((N:ℝ)^level) at hlog
  rw [Real.log_rpow hn0] at hlog
  have h0 : (∑ s : Fin 4,coordinates N t s)+(∑ s : Fin tail.length with s.val<r.val,v0 s)+2*v0 r≤level := by
    rw [hpre,htake,sum_log_prime_vector (N:=N) _ (fun x hx=>hprime x (List.mem_of_mem_take hx))]
    dsimp [v0]
    rw [←mul_div_assoc,←add_div,←add_div]
    apply (div_le_iff₀ hlogN).mpr
    simpa only [Nat.cast_ofNat] using hlog
  have hfront : (∑ s : Fin 4,u s)≤(∑ s : Fin 4,coordinates N t s)+4*h := by
    have h := sum_le_sum (fun s (_ : s∈(univ : Finset (Fin 4)))=>(hu s).2)
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
  have htail : (∑ s : Fin tail.length with s.val<r.val,v s)≤
      (∑ s : Fin tail.length with s.val<r.val,v0 s)+(tail.length:ℝ)*h := by
    let J := (univ : Finset (Fin tail.length)).filter (fun s=>s.val<r.val)
    have hc : (J.card:ℝ)≤tail.length := by
      exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin _)
    change (∑ s∈J,v s)≤(∑ s∈J,v0 s)+(tail.length:ℝ)*h
    calc
      _ ≤ ∑ s∈J,(v0 s+h) := sum_le_sum (fun s _=>(hv s).2)
      _ = (∑ s∈J,v0 s)+(J.card:ℝ)*h := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc hh) (∑ s∈J,v0 s)
  change (∑ s : Fin 4,u s)+(∑ s : Fin tail.length with s.val<r.val,v s)+2*v r≤θ-2*δ
  have hvr : v r≤v0 r+h := (hv r).2
  linarith only [h0,hfront,htail,hvr,hwidth,show level=θ-20*δ from rfl,hδ]

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
