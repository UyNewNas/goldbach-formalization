import ImbalancedChen.P3BAll16ComputedSelectedEndpoints
import Batteries.Tactic.OpenPrivate

/-! F086 moving-mark endpoint licence.  Use the SAME ALL16 computed
groups and numerical core. The appended marks are paid by the full
prefix-square inequalities, not by an artificial residual odd-cube
test. The inputs are the conclusions of
actual_retained_moving_fine_endpoint_gates. -/
namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
noncomputable section
open Classical Finset
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates U1011OriginalSixteenNearCapBoxProfiles
open SelectedRealEndpointSupport SelectedRealWholeAtomGroups
open OriginalNearCapRealEndpointGeometry ActualSmallBetaMonomialCost
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open private mapped_support append_support from ImbalancedChen.P3BAll16ComputedWEndpoints
open private remaining_take sum_front_filter selected_monomials from ImbalancedChen.P3BAll16ComputedSelectedEndpoints

/-- Same original front and appended occurrences, at the actual fine
upper endpoints. The prefix mass in every tail square includes all four
old marks, even when some are assigned to the selected bin. -/
private theorem moving_endpoint_support {r N : ℕ} (hN : 1 < N)
    (p : Policy) (u : LogFour) (v : Fin r → ℝ) (level : ℝ)
    (hf : ∀ j : Fin 4, fullSquare j u ≤ level)
    (hs : p.val < 15 → ∀ j : Fin 4, ¬Selected p j → selectedSquare p j u ≤ level)
    (ht : ∀ i : Fin r,
      (∑ j : Fin 4,u j)+(∑ j : Fin r with j.val < i.val, v j)+2*v i≤level) :
    PrefixSquareBound (weight N u v) ((N:ℝ)^level) (wholeLabels r) ∧
      (p.val < 15 → PrefixSquareBound (weight N u v)
        ((N:ℝ)^level / middleEndpoint N p u) (remainingLabels p r)) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let w := weight N u v
  let ell := level - ∑ j : Fin 4,u j
  have hTail : PrefixSquareBound (fun i : Fin r => (N:ℝ)^v i) ((N:ℝ)^ell) (List.finRange r) := by
    apply log_squares_support hN
    intro i hi
    have hir : i < r := by simpa only [List.length_finRange] using hi
    let k : Fin r := ⟨i,hir⟩
    have hlen : ((List.finRange r).take i).length=i := by
      rw [List.length_take,List.length_finRange,min_eq_left hir.le]
    have hpre : (((List.finRange r).take i).map v).sum =
        ∑ j : Fin r with j.val < i, v j := by
      rw [←List.ofFn_getElem_eq_map ((List.finRange r).take i) v,List.sum_ofFn]
      refine Finset.sum_bij (fun j _ => (⟨j.val,(j.isLt.trans_le hlen.le).trans hir⟩ : Fin r)) ?_ ?_ ?_ ?_
      · intro j _
        exact mem_filter.mpr ⟨mem_univ _,j.isLt.trans_le hlen.le⟩
      · intro j _ l _ h
        exact Fin.ext (congrArg (fun x : Fin r=>x.val) h)
      · intro j hj
        exact ⟨⟨j.val,(mem_filter.mp hj).2.trans_le hlen.ge⟩,mem_univ _,Fin.ext rfl⟩
      · intro j _
        simp only [List.getElem_take,List.getElem_finRange]
        congr 1
    rw [hpre]
    have h := ht k
    change _ + 2*v (List.finRange r)[i] ≤ _
    have he : (List.finRange r)[i]=k := by
      apply Fin.ext
      simp [List.getElem_finRange,k]
    rw [he]
    dsimp [ell,k] at h ⊢
    linarith only [h]
  have hTail' : PrefixSquareBound w ((N:ℝ)^ell) ((List.finRange r).map Sum.inr) :=
    mapped_support Sum.inr w _ _ hTail
  have hfront (l : List (Fin 4)) (D : ℝ)
      (hlog : ∀ i : ℕ, ∀ hi : i<l.length, ((l.take i).map u).sum+2*u l[i]≤D)
      (hbudget : (l.map u).sum+ell≤D) :
      PrefixSquareBound w ((N:ℝ)^D) (l.map Sum.inl++(List.finRange r).map Sum.inr) := by
    have hl := mapped_support Sum.inl w l ((N:ℝ)^D) (log_squares_support hN u l D hlog)
    apply append_support w _ _ _ _ hl hTail'
    · apply List.prod_nonneg
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact Real.rpow_nonneg hn.le _
    · have he : ((l.map Sum.inl).map w).prod = (N:ℝ)^(l.map u).sum := by
        simpa only [List.map_map,Function.comp_def,w,weight,exponent,Sum.elim_inl] using
          endpoint_list_product hN u l
      rw [he,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hbudget
  have hsum : (front.map u).sum = ∑ j : Fin 4,u j := by
    simp [front,Fin.sum_univ_four,add_assoc]
  refine ⟨hfront front level (front_log_squares u level hf) (by rw [hsum]; dsimp [ell]; linarith),?_⟩
  intro hp
  let s := selectedMass p u
  let l := remainderFront p
  have hRem (i : ℕ) (hi : i<l.length) : ((l.take i).map u).sum+2*u l[i]≤level-s := by
    have hnot : ¬Selected p l[i] := by
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
    have h := hs hp l[i] hnot
    rw [remaining_take p hi,sum_front_filter]
    simpa only [decide_eq_true_eq] using
      (show (∑ j : Fin 4, if j.val<l[i].val ∧ ¬Selected p j then u j else 0)+2*u l[i]≤level-s by
        unfold selectedSquare at h
        dsimp [s]
        linarith)
  have hSum : (l.map u).sum+s=∑ i : Fin 4,u i := by
    have h := ((front_partition p).map u).sum_eq
    rw [List.map_append,List.sum_append] at h
    change ((selectedFront p).map u).sum+(l.map u).sum=(front.map u).sum at h
    rw [selectedFront,sum_front_filter,hsum] at h
    simpa only [s,selectedMass,decide_eq_true_eq,add_comm] using h
  have hbudget : (l.map u).sum+ell≤level-s := by dsimp [ell]; linarith only [hSum]
  change PrefixSquareBound w ((N:ℝ)^level/(N:ℝ)^s) _
  rw [←Real.rpow_sub hn]
  exact hfront l (level-s) hRem hbudget

set_option maxHeartbeats 1000000 in
/-- The fifteen actual selected policies use one fixed occurrence
partition computed on the upper word; the third bin includes the ENTIRE
common beta support. No change of partition with the actual tuple. -/
theorem retained_moving_selected_beta_groups {r N : ℕ} (hN : 1<N)
    (p : Policy) (u : LogFour) (v : Fin r→ℝ) {θ d κ A beta : ℝ}
    (hp : p.val<15) (hd : 0<d) (hdmax : d≤3/4096) (hθ : 1/2<θ)
    (hκ : κ≤d/64) (hbeta : beta≤d/4)
    (hcap : θ+60*d≤cap p u)
    (hf : ∀ j : Fin 4, fullSquare j u≤θ-2*d)
    (hs : p.val<15 → ∀ j : Fin 4, ¬Selected p j → selectedSquare p j u≤θ-2*d)
    (ht : ∀ i : Fin r,(∑ j : Fin 4,u j)+(∑ j : Fin r with j.val < i.val, v j)+2*v i≤θ-2*d)
    (hA : 1≤A) (hAupper : A≤(N:ℝ)^(1/3:ℝ)) :
    let g := SelectedRealWholeAtomGroups.groups N p u v (θ-2*d) A
    let w := weight N u v
    let a := (g.1.map w).prod
    let b := (g.2.1.map w).prod
    let C := (N:ℝ)^beta*(g.2.2.map w).prod
    (g.1++g.2.1++g.2.2).Perm (wholeLabels r) ∧ a≤A ∧
      A^2*b*C^2≤(N:ℝ)^(1-3*d) ∧
      (N:ℝ)^(7*(1+3*κ)/32)*A*a*b^5*C^2≤(N:ℝ)^(2-3*d) ∧
      (A*C/b)^(7/16:ℝ)*A*a*b^5*C^2≤(N:ℝ)^(2-4*d) := by
  let g := SelectedRealWholeAtomGroups.groups N p u v (θ-2*d) A
  let w := weight N u v
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  obtain ⟨hFull,hRem⟩ := moving_endpoint_support hN p u v (θ-2*d) hf hs ht
  obtain ⟨ha,h1,h2,h3⟩ := selected_monomials hN p u v hd hdmax hκ hθ hp hcap
    hA hAupper hFull (hRem hp)
  have hpos (l : List (Fin 4 ⊕ Fin r)) : 0<(l.map w).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_pos_of_pos hn0 _
  obtain ⟨h1',h2',h3'⟩ := third_factor_beta_cost (epsilon:=beta) hn
    (zero_lt_one.trans_le hA) (hpos g.1) (hpos g.2.1) (hpos g.2.2)
    (Real.rpow_pos_of_pos hn0 beta) le_rfl h1 h2 h3
  exact ⟨groups_partition N p u v (θ-2*d) A,ha,
    h1'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hbeta,hd])),
    h2'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hbeta,hd])),
    h3'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hbeta,hd]))⟩

open OriginalWRealEndpointCapacities
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion
open U1011OriginalW16FactorMonomials U1011OriginalW16ResidueUniform

set_option maxHeartbeats 1200000 in
/-- Original W first-two/overflow program on the moving-mark square
word. Its original padded head and ordered late-slot prerequisites are
retained. The new marks need only the already proved prefix squares. -/
theorem retained_moving_W_beta_groups {r N : ℕ} (hN : 1<N)
    (B : Box) (eta : ℚ) (heta : 0<eta)
    (hv : B.Valid) (hw : 0<B.lo 3) (hc : wholeBoxEligibleTest wPolicy B=true)
    (u : LogFour) (v : Fin r→ℝ)
    (hlo : ∀ i,(B.lo i:ℝ)≤u i)
    (hhi : ∀ i,u i≤(B.hi i:ℝ)+endpointPadding wPolicy B eta)
    (hu2 : 0≤u 2) (hu10 : u 1≤u 0) (hu32 : u 3≤u 2)
    (hvlate : ∀ i,v i≤u 2)
    {κ A beta : ℝ} (hκ0 : 0≤κ)
    (hκ : κ≤(delta wPolicy B eta:ℝ)/64)
    (hbeta : beta≤(delta wPolicy B eta:ℝ)/4)
    (hcap : (nu wPolicy B eta:ℝ)+60*(delta wPolicy B eta:ℝ)≤cap wPolicy u)
    (hf : ∀ j : Fin 4,fullSquare j u≤(nu wPolicy B eta:ℝ)-2*(delta wPolicy B eta:ℝ))
    (ht : ∀ i : Fin r,(∑ j : Fin 4,u j)+(∑ j : Fin r with j.val < i.val,v j)+2*v i
      ≤(nu wPolicy B eta:ℝ)-2*(delta wPolicy B eta:ℝ))
    (hA : 1≤A) (hAupper : A≤(N:ℝ)^(1/3:ℝ)) :
    let g := OriginalWWholeRealAssignment.groups N u v B eta A
    let w := weight N u v
    let a := (g.1.map w).prod
    let b := (g.2.1.map w).prod
    let C := (N:ℝ)^beta*(g.2.2.map w).prod
    let d : ℝ := delta wPolicy B eta
    (g.1++g.2.1++g.2.2).Perm (wholeLabels r) ∧ a≤A ∧
      A^2*b*C^2≤(N:ℝ)^(1-3*d) ∧
      (N:ℝ)^(7*(1+3*κ)/32)*A*a*b^5*C^2≤(N:ℝ)^(2-3*d) ∧
      (A*C/b)^(7/16:ℝ)*A*a*b^5*C^2≤(N:ℝ)^(2-4*d) := by
  let d : ℝ := delta wPolicy B eta
  let θ : ℝ := nu wPolicy B eta
  let level := θ-2*d
  let w := weight N u v
  let g := OriginalWWholeRealAssignment.out N u v B eta A
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have hAp := zero_lt_one.trans_le hA
  have hd : 0<d := by
    change (0:ℝ)<(delta wPolicy B eta:ℝ)
    exact_mod_cast (rational_parameters wPolicy B eta hv hw hc heta).2.2.1
  have hFull := (moving_endpoint_support hN wPolicy u v level hf
    (fun hp => False.elim ((by decide : ¬wPolicy.val<15) hp)) ht).1
  obtain ⟨hB,hC,hABC,hfirst,hsecond,hlate⟩ := actual_W_real_capacity_inputs
    hN B eta hv hw hc heta u hlo hhi hu2 hu10 A hA hAupper hκ0 hκ
  let initial := OriginalWWholeRealAssignment.initial N u v A
  let suffix := OriginalWWholeRealAssignment.suffix r
  have hsquare : PrefixSquareBound w (A*rightCapacity B eta N A) [Sum.inl 1] := by
    intro i hi
    have hi0 : i=0 := by simp only [List.length_singleton] at hi; omega
    subst i
    simpa only [w,weight,exponent,Sum.elim_inl,List.take_zero,List.map_nil,
      List.prod_nil,List.getElem_cons_zero,one_mul] using hsecond
  obtain ⟨hpart,hleft,hright⟩ := actualTwoCapacityGreedy_correct w hA hC [Sum.inl 1] hsquare
  have hinit : Bounded w A (middleCapacity B eta N) (rightCapacity B eta N A) initial := by
    exact ⟨hleft,by simpa [initial,OriginalWWholeRealAssignment.initial,wp,w,weight,exponent] using hfirst,hright⟩
  have hpw (l : List (Fin 4 ⊕ Fin r)) : 0<wp w l := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_pos_of_pos hn0 _
  have hpositive : Positive w initial := ⟨hpw _,hpw _,hpw _⟩
  have hseed : total w initial=wp w [Sum.inl 0,Sum.inl 1] := by
    have hprod := hpart.prod_eq w
    simpa [initial,OriginalWWholeRealAssignment.initial,total,wp,w,mul_assoc,mul_comm,mul_left_comm] using
      congrArg (fun z : ℝ=>w (Sum.inl 0)*z) hprod
  have hword : [Sum.inl (0:Fin 4),Sum.inl 1]++suffix=wholeLabels r := by
    simp [suffix,OriginalWWholeRealAssignment.suffix,wholeLabels,front]
  have hFullword : PrefixSquareBound w (runCapacity B eta N) ([Sum.inl 0,Sum.inl 1]++suffix) := by
    rw [hword]
    exact hFull
  let U : ℝ := (N:ℝ)^(actualSelectedSubproductUpper (1+3*κ) θ-(2*θ-1)-d)
  have hslots : ∀ q∈suffix,0<w q ∧ w q≤U := by
    intro q hq
    refine ⟨Real.rpow_pos_of_pos hn0 _,?_⟩
    have hqlog : exponent u v q≤u 2 := by
      rcases List.mem_append.mp hq with hq | hq
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · rfl
        · exact hu32
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
        exact hvlate i
    have hl := hlate (exponent u v q) hqlog
    have hlogs := (Real.rpow_le_rpow_left_iff hn).mp (by
      simpa only [middleCapacity,←Real.rpow_add hn0] using hl)
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by dsimp [U,θ,d] at *; linarith only [hlogs])
  obtain ⟨_,_,hcases⟩ := complete_correct w hAp hinit hpositive hslots hseed hFullword
  change Bounded w A (middleCapacity B eta N) (rightCapacity B eta N A) g ∨
    (middleCapacity B eta N < wp w g.middle ∧ wp w g.middle ≤ middleCapacity B eta N*U ∧
    wp w g.left≤A ∧ wp w g.right≤runCapacity B eta N/(A*wp w g.middle)) at hcases
  let aa := wp w g.left
  let bb := wp w g.middle
  let cc := wp w g.right
  have ha : 0<aa := hpw _
  have hb : 0<bb := hpw _
  have hc' : 0<cc := hpw _
  have hnures : θ+60*d≤153/256 := by
    change θ+60*d≤cap wPolicy u at hcap
    have hp : ¬wPolicy.val<15 := by decide
    simp only [cap,if_neg hp] at hcap
    linarith only [hcap,hu2]
  have hmono : aa≤A ∧ A^2*bb*cc^2≤(N:ℝ)^(1-4*d) ∧
      (N:ℝ)^(7*(1+3*κ)/32)*A*aa*bb^5*cc^2≤(N:ℝ)^(2-15*d/4) ∧
      (A*cc/bb)^(7/16:ℝ)*A*aa*bb^5*cc^2≤(N:ℝ)^(2-39*d/8) := by
    rcases hcases with hbounded|⟨hlower,hupper,hleft,hright⟩
    · have hleft' : aa≤A := hbounded.1
      have hmiddle' : bb≤(N:ℝ)^(2*θ-1) := hbounded.2.1
      have hright' : cc≤(N:ℝ)^(1-θ-2*d)/A := hbounded.2.2
      have hbase := W_success_monomials hn hAp ha hb hc' (by linarith only [hnures,hd] : θ≤153/256)
        hleft' hmiddle' hright'
      let d' : ℝ := 15*d/16
      have hright'' : cc≤(N:ℝ)^(1-θ-2*d')/A := hright'.trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le (by dsimp [d']; linarith only [hd])) hAp.le)
      have hsecond := W_success_second_residue hn (show 0≤d' by dsimp [d']; positivity)
        (show κ≤d' by dsimp [d']; linarith only [hκ,hd])
        hAp ha hb hc' (show θ+64*d'≤153/256 by dsimp [d']; linarith only [hnures])
        hleft' hmiddle' hright''
      refine ⟨hleft',hbase.1,?_,hbase.2.2⟩
      exact hsecond.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by dsimp [d']; linarith))
    · have hleft' : aa≤A := hleft
      have hmiddle' : (N:ℝ)^(2*θ-1)≤bb := hlower.le
      have hupper' : bb≤(N:ℝ)^actualSelectedSubproductUpper (1+3*κ) θ := by
        change bb≤(N:ℝ)^(2*θ-1)*U at hupper
        dsimp [U] at hupper
        rw [←Real.rpow_add hn0] at hupper
        exact hupper.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hd]))
      have hcap' : A*bb*cc≤(N:ℝ)^(θ-2*d) := by
        change cc≤runCapacity B eta N/(A*bb) at hright
        have h := (le_div_iff₀ (mul_pos hAp hb)).mp hright
        simpa only [runCapacity,θ,d,mul_assoc,mul_comm,mul_left_comm] using h
      obtain ⟨h1,h2,h3⟩ := selectedPair_monomials hn hAp ha hb hc' hcap' hmiddle' hupper' hleft'
      exact ⟨hleft',h1,h2.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hd])),h3⟩
  obtain ⟨hleft',h1,h2,h3⟩ := hmono
  obtain ⟨h1',h2',h3'⟩ := third_factor_beta_cost (epsilon:=beta) hn
    hAp ha hb hc' (Real.rpow_pos_of_pos hn0 beta) le_rfl h1 h2 h3
  exact ⟨W_groups_partition N u v B eta A,hleft',
    h1'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hbeta,hd])),
    h2'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hbeta,hd])),
    h3'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hbeta,hd]))⟩

end
end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
