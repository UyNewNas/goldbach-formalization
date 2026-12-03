import ImbalancedChen.P3BAll16WholeCellPartition
import ImbalancedChen.TotientReciprocalBudget
import ImbalancedChen.P3BActualJointSingleton
import ImbalancedChen.Part3RoughAuxiliarySW
import ImbalancedChen.P1AdoptedE0E1ActualSupport

/-! F043 budget for the uncovered whole-cell modulus sum. The actual
boundary walls restrict one slot, and the other slots are paid by the
integer harmonic sum. -/

namespace ImbalancedChen.P5Z.All16MarkedCommonFineSource
noncomputable section
open Classical Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

private def slotLog (N : ℝ) (p : ℕ) : ℝ := Real.log (p : ℝ)/Real.log N

private theorem slotLog_power {N : ℝ} (hN : 1 < N) {p : ℕ} (hp : 0 < p) :
    N^slotLog N p = (p : ℝ) := by
  have hlog : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  rw [slotLog, Real.rpow_def_of_pos (zero_lt_one.trans hN)]
  rw [show Real.log N*(Real.log (p : ℝ)/Real.log N) = Real.log (p : ℝ) by field_simp]
  exact Real.exp_log (by exact_mod_cast hp)

private theorem real_interval_card {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, X ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y) :
    (S.card : ℝ) ≤ Y-X+1 := by
  have hY : 0 ≤ Y := hX.trans hXY
  let a := ⌈X⌉₊
  let b := ⌊Y⌋₊
  have hsub : S ⊆ Icc a b := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (hS p hp).1, Nat.le_floor (hS p hp).2⟩
  have hcard : (S.card : ℝ) ≤ ((Icc a b).card : ℝ) := by exact_mod_cast card_le_card hsub
  by_cases hab : a ≤ b
  · have hcount : ((Icc a b).card : ℝ) = (b : ℝ)-(a : ℝ)+1 := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : a ≤ b+1), Nat.cast_add, Nat.cast_one]
      ring
    rw [hcount] at hcard
    linarith only [hcard, Nat.floor_le hY, Nat.le_ceil X]
  · have hE : Icc a b = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
      hab ((mem_Icc.mp hp).1.trans (mem_Icc.mp hp).2))
    rw [hE,card_empty,Nat.cast_zero] at hcard
    linarith only [hcard,hXY]

/-- One affine slice of a grid cell costs its logarithmic width plus the
rounding loss at the smallest actual slot. This estimate includes the
two endpoints and uses integer counting. -/
private theorem integer_log_interval_reciprocal {N alpha a b : ℝ}
    (hN : 1 < N) (ha : alpha ≤ a) (hab : a ≤ b) (hwidth : (b-a)*Real.log N ≤ 1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p ∧ a ≤ slotLog N p ∧ slotLog N p ≤ b) :
    (∑ p ∈ S, 1/(p : ℝ)) ≤ 2*(b-a)*Real.log N+1/N^alpha := by
  let X := N^a
  let Y := N^b
  let d := (b-a)*Real.log N
  have hN0 := zero_lt_one.trans hN
  have hX : 0 < X := Real.rpow_pos_of_pos hN0 _
  have hXY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le hN.le hab
  have hdp : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hab) (Real.log_pos hN).le
  have hExp := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hdp] : |d| ≤ 1)
  rw [abs_of_nonneg hdp] at hExp
  have hY : Y = X*Real.exp d := by
    dsimp [Y,X,d]
    rw [Real.rpow_def_of_pos hN0,Real.rpow_def_of_pos hN0,←Real.exp_add]
    congr 1
    ring
  have hbounds (p : ℕ) (hp : p ∈ S) : X ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y := by
    obtain ⟨hp,hl,hr⟩ := hS p hp
    rw [←slotLog_power hN hp]
    exact ⟨Real.rpow_le_rpow_of_exponent_le hN.le hl,Real.rpow_le_rpow_of_exponent_le hN.le hr⟩
  have hcard := real_interval_card hX.le hXY S hbounds
  have hCard : (S.card : ℝ) ≤ X*(2*d)+1 := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hExp).2 hX.le
    rw [hY] at hcard
    nlinarith only [h,hcard]
  calc
    _ ≤ ∑ _ ∈ S, 1/X := sum_le_sum fun p hp =>
      one_div_le_one_div_of_le hX (hbounds p hp).1
    _ = (S.card : ℝ)/X := by simp [div_eq_mul_inv]
    _ ≤ (X*(2*d)+1)/X := div_le_div_of_nonneg_right hCard hX.le
    _ = 2*d+1/X := by field_simp
    _ ≤ 2*d+1/N^alpha := add_le_add_right (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN0 _)
      (Real.rpow_le_rpow_of_exponent_le hN.le ha)) _
    _ = _ := by dsimp [d]; ring

private def slotBank (N : ℕ) (alpha : ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun p => alpha ≤ slotLog N p)

private theorem slotBank_harmonic (N : ℕ) (alpha : ℝ) :
    (∑ p ∈ slotBank N alpha, 1/(p : ℝ)) ≤ 1+Real.log (N : ℝ) := by
  calc
    _ ≤ ∑ p ∈ Icc 1 N, 1/(p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    _ ≤ _ := harmonic_le_one_add_log N

private theorem one_slot_sum {N : ℕ} (hN : 1 < (N : ℝ)) {alpha center δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : 2*δ*Real.log (N : ℝ) ≤ 1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p ∈ slotBank N alpha ∧ |slotLog N p-center| ≤ δ) :
    (∑ p ∈ S, 1/(p : ℝ)) ≤ 4*δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha := by
  by_cases hE : S.Nonempty
  · let a := max alpha (center-δ)
    let b := center+δ
    have hband : ∀ p ∈ S, 0 < p ∧ a ≤ slotLog N p ∧ slotLog N p ≤ b := by
      intro p hp
      obtain ⟨hBank,hclose⟩ := hS p hp
      obtain ⟨hRange,hAlpha⟩ := mem_filter.mp hBank
      obtain ⟨hl,hr⟩ := abs_le.mp hclose
      exact ⟨(mem_Icc.mp hRange).1,max_le hAlpha (by linarith),by dsimp [b]; linarith⟩
    obtain ⟨p,hp⟩ := hE
    have hab : a ≤ b := (hband p hp).2.1.trans (hband p hp).2.2
    have hw : b-a ≤ 2*δ := by
      have hl : center-δ ≤ a := le_max_right _ _
      dsimp [b]
      linarith only [hl]
    have hw' := mul_le_mul_of_nonneg_right hw (Real.log_pos hN).le
    refine (integer_log_interval_reciprocal hN (le_max_left _ _) hab
      (hw'.trans hsmall) S hband).trans ?_
    linarith only [hw']
  · rw [not_nonempty_iff_eq_empty.mp hE,sum_empty]
    positivity

/-- Summing an affine slab over an entire integer box pays the
single-coordinate slice bound and only a power of the harmonic sum. -/
private theorem affine_slot_sum {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 1 < (N : ℝ))
    {alpha δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 2*δ*Real.log (N : ℝ) ≤ 1)
    (coef : ι → ℝ) (center : ℝ) (i : ι) (hi : 1 ≤ |coef i|) :
    let Bank := Fintype.piFinset (fun _ : ι => slotBank N alpha)
    let S := Bank.filter (fun p => |(∑ j, coef j*slotLog N (p j))-center| ≤ δ)
    (∑ p ∈ S, ∏ j, 1/(p j : ℝ)) ≤
      (4*δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha)*(1+Real.log (N : ℝ))^(Fintype.card ι) := by
  intro Bank S
  let rest (p : ι → ℕ) (j : {j : ι // j ≠ i}) := p j
  let T := Fintype.piFinset (fun _ : {j : ι // j ≠ i} => slotBank N alpha)
  let wt (p : ι → ℕ) := ∏ j, 1/(p j : ℝ)
  let compWt (f : {j : ι // j ≠ i} → ℕ) := ∏ j, 1/(f j : ℝ)
  let B := 4*δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hMaps (p : ι → ℕ) (hp : p ∈ S) : rest p ∈ T :=
    Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp (mem_filter.mp hp).1 j)
  have hFiber (f : {j : ι // j ≠ i} → ℕ) :
      ∑ p ∈ S.filter (fun p => rest p = f), wt p ≤ compWt f*B := by
    let Sf := S.filter (fun p => rest p = f)
    let V := Sf.image (fun p => p i)
    let c := center-∑ j : {j : ι // j ≠ i}, coef j*slotLog N (f j)
    let root := c/coef i
    have hc : coef i ≠ 0 := by
      intro h
      rw [h,abs_zero] at hi
      norm_num at hi
    have hErase (j : ι) : j ∈ (univ : Finset ι).erase i ↔ j ≠ i := by simp
    have hProd (p : ι → ℕ) (hp : p ∈ Sf) : wt p = compWt f*(1/(p i : ℝ)) := by
      have he := (mem_filter.mp hp).2
      dsimp [wt,compWt]
      rw [←prod_erase_mul _ _ (mem_univ i)]
      congr 1
      calc
        _ = ∏ j : {j : ι // j ≠ i}, 1/(p j : ℝ) :=
          Finset.prod_subtype (univ.erase i) hErase (fun j => 1/(p j : ℝ))
        _ = _ := by rw [←he]
    have hLinear (p : ι → ℕ) (hp : p ∈ Sf) :
        (∑ j, coef j*slotLog N (p j))-center = coef i*(slotLog N (p i)-root) := by
      have he := (mem_filter.mp hp).2
      rw [←sum_erase_add _ _ (mem_univ i)]
      rw [Finset.sum_subtype (univ.erase i) hErase (fun j => coef j*slotLog N (p j))]
      simp only [root,c,←he,rest]
      field_simp
      ring
    have hAll (q : ℕ) (hq : q ∈ V) : q ∈ slotBank N alpha ∧ |slotLog N q-root| ≤ δ := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hpS,_⟩ := mem_filter.mp hp
      obtain ⟨hpBank,hStrip⟩ := mem_filter.mp hpS
      refine ⟨Fintype.mem_piFinset.mp hpBank i,?_⟩
      rw [hLinear p hp,abs_mul] at hStrip
      exact (le_mul_of_one_le_left (abs_nonneg _) hi).trans hStrip
    have hInj : Set.InjOn (fun p : ι → ℕ => p i) (Sf : Set (ι → ℕ)) := by
      intro p hp q hq hEq
      have hRest := ((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm
      funext j
      by_cases h : j = i
      · simpa only [h] using hEq
      · exact congrFun hRest ⟨j,h⟩
    change ∑ p ∈ Sf, wt p ≤ _
    calc
      _ = compWt f*(∑ q ∈ V, 1/(q : ℝ)) := by
        calc
          _ = ∑ p ∈ Sf, compWt f*(1/(p i : ℝ)) := sum_congr rfl hProd
          _ = _ := by
            rw [mul_sum]
            exact (sum_image (f := fun q : ℕ => compWt f*(1/(q : ℝ))) hInj).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_slot_sum hN hδ hsmall V hAll) (by
        dsimp [compWt]; positivity)
  have hPow : (∑ f ∈ T, compWt f) ≤ (1+Real.log (N : ℝ))^(Fintype.card ι) := by
    dsimp [T,compWt]
    have hSum := Finset.sum_prod_piFinset (slotBank N alpha)
      (fun (_ : {j : ι // j ≠ i}) p => (1/(p : ℝ)))
    rw [hSum,prod_const,card_univ]
    have hslot := slotBank_harmonic N alpha
    exact (pow_le_pow_left₀ (by positivity) hslot _).trans
      (pow_le_pow_right₀ (by have h := Real.log_pos hN; linarith)
        (Fintype.card_le_of_injective _ Subtype.val_injective))
  change ∑ p ∈ S, wt p ≤ _
  rw [←sum_fiberwise_of_maps_to hMaps wt]
  calc
    _ ≤ ∑ f ∈ T, compWt f*B := sum_le_sum fun f _ => hFiber f
    _ = (∑ f ∈ T, compWt f)*B := by rw [sum_mul]
    _ ≤ _ := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_right hPow hB

open PresievedRoughGateMeshReserve PresievedRoughSlotAffineGates U11Integral
open ImbalancedChen.Certificates.PairedV2 ImbalancedChen.Certificates.PairedV2.FullMask

private structure Slab (r : ℕ) where
  coef : Fin 4 ⊕ Fin r → ℝ
  center : ℝ
  width : ℝ

private def Slab.eval {r : ℕ} (s : Slab r) (x : Fin 4 → ℝ) (y : Fin r → ℝ) : ℝ :=
  ∑ i, s.coef i * (Sum.elim x y) i

private def Slab.valid {r : ℕ} (s : Slab r) : Prop :=
  0 ≤ s.width ∧ ∃ i, 1 ≤ |s.coef i|

private def axis {r : ℕ} (i : Fin 4 ⊕ Fin r) (b : ℝ) : Slab r :=
  ⟨fun j => if j = i then 1 else 0,b,1⟩

private theorem axis_eval {r : ℕ} (i : Fin 4 ⊕ Fin r) (b : ℝ)
    (x : Fin 4 → ℝ) (y : Fin r → ℝ) : (axis i b).eval x y = (Sum.elim x y) i := by
  unfold axis Slab.eval
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]

private theorem axis_valid {r : ℕ} (i : Fin 4 ⊕ Fin r) (b : ℝ) :
    (axis i b).valid := ⟨by norm_num [axis],i,by simp [axis]⟩

private def orderFace {r : ℕ} (i j : Fin 4) : Slab r :=
  ⟨fun k => (axis (Sum.inl i) 0 : Slab r).coef k-(axis (Sum.inl j) 0 : Slab r).coef k,0,2⟩

private theorem orderFace_eval {r : ℕ} (i j : Fin 4)
    (x : Fin 4 → ℝ) (y : Fin r → ℝ) : (orderFace i j).eval x y = x i-x j := by
  unfold orderFace Slab.eval
  simp only [sub_mul,sum_sub_distrib]
  change (axis (Sum.inl i) 0).eval x y-(axis (Sum.inl j) 0).eval x y = _
  rw [axis_eval,axis_eval]
  rfl

private theorem orderFace_valid {r : ℕ} {i j : Fin 4} (h : i ≠ j) : (orderFace i j : Slab r).valid :=
  ⟨by norm_num [orderFace],Sum.inl i,by simp [orderFace,axis,h]⟩

private def roughCoef {r : ℕ} : GateSlot r → Fin r → ℝ
  | .inl _, _ => 1
  | .inr (.inl i), k => if Even i.val then (if k < i then 1 else 0)+(if k = i then 3 else 0) else 0
  | .inr (.inr (i,j)), k => if i < j then (if k = j then 1 else 0)-(if k = i then 1 else 0) else 0

private theorem roughCoef_eval {r : ℕ} (g : GateSlot r) (y : Fin r → ℝ) :
    ∑ k, roughCoef g k*y k = row g y := by
  rcases g with _ | (i | ⟨i,j⟩)
  · simp [roughCoef,row,totalRow]
  · by_cases hi : Even i.val
    · simp only [roughCoef,row,hi,if_true,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
        sum_ite_eq',mem_univ,cubeRow_apply,cube]
      unfold PresievedRoughSlotAffineGates.«prefix»
      rw [Finset.sum_filter]
      rfl
    · simp [roughCoef,row,hi]
  · by_cases hij : i < j
    · simp [roughCoef,row,hij,sub_mul,sum_sub_distrib,ite_mul]
    · simp [roughCoef,row,hij]

private theorem roughCoef_pivot {r : ℕ} (g : GateSlot r) (hg : row g ≠ 0) :
    ∃ i, 1 ≤ |roughCoef g i| := by
  rcases g with _ | (i | ⟨i,j⟩)
  · cases r with
    | zero =>
      exfalso
      apply hg
      ext y
      simp [row,totalRow]
    | succ r => exact ⟨0,by simp [roughCoef]⟩
  · by_cases hi : Even i.val
    · exact ⟨i,by norm_num [roughCoef, hi]⟩
    · exact (hg (by simp [row,hi])).elim
  · by_cases hij : i < j
    · exact ⟨j,by simp [roughCoef,hij,hij.ne']⟩
    · exact (hg (by simp [row,hij])).elim

private def roughFace {r : ℕ} (ell : ℝ) (g : GateSlot r) : Slab r :=
  ⟨Sum.elim 0 (roughCoef g),offset ell g,‖row g‖⟩

private theorem roughFace_eval {r : ℕ} (ell : ℝ) (g : GateSlot r)
    (x : Fin 4 → ℝ) (y : Fin r → ℝ) : (roughFace ell g).eval x y = row g y := by
  unfold roughFace Slab.eval
  rw [Fintype.sum_sum_type]
  simp [roughCoef_eval]

private theorem roughFace_valid {r : ℕ} (ell : ℝ) (g : GateSlot r) (hg : row g ≠ 0) :
    (roughFace ell g).valid := by
  obtain ⟨i,hi⟩ := roughCoef_pivot g hg
  exact ⟨norm_nonneg _,Sum.inr i,hi⟩

private def markedAxisCenters {n : ℕ} (eta : ℚ) (c : CoarseGrid n) : Finset (Fin 4 × ℝ) :=
  {((3 : Fin 4),(417/5000 : ℝ)),(1,19/125),(0,59/250),(0,19/125)} ∪
    (univ.image (fun i : Fin 4 => (i,(U1011OriginalFifteenNativeGridCells.gridBox n c).lo i))) ∪
    (univ.image (fun i : Fin 4 => (i,(U1011OriginalFifteenNativeGridCells.gridBox n c).hi i))) ∪
    (univ.image (fun i : Fin 4 => (i,cellZeta n eta c))) ∪
    (univ.image (fun r : Row => (0,(tLower (indices r).1 : ℝ)))) ∪
    (univ.image (fun r : Row => (0,(tUpper (indices r).1 : ℝ)))) ∪
    (univ.image (fun r : Row => (1,(uLower (indices r).2 : ℝ)))) ∪
    (univ.image (fun r : Row => (1,(uUpper (indices r).2 : ℝ))))

private def boundarySlabs {n : ℕ} (r : ℕ) (eta : ℚ) (omega : ℝ) (c : CoarseGrid n) :
    Finset (Slab r) :=
  (((markedAxisCenters eta c).image (fun p => axis (Sum.inl p.1) p.2)) ∪
    (univ.image (fun i : Fin r => axis (Sum.inr i) omega)) ∪
    (univ.image (fun i : Fin r => axis (Sum.inr i) (cellZeta n eta c))) ∪
    (univ.image (fun p : Fin 4 × Fin 4 => orderFace p.1 p.2)) ∪
    (univ.image (roughFace (cellEll n eta c)))).filter Slab.valid

private theorem crosses_axis {lo hi x y δ : ℝ}
    (hxy : |x-y| ≤ δ) (hy : lo ≤ y ∧ y < hi) (hx : ¬ (lo ≤ x ∧ x < hi)) :
    |x-lo| ≤ δ ∨ |x-hi| ≤ δ := by
  by_cases h : lo ≤ x
  · have h' : hi ≤ x := le_of_not_gt (fun hz => hx ⟨h,hz⟩)
    right
    exact abs_le.mpr ⟨by linarith only [h', (abs_le.mp hxy).2, hy.2],
      by linarith only [(abs_le.mp hxy).2,hy.2]⟩
  · left
    have hh := lt_of_not_ge h
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hxy).1,hy.1],
      by linarith only [hh,(abs_le.mp hxy).2,(abs_le.mp hxy).1]⟩

private theorem actual_boundary_in_slabs {n m r : ℕ} {eta : ℚ} {omega : ℝ}
    {c : CoarseGrid n} {x : Fin 4 → ℝ} {y : Fin r → ℝ}
    (hprefix : prefixGeometry P1E0E1.pairRegion x)
    (hcoarse : x ∈ U1011OriginalFifteenNativeGridCells.cell n c)
    (hrough : ∀ i, omega ≤ y i ∧ y i ≤ cellZeta n eta c)
    (hmarked : ∀ i, cellZeta n eta c ≤ x i)
    (h : actualWholeCellBoundary eta omega P1E0E1.pairRegion m c x y) :
    ∃ S ∈ boundarySlabs r eta omega c,
      |S.eval x y-S.center| ≤ S.width*logPrimeMeshStep 0 1 m := by
  let Δ := logPrimeMeshStep 0 1 m
  have hΔ : 0 ≤ Δ := (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) m).le
  have hAxis (i : Fin 4) (b : ℝ) (hMem : (i,b) ∈ markedAxisCenters eta c) (hClose : |x i-b| ≤ Δ) :
      ∃ S ∈ boundarySlabs r eta omega c,
        |S.eval x y-S.center| ≤ S.width*Δ := by
    refine ⟨axis (Sum.inl i) b,mem_filter.mpr ⟨?_,axis_valid _ _⟩,?_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨(i,b),hMem,rfl⟩))))
    · rw [axis_eval]
      simpa only [axis,Sum.elim_inl,one_mul] using hClose
  have base_mem (p : Fin 4 × ℝ)
      (hp : p ∈ ({((3 : Fin 4),(417/5000 : ℝ)),(1,19/125),(0,59/250),(0,19/125)} :
        Finset (Fin 4 × ℝ))) : p ∈ markedAxisCenters eta c :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_left _ (mem_union_left _ hp))))))
  rcases h with ⟨v,hxv,hv⟩ | ⟨i,hi | hi⟩ | ⟨g,hg,hgClose⟩ | ⟨i,hi | hi⟩ | ⟨i,hi⟩
  · have hdist (i : Fin 4) : |x i-v i| ≤ Δ := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg hΔ).mp hxv i
    obtain ⟨hLo,hMid,hHi,hOrder,hMask⟩ := hprefix
    have hBad : ¬ (417/5000 : ℝ) ≤ v 3 ∨ ¬ v 1 < (19/125 : ℝ) ∨
        ¬ v 0 < (59/250 : ℝ) ∨ ¬ StrictAnti v ∨
        ¬ (v 0 < (19/125 : ℝ) ∨ (v 0,v 1) ∉ P1E0E1.pairRegion) := by
      simpa only [prefixGeometry,not_and_or] using hv
    rcases hBad with hb|hb|hb|hb|hb
    · apply hAxis 3 (417/5000) (base_mem _ (mem_insert_self _ _))
      rw [abs_of_nonneg (sub_nonneg.mpr hLo)]
      linarith only [lt_of_not_ge hb,(abs_le.mp (hdist 3)).2]
    · apply hAxis 1 (19/125) (base_mem _ (mem_insert_of_mem (mem_insert_self _ _)))
      rw [abs_of_nonpos (by linarith only [hMid])]
      linarith only [le_of_not_gt hb,(abs_le.mp (hdist 1)).1]
    · apply hAxis 0 (59/250) (base_mem _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
      rw [abs_of_nonpos (by linarith only [hHi])]
      linarith only [le_of_not_gt hb,(abs_le.mp (hdist 0)).1]
    · unfold StrictAnti at hb
      push Not at hb
      obtain ⟨i,j,hij,hval⟩ := hb
      refine ⟨orderFace i j,mem_filter.mpr ⟨?_,orderFace_valid hij.ne⟩,?_⟩
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
      · rw [orderFace_eval]
        change |x i-x j-0| ≤ 2*Δ
        rw [sub_zero,abs_of_nonneg (sub_nonneg.mpr (hOrder hij).le)]
        linarith only [(abs_le.mp (hdist i)).2,(abs_le.mp (hdist j)).1,hval]
    · obtain ⟨hv0,hvMask⟩ := not_or.mp hb
      rcases hMask with hx0|hxMask
      · apply hAxis 0 (19/125) (base_mem _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))))
        rw [abs_of_nonpos (by linarith only [hx0])]
        linarith only [le_of_not_gt hv0,(abs_le.mp (hdist 0)).1]
      · obtain ⟨rr,hr⟩ := not_not.mp hvMask
        have hxr : (x 0,x 1) ∉ P1E0E1.pairCell rr := fun hm => hxMask ⟨rr,hm⟩
        have hNot :
            ¬ ((tLower (indices rr).1 : ℝ) ≤ x 0 ∧ x 0 < (tUpper (indices rr).1 : ℝ)) ∨
            ¬ ((uLower (indices rr).2 : ℝ) ≤ x 1 ∧ x 1 < (uUpper (indices rr).2 : ℝ)) := by
          simpa only [P1E0E1.pairCell,Set.mem_ofPred_eq,←and_assoc,not_and_or,or_assoc] using hxr
        rcases hNot with hh|hh
        · rcases crosses_axis (hdist 0) ⟨hr.1,hr.2.1⟩ hh with hh|hh
          · apply hAxis 0 (tLower (indices rr).1) ?_ hh
            exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_right _ (mem_image_of_mem _ (mem_univ rr)))))
          · apply hAxis 0 (tUpper (indices rr).1) ?_ hh
            exact mem_union_left _ (mem_union_left _
              (mem_union_right _ (mem_image_of_mem _ (mem_univ rr))))
        · rcases crosses_axis (hdist 1) ⟨hr.2.2.1,hr.2.2.2⟩ hh with hh|hh
          · apply hAxis 1 (uLower (indices rr).2) ?_ hh
            exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ rr)))
          · apply hAxis 1 (uUpper (indices rr).2) ?_ hh
            exact mem_union_right _ (mem_image_of_mem _ (mem_univ rr))
  · let L := ((U1011OriginalFifteenNativeGridCells.gridBox n c).lo i : ℝ)
    apply hAxis i L
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))))))
    · have hl := (mem_logPrimeMeshCell.mp hcoarse i).1
      rw [←U1011OriginalFifteenNativeGridCells.cast_grid_lo] at hl
      change L ≤ x i at hl
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      exact hi
  · let U := ((U1011OriginalFifteenNativeGridCells.gridBox n c).hi i : ℝ)
    apply hAxis i U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))))
    · have hu := (mem_logPrimeMeshCell.mp hcoarse i).2
      rw [←U1011OriginalFifteenNativeGridCells.cast_grid_hi] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.le)]
      linarith only [hi]
  · refine ⟨roughFace (cellEll n eta c) g,mem_filter.mpr ⟨mem_union_right _
      (mem_image.mpr ⟨g,mem_univ _,rfl⟩),roughFace_valid _ _ hg⟩,?_⟩
    rwa [roughFace_eval]
  · refine ⟨axis (Sum.inr i) omega,mem_filter.mpr ⟨?_,axis_valid _ _⟩,?_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))))
    · rw [axis_eval]
      simpa only [axis,Sum.elim_inr,one_mul,abs_of_nonneg (sub_nonneg.mpr (hrough i).1)] using hi
  · refine ⟨axis (Sum.inr i) (cellZeta n eta c),mem_filter.mpr ⟨?_,axis_valid _ _⟩,?_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
    · rw [axis_eval]
      change |y i-cellZeta n eta c| ≤ 1*Δ
      rw [abs_of_nonpos (sub_nonpos.mpr (hrough i).2),one_mul]
      linarith only [hi]
  · apply hAxis i (cellZeta n eta c)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))))
    · simpa only [abs_of_nonneg (sub_nonneg.mpr (hmarked i))] using hi

open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open ActualInnerMeshSeparatedGamma JointPresievedSlotAffineRealization

private def slabFibre {r : ℕ} (N : ℕ) (alpha Δ : ℝ) (w : Slab r) :
    Finset (Fin 4 ⊕ Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 ⊕ Fin r => slotBank N alpha)).filter
    (fun p => |(∑ i, w.coef i*slotLog N (p i))-w.center| ≤ w.width*Δ)

private def boundaryPrimeWords {n : ℕ} (r N m : ℕ) (eta : ℚ) (omega alpha : ℝ)
    (c : CoarseGrid n) : Finset (Fin 4 ⊕ Fin r → ℕ) :=
  ((boundarySlabs r eta omega c).biUnion (slabFibre N alpha (logPrimeMeshStep 0 1 m))).filter
    (fun p => ∀ i,(p i).Prime)

private theorem boundaryPrimeWords_mem {n r N m : ℕ} (hN : 1 < N) {eta : ℚ} {omega alpha : ℝ}
    (ha : alpha ≤ (417/5000 : ℝ)) (haω : alpha ≤ omega)
    {t : Four} (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (nativeMask P1E0E1.pairRegion N)) (heta : 0 < eta)
    {ps : List ℕ} (hlen : ps.length = r)
    (hPr : ∀ p ∈ ps, p.Prime ∧ ¬ p ∣ N ∧ (N : ℝ)^omega ≤ (p : ℝ) ∧
      (p : ℝ) < U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
    (hprefix : prefixGeometry P1E0E1.pairRegion (coordinates N t))
    (hbd : actualWholeCellBoundary eta omega P1E0E1.pairRegion m
      (U1011OriginalFifteenNativeGridCells.owner n (coordinates N t))
      (coordinates N t) (actualPrimeTupleLog N (slotVector ps))) :
    Sum.elim (slots t) (slotVector ps ∘ Fin.cast hlen.symm) ∈
      boundaryPrimeWords r N m eta omega alpha
        (U1011OriginalFifteenNativeGridCells.owner n (coordinates N t)) := by
  subst r
  let c := U1011OriginalFifteenNativeGridCells.owner n (coordinates N t)
  let x := coordinates N t
  let y := actualPrimeTupleLog N (slotVector ps)
  let p := Sum.elim (slots t) (slotVector ps)
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hJoint := (mem_filter.mp ht).1
  have hcoarse := U1011OriginalFifteenNativeGridCells.owner_mem n
    (U1011OriginalFifteenJointNativeRows.joint_coordinates_cube hN hJoint)
  have hLeg := U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht
  have hZ : U1011OriginalSixteenJointNearCapCompiler.Z n N eta t = cellZ n N eta c := rfl
  have hp (i : Fin ps.length) := hPr (slotVector ps i) (List.getElem_mem i.isLt)
  have hyPow (i : Fin ps.length) : (N : ℝ)^(y i) = (slotVector ps i : ℝ) :=
    actualPrimeTupleLog_rpow hN (slotVector ps) (fun i => (hp i).1.pos) i
  have hRough (i : Fin ps.length) : omega ≤ y i ∧ y i ≤ cellZeta n eta c := by
    constructor
    · apply (Real.rpow_le_rpow_left_iff hn).mp
      rw [hyPow]
      exact (hp i).2.2.1
    · apply (Real.rpow_le_rpow_left_iff hn).mp
      rw [hyPow]
      exact (hp i).2.2.2.le.trans_eq hZ
  have hxPow (i : Fin 4) : (N : ℝ)^(x i) = (slots t i : ℝ) :=
    actualPrimeTupleLog_rpow hN (slots t) (slots_pos hJoint) i
  have hMarked (i : Fin 4) : cellZeta n eta c ≤ x i := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [hxPow]
    have hs : t.1.1 ≤ slots t i := (slots_strictAnti hJoint).antitone (show i ≤ (3 : Fin 4) by omega)
    exact hZ.symm.trans_le (hLeg.2.2.1.trans (by exact_mod_cast hs))
  have hjoin (i : Fin 4 ⊕ Fin ps.length) : slotLog N (p i) = (Sum.elim x y) i := by
    cases i <;> rfl
  obtain ⟨w,hw,hclose⟩ := actual_boundary_in_slabs hprefix hcoarse hRough hMarked hbd
  have hBank : p ∈ Fintype.piFinset (fun _ : Fin 4 ⊕ Fin ps.length => slotBank N alpha) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_filter.mpr
    cases i with
    | inl i =>
      obtain ⟨hq,hPr,_⟩ := mem_chenAdditivePrimeCarrier.mp (slots_carrier hJoint i)
      have hco' := (mem_logPrimeBox.mp
        (U1011OriginalFifteenJointNativeRows.joint_coordinates_cube hN hJoint) i).1
      have hco : (417/5000 : ℝ) ≤ x i := by
        norm_num [U1011OriginalFifteenNativeGridCells.lower] at hco' ⊢
        exact hco'
      exact ⟨mem_Icc.mpr ⟨hPr.pos,hq.le⟩,ha.trans hco⟩
    | inr i =>
      have hNcap : t.1.1 < N := (mem_chenAdditivePrimeCarrier.mp (slots_carrier hJoint 3)).1
      have hq : (slotVector ps i : ℝ) < N :=
        ((hp i).2.2.2.trans_le hLeg.2.2.1).trans (by exact_mod_cast hNcap)
      exact ⟨mem_Icc.mpr ⟨(hp i).1.pos,(by exact_mod_cast hq.le)⟩,haω.trans (hRough i).1⟩
  change p ∈ _
  apply mem_filter.mpr
  refine ⟨mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hBank,?_⟩⟩,?_⟩
  · simpa only [slabFibre,hjoin,Slab.eval] using hclose
  · intro i
    cases i with
    | inl i => exact slots_prime hJoint i
    | inr i => exact (hp i).1

private theorem image_sum_le_sum_nonnegative {α β : Type} [DecidableEq β]
    (S : Finset α) (f : α → β) (W : β → ℝ) (h : ∀ x, 0 ≤ W x) :
    (∑ x ∈ S.image f, W x) ≤ ∑ a ∈ S, W (f a) := by
  rw [←sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha) (fun a => W (f a))]
  apply sum_le_sum
  intro x hx
  obtain ⟨a,ha,hEq⟩ := mem_image.mp hx
  rw [←hEq]
  exact single_le_sum (fun b _ => h (f b)) (mem_filter.mpr ⟨ha,rfl⟩)

private theorem totient_product_lower {ι : Type} [DecidableEq ι] (p : ι → ℕ)
    (P : Finset ι) (hp : ∀ i ∈ P, (p i).Prime) :
    (∏ i ∈ P, (p i : ℝ)/2) ≤ (Nat.totient (∏ i ∈ P, p i) : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hp' := hp i (mem_insert_self _ _)
    have hprime : (p i : ℝ)/2 ≤ ((p i).totient : ℝ) := by
      rw [Nat.totient_prime hp',Nat.cast_sub hp'.pos,Nat.cast_one]
      have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast hp'.two_le
      linarith
    have h := ih (fun j hj => hp j (mem_insert_of_mem hj))
    have hmul : (((p i).totient * (∏ j ∈ P, p j).totient : ℕ) : ℝ) ≤
        (Nat.totient (p i*(∏ j ∈ P,p j)) : ℝ) := by
      exact_mod_cast Nat.totient_super_multiplicative (p i) (∏ j ∈ P,p j)
    rw [Nat.cast_mul] at hmul
    exact (mul_le_mul hprime h (by positivity) (Nat.cast_nonneg _)).trans hmul

private theorem modulus_reciprocal_le {ι : Type} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i,(p i).Prime) {e : ℕ} (he : 0 < e) :
    1/(Nat.totient (e*(∏ i,p i)) : ℝ) ≤
      (1/(Nat.totient e : ℝ)) * 2^(Fintype.card ι)*(∏ i, 1/(p i : ℝ)) := by
  have hPhi : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he
  have hProd : 0 < (∏ i, (p i : ℝ)/2) :=
    prod_pos (fun i _ => div_pos (by exact_mod_cast (hp i).pos) (by norm_num))
  have hi := totient_product_lower p univ (fun i _ => hp i)
  have heP : (e.totient : ℝ)*(∏ i, (p i : ℝ)/2) ≤
      (Nat.totient (e*(∏ i,p i)) : ℝ) := by
    have hh : ((e.totient*(∏ i, p i).totient : ℕ) : ℝ) ≤
        (Nat.totient (e*(∏ i,p i)) : ℝ) := by exact_mod_cast Nat.totient_super_multiplicative e (∏ i,p i)
    rw [Nat.cast_mul] at hh
    exact (mul_le_mul_of_nonneg_left hi hPhi.le).trans hh
  refine (one_div_le_one_div_of_le (mul_pos hPhi hProd) heP).trans_eq ?_
  simp [div_eq_mul_inv,Finset.prod_mul_distrib,mul_inv_rev,Finset.prod_inv_distrib]; ring

private theorem boundaryPrimeWords_harmonic {n r N m : ℕ} {eta : ℚ} {alpha omega : ℝ}
    (hN : 1 < (N : ℝ)) (c : CoarseGrid n) (C : ℝ)
    (hC : ∀ s ∈ boundarySlabs r eta omega c, s.width ≤ C)
    (hsmall : 2*C*logPrimeMeshStep 0 1 m*Real.log (N : ℝ) ≤ 1) :
    let Δ := logPrimeMeshStep 0 1 m
    (∑ p ∈ boundaryPrimeWords r N m eta omega alpha c, ∏ i, 1/(p i : ℝ)) ≤
      ((boundarySlabs r eta omega c).card : ℝ)*
        ((4*C*Δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha)*(1+Real.log (N : ℝ))^(4+r)) := by
  intro Δ
  let B := boundarySlabs r eta omega c
  let W (p : Fin 4 ⊕ Fin r → ℕ) := ∏ i, 1/(p i : ℝ)
  let Bank := Fintype.piFinset (fun _ : Fin 4 ⊕ Fin r => slotBank N alpha)
  have hΔ := (logPrimeMeshStep_pos (by norm_num : (0 : ℝ)<1) m).le
  have hFibre (s : Slab r) (hs : s ∈ B) :
      (∑ p ∈ slabFibre N alpha Δ s, W p) ≤
      (4*C*Δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha)*(1+Real.log (N : ℝ))^(4+r) := by
    obtain ⟨hwidth,i,hi⟩ := (mem_filter.mp hs).2
    have hR := mul_le_mul_of_nonneg_right (hC s hs) hΔ
    have hsmall' : 2*(s.width*Δ)*Real.log (N : ℝ) ≤ 1 := by
      calc
        _ ≤ 2*(C*Δ)*Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (Real.log_pos hN).le
        _ ≤ _ := by simpa only [mul_assoc] using hsmall
    have hh := affine_slot_sum hN (alpha := alpha) (mul_nonneg hwidth hΔ) hsmall' s.coef s.center i hi
    have hsize : Fintype.card (Fin 4 ⊕ Fin r) = 4+r := by simp
    calc
      _ ≤ (4*(s.width*Δ)*Real.log (N : ℝ)+1/(N : ℝ)^alpha)*
          (1+Real.log (N : ℝ))^(4+r) := by
        rw [←hsize]
        simpa only [slabFibre,W,Δ] using hh
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h := mul_le_mul_of_nonneg_right hR (Real.log_pos hN).le
        linarith only [h]
  have hUnion :
      (∑ p ∈ B.biUnion (slabFibre N alpha Δ), W p) ≤ ∑ s ∈ B, ∑ p ∈ slabFibre N alpha Δ s, W p := by
    have hU : B.biUnion (slabFibre N alpha Δ) = Bank.filter (fun p => ∃ s ∈ B,
        |(∑ i, s.coef i*slotLog N (p i))-s.center| ≤ s.width*Δ) := by
      ext p
      simp only [mem_biUnion,slabFibre,mem_filter]
      constructor
      · rintro ⟨s,hs,hp,h⟩
        exact ⟨hp,s,hs,h⟩
      · rintro ⟨hp,s,hs,h⟩
        exact ⟨s,hs,hp,h⟩
    rw [hU,sum_filter]
    simp only [slabFibre,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    split_ifs with h
    · obtain ⟨s,hs,hs'⟩ := h
      exact (by simpa only [if_pos hs'] using
        (single_le_sum (fun t (_ : t ∈ B) => show 0 ≤ if
          |(∑ i,t.coef i*slotLog N (p i))-t.center| ≤ t.width*Δ then W p else 0 from
            by split <;> positivity) hs))
    · exact sum_nonneg fun s _ => by split <;> positivity
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
  apply hUnion.trans
  calc
    _ ≤ ∑ s ∈ B, (4*C*Δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha)*(1+Real.log (N : ℝ))^(4+r) :=
      sum_le_sum hFibre
    _ = _ := by simp [B]

private def slabBudget (n R : ℕ) (eta : ℚ) (omega : ℝ) : ℝ :=
  1 + ∑ r ∈ range (R+1), ∑ c : CoarseGrid n, ∑ s ∈ boundarySlabs r eta omega c, (1+s.width)

private theorem slabBudget_pos (n R : ℕ) (eta : ℚ) (omega : ℝ) :
    0 < slabBudget n R eta omega := by
  unfold slabBudget
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ h =>
    add_nonneg zero_le_one (mem_filter.mp h).2.1

private theorem slabBudget_width {n R r : ℕ} (hr : r ≤ R) (eta : ℚ) (omega : ℝ)
    (c : CoarseGrid n) (s : Slab r) (hs : s ∈ boundarySlabs r eta omega c) :
    s.width ≤ slabBudget n R eta omega := by
  let value (j : ℕ) (k : CoarseGrid n) :=
    ∑ t ∈ boundarySlabs j eta omega k, (1+t.width)
  let total (j : ℕ) := ∑ k : CoarseGrid n, value j k
  have hv (j : ℕ) (k : CoarseGrid n) : 0 ≤ value j k :=
    sum_nonneg fun _ h => add_nonneg zero_le_one (mem_filter.mp h).2.1
  have hTotal (j : ℕ) : 0 ≤ total j := sum_nonneg fun k _ => hv j k
  calc
    s.width ≤ 1+s.width := le_add_of_nonneg_left zero_le_one
    _ ≤ value r c := single_le_sum (f := fun (t : Slab r) => 1+t.width)
      (fun _ h => add_nonneg zero_le_one (mem_filter.mp h).2.1) hs
    _ ≤ total r := single_le_sum (f := value r) (fun k _ => hv r k) (mem_univ c)
    _ ≤ ∑ j ∈ range (R+1), total j := single_le_sum (f := total) (fun j _ => hTotal j)
      (mem_range.mpr (Nat.lt_succ_of_le hr))
    _ ≤ slabBudget n R eta omega := le_add_of_nonneg_left zero_le_one

private theorem slabBudget_card (n R : ℕ) (eta : ℚ) (omega : ℝ) :
    (∑ r ∈ range (R+1), ∑ c : CoarseGrid n, ((boundarySlabs r eta omega c).card : ℝ)) ≤
      slabBudget n R eta omega := by
  unfold slabBudget
  apply le_add_of_nonneg_of_le zero_le_one
  apply sum_le_sum
  intro r _
  apply sum_le_sum
  intro c _
  calc
    _ = ∑ _ ∈ boundarySlabs r eta omega c,(1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun s hs => le_add_of_nonneg_right (mem_filter.mp hs).2.1

/-- Actual reciprocal-totient budget for the complementary marked
modulus family of the adopted P1 mask. The two errors are the mesh
width multiplied by log N, and the smallest original slot reciprocal. -/
theorem actual_whole_cell_remainder_totient_mesh_bound
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu) :
    let omega := nu*eps^2
    let alpha := min omega (417/5000 : ℝ)
    let R := ⌊(5/8 : ℝ)/omega⌋₊
    ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ), 1 < N →
      let Δ := logPrimeMeshStep 0 1 m
      2*C*Δ*Real.log (N : ℝ) ≤ 1 →
      let M := P1E0E1.pairRegion
      let w := (N : ℝ)^omega
      let rho := jointPresievedSigma n N eta w ((N : ℝ)^(nu*eps)) (nativeMask M N)
      let Q := (jointSupport n N eta w (nativeMask M N)) \
        (certifiedWholeKeys n m R eta omega M).biUnion (rankedWholeModuli N eta omega)
      (∑ q ∈ Q, |rho q|/(Nat.totient q : ℝ)) ≤
        4*2^(4+R)*C*(4*C*Δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha)*(1+Real.log (N : ℝ))^(5+R) := by
  intro omega alpha R
  let C := slabBudget n R eta omega
  refine ⟨C,slabBudget_pos n R eta omega,?_⟩
  intro N m hN Δ hsmall M w rho Q
  let Active := Q.filter (fun q => rho q ≠ 0)
  let Z := (range (R+1)).sigma fun r => (univ : Finset (CoarseGrid n)).sigma fun c =>
    Icc 1 N ×ˢ boundaryPrimeWords r N m eta omega alpha c
  let f : (Σ r : ℕ, Σ c : CoarseGrid n, ℕ × (Fin 4 ⊕ Fin r → ℕ)) → ℕ := fun p =>
    p.2.2.1*(∏ i,p.2.2.2 i)
  let H := 1+Real.log (N : ℝ)
  let cost := 4*C*Δ*Real.log (N : ℝ)+1/(N : ℝ)^alpha
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hH : 1 ≤ H := by dsimp [H]; have := Real.log_pos hn; linarith
  have hCost : 0 ≤ cost := by
    have hC := slabBudget_pos n R eta omega
    have hΔ := (logPrimeMeshStep_pos (by norm_num : (0 : ℝ)<1) m).le
    dsimp only [cost]
    positivity
  have hActive (q : ℕ) (hq : q ∈ Active) :=
    actual_joint_arithmetic_support hN heta hnu heps he (nativeMask M N) (mem_filter.mp hq).2
  have hImages : Active ⊆ Z.image f := by
    intro q hq
    obtain ⟨hqQ,hNZ⟩ := mem_filter.mp hq
    obtain ⟨_,hRest⟩ := mem_sdiff.mp hqQ
    obtain ⟨t,ht,e,ps,hqProd,hSmall,_,hR,_,hPr,hPrefix,hbd⟩ :=
      active_whole_cell_remainder_near_faces hN heta hnu heps he M hNZ hRest
    let c := U1011OriginalFifteenNativeGridCells.owner n (coordinates N t)
    have heDiv : e ∣ q := by rw [hqProd]; exact ⟨fullPrefix t*ps.prod,by ring⟩
    have hqData := hActive q hq
    have hePos : 0 < e := by
      apply Nat.pos_of_ne_zero
      intro hZero
      rw [hZero,zero_mul,mul_zero] at hqProd
      exact hqData.1.ne' hqProd
    have hqCap : (q : ℝ) < N := calc
      _ < (N : ℝ)^(153/256 : ℝ) := hqData.2.2.2.2
      _ ≤ (N : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
      _ = _ := Real.rpow_one _
    have heN : e ≤ N := (Nat.le_of_dvd hqData.1 heDiv).trans (by exact_mod_cast hqCap.le)
    let p := Sum.elim (slots t) (slotVector ps)
    have hp : p ∈ boundaryPrimeWords ps.length N m eta omega alpha c :=
      boundaryPrimeWords_mem hN (min_le_right _ _) (min_le_left _ _) ht heta
        (rfl : ps.length = ps.length) hPr hPrefix hbd
    refine mem_image.mpr ⟨⟨ps.length,c,(e,p)⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hR),
      mem_sigma.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_Icc.mpr ⟨hePos,heN⟩,hp⟩⟩⟩,?_⟩
    change e*(∏ i, p i) = q
    rw [hqProd,Fintype.prod_sum_type]
    have hps : (∏ i : Fin ps.length, slotVector ps i) = ps.prod := by
      rw [←List.prod_ofFn,ofFn_slotVector]
    change e*(fullPrefix t*(∏ i : Fin ps.length, slotVector ps i)) = _
    rw [hps]
    ring
  have hSum (r : ℕ) (hr : r ∈ range (R+1)) (c : CoarseGrid n) :
      (∑ x ∈ Icc 1 N ×ˢ boundaryPrimeWords r N m eta omega alpha c,
        1/(Nat.totient (x.1*(∏ i,x.2 i)) : ℝ)) ≤
        (4*2^(4+R)*H^(5+R)*cost)*((boundarySlabs r eta omega c).card : ℝ) := by
    let U := boundaryPrimeWords r N m eta omega alpha c
    have hr' := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hwidth := boundaryPrimeWords_harmonic (r := r) (alpha := alpha) (m := m) hn c C
      (slabBudget_width hr' eta omega c) hsmall
    have hwidth' : (∑ p ∈ U, ∏ i, 1/(p i : ℝ)) ≤
        ((boundarySlabs r eta omega c).card : ℝ)*(cost*H^(4+R)) := by
      exact hwidth.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hH (by omega)) hCost) (Nat.cast_nonneg _))
    have hPhi := sum_reciprocal_totient_le_log N
    rw [max_eq_right hn.le] at hPhi
    let power : ℝ := 2^(4+R)
    have hp2 : (2 : ℝ)^(4+r) ≤ power :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [sum_product]
    calc
      _ ≤ ∑ e ∈ Icc 1 N, ∑ p ∈ U, (1/(Nat.totient e : ℝ))*power*(∏ i, 1/(p i : ℝ)) := by
        apply sum_le_sum
        intro e he
        apply sum_le_sum
        intro p hp
        have hh := modulus_reciprocal_le p (mem_filter.mp hp).2 (mem_Icc.mp he).1
        rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp2 (by positivity)) (by positivity))
      _ = (∑ e ∈ Icc 1 N, 1/(Nat.totient e : ℝ))*power*(∑ p ∈ U, ∏ i, 1/(p i : ℝ)) := by
        simp only [←mul_sum,←sum_mul]
      _ ≤ (4*H)*power*(((boundarySlabs r eta omega c).card : ℝ)*(cost*H^(4+R))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hPhi (by positivity)) hwidth'
          (sum_nonneg fun _ _ => by positivity) (by dsimp [H,power]; positivity)
      _ = _ := by
        rw [show 5+R = (4+R)+1 by omega,pow_succ]
        dsimp [power]
        ring
  calc
    _ = ∑ q ∈ Active, |rho q|/(Nat.totient q : ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hn
      have hh : rho q = 0 := by by_contra hf; exact hn (mem_filter.mpr ⟨hq,hf⟩)
      simp only [hh,abs_zero,zero_div]
    _ ≤ ∑ q ∈ Active, 1/(Nat.totient q : ℝ) :=
      sum_le_sum fun q hq => div_le_div_of_nonneg_right (hActive q hq).2.2.2.1 (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ Z.image f, 1/(Nat.totient q : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hImages (fun _ _ _ => by positivity)
    _ ≤ ∑ u ∈ Z, 1/(Nat.totient (f u) : ℝ) :=
      image_sum_le_sum_nonnegative Z f _ (fun _ => by positivity)
    _ ≤ ∑ r ∈ range (R+1), ∑ c : CoarseGrid n,
        (4*2^(4+R)*H^(5+R)*cost)*((boundarySlabs r eta omega c).card : ℝ) := by
      simp only [Z,sum_sigma,f]
      exact sum_le_sum fun r hr => sum_le_sum fun c _ => hSum r hr c
    _ = (4*2^(4+R)*H^(5+R)*cost)*
        (∑ r ∈ range (R+1), ∑ c : CoarseGrid n, ((boundarySlabs r eta omega c).card : ℝ)) := by
      simp only [mul_sum]
    _ ≤ (4*2^(4+R)*H^(5+R)*cost)*C := mul_le_mul_of_nonneg_left
      (slabBudget_card n R eta omega) (by positivity)
    _ = _ := by dsimp [H,cost]; ring

open Filter
open scoped Topology
open Real Asymptotics

/-- The literal uncovered original modulus family has arbitrary
reciprocal-totient log saving on the same growing fine meshes used by
the retained Medium estimate. -/
theorem eventually_actual_whole_cell_remainder_totient_log_saving
    (n P : ℕ) (eta : ℚ) (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu) :
    let omega := nu*eps^2
    let R := ⌊(5/8 : ℝ)/omega⌋₊
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ᶠ N : ℕ in atTop,
        let m := ⌈Real.log (N : ℝ)^J⌉₊
        let M := P1E0E1.pairRegion
        let w := (N : ℝ)^omega
        let rho := jointPresievedSigma n N eta w ((N : ℝ)^(nu*eps)) (nativeMask M N)
        let Q := (jointSupport n N eta w (nativeMask M N)) \
          (certifiedWholeKeys n m R eta omega M).biUnion (rankedWholeModuli N eta omega)
        (∑ q ∈ Q, |rho q|/(Nat.totient q : ℝ)) ≤ D/Real.log (N : ℝ)^P := by
  intro omega R
  let alpha := min omega (417/5000 : ℝ)
  have ha : 0 < alpha := by
    apply lt_min
    · dsimp [omega]; positivity
    · norm_num
  obtain ⟨C,hC,hMesh⟩ := actual_whole_cell_remainder_totient_mesh_bound n eta heta hnu heps he
  let A := P+(5+R)
  let J := A+1
  let D : ℝ := 4*2^(4+R)*C*(4*C+1)*2^(5+R)
  refine ⟨J,by dsimp [J]; omega,D,by dsimp [D]; positivity,?_⟩
  have hPower : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ)^A ≤ (N : ℝ)^alpha := by
    have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) ha).bound (show (0 : ℝ) < 1 by norm_num)
    have hh := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [hh,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with N hN hL
    change 1 ≤ Real.log (N : ℝ) at hL
    change ‖(Real.log (N : ℝ))^(A : ℝ)‖ ≤ 1*‖(N : ℝ)^alpha‖ at hN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),one_mul,Real.rpow_natCast] at hN
    exact hN
  have hLarge : ∀ᶠ N : ℕ in atTop, max 1 (2*C) ≤ Real.log (N : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hPower,hLarge,eventually_ge_atTop (2 : ℕ)] with N hNpow hNlog hN
  intro m M w rho Q
  let L := Real.log (N : ℝ)
  let Δ := logPrimeMeshStep 0 1 m
  have hL : 1 ≤ L := (le_max_left _ _).trans hNlog
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : Δ*L ≤ 1/L^A := by
    have hm : L^J ≤ (m : ℝ)+1 := (Nat.le_ceil _).trans (by linarith)
    have h := one_div_le_one_div_of_le (pow_pos hLp J) hm
    have hLmul := mul_le_mul_of_nonneg_right h hLp.le
    calc
      _ = (1/((m : ℝ)+1))*L := by simp [Δ,logPrimeMeshStep]
      _ ≤ (1/L^J)*L := hLmul
      _ = _ := by
        dsimp only [J]
        rw [pow_succ]
        field_simp
  have hSmall : 2*C*Δ*L ≤ 1 := by
    have hLA : L ≤ L^A := by
      simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ A by dsimp [A]; omega))
    calc
      _ = (2*C)*(Δ*L) := by ring
      _ ≤ (2*C)*(1/L^A) := mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ ≤ _ := by
        rw [mul_one_div]
        exact (div_le_one (pow_pos hLp A)).mpr ((le_max_right _ _).trans (hNlog.trans hLA))
  have hRounding : 1/(N : ℝ)^alpha ≤ 1/L^A := one_div_le_one_div_of_le (pow_pos hLp A) hNpow
  have hBudget : 4*C*Δ*L+1/(N : ℝ)^alpha ≤ (4*C+1)*(1/L^A) := by
    nlinarith only [mul_le_mul_of_nonneg_left hΔ (by positivity : 0 ≤ 4*C),hRounding]
  have hH : 1+L ≤ 2*L := by linarith only [hL]
  have h := hMesh N m (by omega) hSmall
  refine h.trans ?_
  calc
    _ ≤ 4*2^(4+R)*C*((4*C+1)*(1/L^A))*(2*L)^(5+R) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hBudget (by positivity)
      · exact pow_le_pow_left₀ (by positivity) hH _
      · positivity
      · positivity
    _ = _ := by
      dsimp [D,A]
      rw [mul_pow,pow_add L P (5+R)]
      change _ = _ / L^P
      field_simp

end
end ImbalancedChen.P5Z.All16MarkedCommonFineSource

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators Topology
open All16MarkedCommonFineSource OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open ImbalancedChen.Certificates.PairedV2.FullMask
open private singletonWeight singleton_signed_eq jointSingletonUpper jointSingletonTrim
  from ImbalancedChen.P3BActualJointSingleton
open private card_filter_modEq_le_prefix from ImbalancedChen.Part3RoughAuxiliarySW
set_option autoImplicit false

private theorem singleton_remainder_kernel_bound (N q : ℕ) {f : ℕ → ℝ}
    (hq : 0 < q) (hqN : q ≤ N) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    |finitePrimitiveDiscrepancy (chenPrimePrefix N) f N q| ≤
      4*(N : ℝ)/(Nat.totient q : ℝ) := by
  let S := chenPrimePrefix N
  let A := ∑ p ∈ S, if Nat.ModEq q p N then f p else 0
  let B := ∑ p ∈ S, (if p.Coprime q then f p else 0)/(Nat.totient q : ℝ)
  have hA0 : 0 ≤ A := sum_nonneg fun p _ => by split_ifs <;> first | exact (hf p).1 | positivity
  have hB0 : 0 ≤ B := sum_nonneg fun p _ =>
    div_nonneg (by split_ifs <;> first | exact (hf p).1 | positivity) (Nat.cast_nonneg _)
  have hCard : (S.card : ℝ) ≤ 2*N := by
    have hS : S ⊆ range (N+1) := fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (mem_chenPrimePrefix.mp hp).1)
    have h := card_le_card hS
    rw [card_range] at h
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (hq.trans_le hqN)
    have hh : (S.card : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast h
    linarith only [hh,hN]
  have hA : A ≤ 3*(N : ℝ)/(Nat.totient q : ℝ) := by
    have hS : S ⊆ Ioc 0 N := by
      intro p hp
      obtain ⟨hle,hprime⟩ := mem_chenPrimePrefix.mp hp
      exact mem_Ioc.mpr ⟨hprime.pos,hle⟩
    have hAeq : A = ∑ p ∈ S.filter (fun p => Nat.ModEq q p N), f p := by
      unfold A
      rw [sum_filter]
    have hqP : (0 : ℝ) < q := by exact_mod_cast hq
    have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have hqFrac : 1 ≤ (N : ℝ)/q := (le_div_iff₀ hqP).mpr (by simpa only [one_mul] using hqN')
    have hPhi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [hAeq]
    calc
      _ ≤ ∑ _ ∈ S.filter (fun p => Nat.ModEq q p N), (1 : ℝ) := sum_le_sum fun p _ => (hf p).2
      _ = ((S.filter (fun p => Nat.ModEq q p N)).card : ℝ) := by simp
      _ ≤ (N : ℝ)/q+2 := card_filter_modEq_le_prefix S N q N hS hq
      _ ≤ 3*(N : ℝ)/(q : ℝ) := by rw [mul_div_assoc]; linarith
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hPhi (by exact_mod_cast Nat.totient_le q)
  have hB : B ≤ 2*(N : ℝ)/(Nat.totient q : ℝ) := by
    have hPhi : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
    calc
      _ ≤ ∑ _ ∈ S, (1 : ℝ)/(Nat.totient q : ℝ) := by
        apply sum_le_sum
        intro p _
        split_ifs with hp
        · exact div_le_div_of_nonneg_right (hf p).2 hPhi
        · rw [zero_div]
          positivity
      _ = (S.card : ℝ)/(Nat.totient q : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right hCard hPhi
  rw [finitePrimitiveDiscrepancy_eq_sum,sum_sub_distrib]
  change |A-B| ≤ _
  apply abs_le.mpr
  have hNonneg : 0 ≤ (N : ℝ)/(Nat.totient q : ℝ) := by positivity
  constructor <;> linarith only [hA0,hB0,hA,hB,hNonneg,
    show 3*(N : ℝ)/(Nat.totient q : ℝ) = 3*((N : ℝ)/(Nat.totient q : ℝ)) by ring,
    show 2*(N : ℝ)/(Nat.totient q : ℝ) = 2*((N : ℝ)/(Nat.totient q : ℝ)) by ring,
    show 4*(N : ℝ)/(Nat.totient q : ℝ) = 4*((N : ℝ)/(Nat.totient q : ℝ)) by ring]

/-- The original signed smooth singleton gets arbitrary log accuracy
on the uncovered marked moduli of the adopted P1 mask. The original
low-modulus restriction may be imposed on this same remainder. -/
theorem eventually_actual_joint_singleton_boundary_log_saving
    (n P : ℕ) (eta : ℚ) (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu) :
    let omega := nu*eps^2
    let R := ⌊(5/8 : ℝ)/omega⌋₊
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ᶠ N : ℕ in atTop, ∀ κ : ℝ, ∀ keep : ℕ → Prop, ∀ _ : DecidablePred keep,
        let m := ⌈Real.log (N : ℝ)^J⌉₊
        let M := P1E0E1.pairRegion
        let w := (N : ℝ)^omega
        let rho := jointPresievedSigma n N eta w ((N : ℝ)^(nu*eps)) (nativeMask M N)
        let Q := (jointSupport n N eta w (nativeMask M N)) \
          (certifiedWholeKeys n m R eta omega M).biUnion (rankedWholeModuli N eta omega)
        |primeProductSignedError 1 N N (Q.filter keep) rho (jointSingletonSmoothWeight 3 N κ)| ≤
          D*(N : ℝ)/Real.log (N : ℝ)^P := by
  intro omega R
  obtain ⟨J,hJ,C,hC,hBudget⟩ := eventually_actual_whole_cell_remainder_totient_log_saving n P eta heta
    hnu heps he
  refine ⟨J,hJ,4*C,by positivity,?_⟩
  filter_upwards [hBudget,eventually_ge_atTop (2 : ℕ)] with N hBudgetN hN
  intro κ keep _ m M w rho Q
  let f (p : ℕ) := jointSingletonUpper 3 N p *
    jointSingletonTrim ((p : ℝ)/(N : ℝ)^(1-κ))
  have hf (p : ℕ) : 0 ≤ f p ∧ f p ≤ 1 := by
    unfold f jointSingletonUpper jointSingletonTrim
    exact ⟨mul_nonneg (smoothGateUpperStep_nonneg _ _) (smoothGateUpperStep_nonneg _ _),
      mul_le_one₀ (smoothGateUpperStep_le_one _ _) (smoothGateUpperStep_nonneg _ _)
        (smoothGateUpperStep_le_one _ _)⟩
  have hWeight : jointSingletonSmoothWeight 3 N κ = singletonWeight N f := by
    funext t
    simp only [jointSingletonSmoothWeight,singletonWeight,f,labelledProduct,Fin.prod_univ_one]
  rw [hWeight,singleton_signed_eq]
  have hTerm (q : ℕ) :
      |rho q * finitePrimitiveDiscrepancy (chenPrimePrefix N) f N q| ≤
        4*(N : ℝ)*(|rho q|/(Nat.totient q : ℝ)) := by
    by_cases h : rho q = 0
    · simp [h]
    have hArt := actual_joint_arithmetic_support (by omega : 1 < N) heta hnu heps he
      (nativeMask M N) h
    have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hq : (q : ℝ) ≤ N := calc
      _ ≤ (N : ℝ)^(153/256 : ℝ) := hArt.2.2.2.2.le
      _ ≤ (N : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
      _ = _ := Real.rpow_one _
    rw [abs_mul]
    calc
      _ ≤ |rho q| * (4*(N : ℝ)/(Nat.totient q : ℝ)) :=
        mul_le_mul_of_nonneg_left (singleton_remainder_kernel_bound N q hArt.1 (by exact_mod_cast hq) hf)
          (abs_nonneg _)
      _ = _ := by ring
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ Q.filter keep, 4*(N : ℝ)*(|rho q|/(Nat.totient q : ℝ)) :=
      sum_le_sum fun q _ => hTerm q
    _ ≤ ∑ q ∈ Q, 4*(N : ℝ)*(|rho q|/(Nat.totient q : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 4*(N : ℝ)*∑ q ∈ Q, |rho q|/(Nat.totient q : ℝ) := by rw [mul_sum]
    _ ≤ 4*(N : ℝ)*(C/Real.log (N : ℝ)^P) := mul_le_mul_of_nonneg_left hBudgetN (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
