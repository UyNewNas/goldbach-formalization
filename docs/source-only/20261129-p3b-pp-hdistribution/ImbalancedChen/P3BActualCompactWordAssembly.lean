import ImbalancedChen.P3BActualCompactWordMediumReturn

/-! Exact finite cover of the compact words in the frozen signed PP sum.
Ranks and fine-label alphabets have size bounded before the target varies. -/

namespace ImbalancedChen.P5Z.ActualCompactWordAssembly

noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open Part3 Part3.ActualWFineWordAdapter
open ActualCompactWordCoefficient ActualCompactWeightedSlots ActualCompactWordMediumReturn

private def fineLabels (k : ℕ) (mesh : ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => range (⌊thirdPrefixRho / mesh⌋₊ + 1)

private def slotPrimes {k m : ℕ} (N : ℕ) (mesh : ℝ)
    (carrier : List ℕ) (j : ActualExtendedThirdDyadicLabel m)
    (label : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (actualPrimeFineLabelFinset N mesh (label i)).filter fun p =>
    p ∈ carrier ∧ ∀ hi : i.val < 3,
      Real.log (p : ℝ) / Real.log N ∈
        Set.Ico (actualExtendedThirdDyadicLo m j ⟨i.val,hi⟩)
          (actualExtendedThirdDyadicHi m j ⟨i.val,hi⟩)

private theorem fine_label_mem {N p cap : ℕ} {mesh w : ℝ}
    (hN : 1 < N) (hmesh : 0 < mesh)
    (hp : p ∈ roughPrimeUniverse N cap w ((N : ℝ)^thirdPrefixRho)) :
    let ell := ⌊(Real.log (p : ℝ) / Real.log N) / mesh⌋₊
    ell ∈ range (⌊thirdPrefixRho / mesh⌋₊ + 1) ∧
      p ∈ actualPrimeFineLabelFinset N mesh ell := by
  intro ell
  let y := Real.log (p : ℝ) / Real.log N
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hlog := Real.log_pos hN1
  have hprime := mem_roughPrimeUniverse_prime hp
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have hy₀ : 0 ≤ y := div_nonneg (Real.log_natCast_nonneg _) hlog.le
  have hy : y ≤ thirdPrefixRho := by
    apply (div_le_iff₀ hlog).2
    have hu := Real.log_le_log hp₀ (mem_roughPrimeUniverse_upper hp).le
    rwa [Real.log_rpow hN₀] at hu
  have hlo : mesh * (ell : ℝ) ≤ y := by
    rw [mul_comm]
    exact (le_div_iff₀ hmesh).mp (Nat.floor_le (div_nonneg hy₀ hmesh.le))
  have hhi : y < mesh * ((ell : ℝ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hmesh).mp (Nat.lt_floor_add_one (y/mesh))
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor
      (div_le_div_of_nonneg_right hy hmesh.le))), mem_actualPrimeFineLabelFinset.mpr
    ⟨hprime,mem_roughPrimeUniverse_not_dvd hp,?_,?_⟩⟩
  · rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hN₀ _) hp₀, Real.log_rpow hN₀]
    exact (le_div_iff₀ hlog).mp hlo
  · rw [← Real.log_lt_log_iff hp₀ (Real.rpow_pos_of_pos hN₀ _), Real.log_rpow hN₀]
    exact (div_lt_iff₀ hlog).mp hhi

private theorem head_mem_of_word {k m N : ℕ} (hk : 3 ≤ k)
    {j : ActualExtendedThirdDyadicLabel m} {p : Fin k → ℕ} {carrier : List ℕ}
    (hp : List.ofFn p ∈ cellWords m N carrier j) (i : Fin 3) :
    Real.log (p (Fin.castLE hk i) : ℝ) / Real.log N ∈
      Set.Ico (actualExtendedThirdDyadicLo m j i) (actualExtendedThirdDyadicHi m j i) := by
  have hcell := (mem_filter.mp hp).2.2
  have hi : i.val < ((List.ofFn p).take 3).length := by
    simp only [List.length_take,List.length_ofFn,min_eq_left hk]
    exact i.isLt
  have hx : (rosserAncestor 3 (List.ofFn p).reverse).reverse = (List.ofFn p).take 3 := by
    unfold rosserAncestor
    rw [List.reverse_drop,List.reverse_reverse,List.length_reverse,List.length_ofFn]
    congr 1
    omega
  have hcoord := hcell.1 i (Set.mem_univ _)
  simpa only [primeHistoryLogCoordinates,primeHistoryTuple,hx,
    List.getD_eq_getElem _ _ hi,List.getElem_take,List.getElem_ofFn,Fin.castLE] using hcoord

private theorem sum_cell_rank_eq_fine_boxes {k m N cap : ℕ} (hk : 3 ≤ k) (hN : 1 < N)
    {mesh w : ℝ} (hmesh : 0 < mesh)
    (j : ActualExtendedThirdDyadicLabel m) (H : List ℕ → ℂ) :
    let carrier := roughPrimeUniverse N cap w ((N : ℝ)^thirdPrefixRho)
    let V := cellWords m N carrier j
    (∑ ps ∈ V with ps.length = k, H ps) =
      ∑ label ∈ fineLabels k mesh,
        ∑ ps ∈ V with ps ∈ (Fintype.piFinset (slotPrimes N mesh carrier j label)).image List.ofFn,
          H ps := by
  intro carrier V
  classical
  let W := V.filter (fun ps => ps.length = k)
  let test (label : Fin k → ℕ) (ps : List ℕ) :=
    ps ∈ (Fintype.piFinset (slotPrimes N mesh carrier j label)).image List.ofFn
  symm
  calc
    _ = ∑ label ∈ fineLabels k mesh, ∑ ps ∈ W, if test label ps then H ps else 0 := by
      refine sum_congr rfl fun label _ => ?_
      rw [← sum_filter]
      congr 1
      ext ps
      simp only [W,mem_filter]
      exact ⟨fun ⟨hV,hps⟩ => ⟨⟨hV,by
        obtain ⟨p,_,rfl⟩ := mem_image.mp hps
        exact List.length_ofFn⟩,hps⟩,fun hps => ⟨hps.1.1,hps.2⟩⟩
    _ = ∑ ps ∈ W, ∑ label ∈ fineLabels k mesh, if test label ps then H ps else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun ps hps => ?_
      obtain ⟨hV,hlen⟩ := mem_filter.mp hps
      let p : Fin k → ℕ := fun i => ps.get (Fin.cast hlen.symm i)
      have hp : List.ofFn p = ps := by
        cases hlen
        exact List.ofFn_getElem
      have hcarrier (i : Fin k) : p i ∈ carrier :=
        (List.mem_sublists.mp (List.mem_toFinset.mp (mem_filter.mp hV).1)).subset (List.get_mem _ _)
      let label (i : Fin k) := ⌊(Real.log (p i : ℝ)/Real.log N)/mesh⌋₊
      have hlabel : label ∈ fineLabels k mesh :=
        Fintype.mem_piFinset.mpr fun i => (fine_label_mem hN hmesh (hcarrier i)).1
      have htest : test label ps := by
        refine mem_image.mpr ⟨p,Fintype.mem_piFinset.mpr fun i => ?_, hp⟩
        refine mem_filter.mpr ⟨(fine_label_mem hN hmesh (hcarrier i)).2,hcarrier i,?_⟩
        intro hi
        exact head_mem_of_word hk (hp.symm ▸ hV) ⟨i.val,hi⟩
      have hunique (l : Fin k → ℕ) (hl : test l ps) : l = label := by
        obtain ⟨q,hq,hqps⟩ := mem_image.mp hl
        have hqp : q = p := List.ofFn_injective (hqps.trans hp.symm)
        subst q
        ext i
        by_contra hn
        have he := actualPrimeFineLabelFinset_disjoint hN.le hmesh.le hn
        exact disjoint_left.mp he
          (mem_filter.mp (Fintype.mem_piFinset.mp hq i)).1
          (fine_label_mem hN hmesh (hcarrier i)).2
      rw [sum_eq_single label]
      · rw [if_pos htest]
      · intro l _ hl
        rw [if_neg (fun ht => hl (hunique l ht))]
      · exact fun hn => (hn hlabel).elim
private abbrev Rank (R : ℕ) := {k : Fin (R+1) // 3 ≤ k.val}

private theorem sum_cell_eq_ranks {m N cap : ℕ} {e epsilon : ℝ}
    (hN : 1 < N) (he : 0 ≤ e) (hε : 0 < epsilon)
    (j : ActualExtendedThirdDyadicLabel m) (H : List ℕ → ℂ) :
    let R := ⌈(VariableEnvelope.cap - 2*e) / epsilon^2⌉₊
    let V := cellWords m N (roughPrimeUniverse N cap ((N : ℝ)^epsilon^2)
      ((N : ℝ)^thirdPrefixRho)) j
    let F := fun ps => if wordFitsCell e m N j ps then H ps else 0
    (∑ ps ∈ V, F ps) = ∑ k : Rank R, ∑ ps ∈ V with ps.length = k.val.val, F ps := by
  intro R V F
  symm
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ps hps => ?_
  by_cases hfit : wordFitsCell e m N j ps
  · have hlo := (mem_filter.mp hps).2.1
    have hbound := cell_word_rank_lt hN he hε hps hfit
    have hhi : ps.length ≤ R := by
      exact_mod_cast hbound.le.trans (Nat.le_ceil _)
    let r : Rank R := ⟨⟨ps.length, Nat.lt_succ_of_le hhi⟩,hlo⟩
    rw [sum_eq_single r]
    · rw [if_pos rfl]
    · intro k _ hne
      apply if_neg
      intro h
      exact hne (Subtype.ext (Fin.ext h.symm))
    · simp
  · simp [F,hfit]

open P3BActualMediumFamily HBRightClosedDyadicRoles P3BActualAttachedCoarseCap
open ImbalancedChen.Part3.M001.F041Drappeau20261203 MeasureTheory

/-- The original compact tagged support at rough rank at least three. -/
def highRankModuli (e h epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  let w := (N : ℝ)^epsilon^2
  let S := actualSmallRosserSupport N (cap N) w
  let R := fixedRoughSupport (actualExtendedThirdCompactUpperPolicy e h m N false)
    N (cap N) w ((N : ℝ)^thirdPrefixRho)
  smallRoughModuli S (R.filter fun d => 3 ≤ d.primeFactorsList.length)

set_option maxHeartbeats 1600000 in
/-- Every compact high-rank modulus is paid in the same actual F040 owner
discrepancy, with the exact frozen sign and the original coprime mean. The
fine mesh is fixed after the finite rank bound and before the target. -/
theorem eventually_signed_compact_high_rank_owner_saving
    (K : ℕ) (hK : 2 ≤ K)
    {b trim width e h epsilon ζ κ : ℝ} {m : ℕ}
    (hwidth : 0 < width) (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1 / (1 + κ) < 1 - trim - width)
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hε₀ : 0 < epsilon) (hε : epsilon ≤ e / 128)
    (halign : h + actualExtendedThirdDyadicStep m ≤ epsilon^2)
    (hζ : 0 < ζ) (hζmax : ζ ≤ e / 128)
    (cap : ℕ → ℕ) (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1 / 4 : ℝ) ((((ζ / 2000) / 280) / 8) / (44 * (κ + 120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := highRankModuli e h epsilon m N cap
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h m M false) cap N
      ∀ s : Row K b trim width ζ, s.N = N → ∀ owner ∈ s.ownerBank,
        ‖∑ q ∈ Q, (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q‖ ≤
          D * N / Real.log N ^ A := by
  let R := ⌈(VariableEnvelope.cap - 2*e) / epsilon^2⌉₊
  let mesh := e / (128*((R : ℝ)+1))
  let C := actualExtendedThirdCompactCells e h m
  have hmesh : 0 < mesh := by dsimp [mesh]; positivity
  have hscale : mesh*((R : ℝ)+1) = e/128 := by
    dsimp only [mesh]
    have hr : ((R : ℝ)+1) ≠ 0 := by positivity
    field_simp
  have hcost (k : Rank R) : mesh*((k.val.val : ℝ)+1) ≤ e/2 := by
    have hk : k.val.val ≤ R := Nat.le_of_lt_succ k.val.isLt
    have hc := mul_le_mul_of_nonneg_left (show (k.val.val : ℝ)+1 ≤ (R : ℝ)+1 by exact_mod_cast Nat.succ_le_succ hk)
      hmesh.le
    rw [hscale] at hc
    linarith
  have hmeshmax : mesh ≤ e/64 := by
    have hx : mesh*1 ≤ mesh*((R : ℝ)+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg R)) hmesh.le
    rw [mul_one,hscale] at hx
    linarith
  let carrier (N : ℕ) := roughPrimeUniverse N (cap N) ((N : ℝ)^epsilon^2) ((N : ℝ)^thirdPrefixRho)
  let small (N : ℕ) := actualSmallRosserSupport N (cap N) ((N : ℝ)^epsilon^2)
  let F (N a : ℕ) (j : ActualExtendedThirdDyadicLabel m) (d : MediumAtom) (ps : List ℕ) :=
    if wordFitsCell e m N j ps then
      signedSmall N (cap N) ((N : ℝ)^epsilon^2) ((N : ℝ)^epsilon) ps.length a *
        d.discrepancy (a*ps.prod)
    else 0
  have hSlice (k : Rank R) :
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s : Row K b trim width ζ, s.N = N → ∀ owner ∈ s.ownerBank,
          ‖∑ a ∈ small N, ∑ j ∈ C, ∑ ps ∈ (cellWords m N (carrier N) j) with ps.length = k.val.val,
            F N a j (s.ownerAtom owner) ps‖ ≤ D * N / Real.log N ^ A := by
    obtain ⟨D,hD,hDsave⟩ := eventually_signed_compact_word_box_owner_saving K hK
      k.val.val k.property (b := b) (h := h) hwidth hκ hκmax hgap he₀ he hm hmesh.le hmeshmax
      hε₀ hε hζ hζmax J hJ t khol RM RH lambda RE inputs A
    let L := fineLabels k.val.val mesh
    refine ⟨((C.card : ℝ)*L.card+1)*D, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ),hDsave] with N hN hDsave
    intro s hNs owner ho
    let box (j : ActualExtendedThirdDyadicLabel m) (label : Fin k.val.val → ℕ) :=
      (cellWords m N (carrier N) j).filter
        (fun ps => ps ∈ (Fintype.piFinset (slotPrimes N mesh (carrier N) j label)).image List.ofFn)
    have hsum : (∑ a ∈ small N, ∑ j ∈ C, ∑ ps ∈ cellWords m N (carrier N) j with ps.length = k.val.val,
        F N a j (s.ownerAtom owner) ps) =
        ∑ j ∈ C, ∑ label ∈ L, ∑ a ∈ small N, ∑ ps ∈ box j label, F N a j (s.ownerAtom owner) ps := by
      calc
        _ = ∑ a ∈ small N, ∑ j ∈ C, ∑ label ∈ L,
            ∑ ps ∈ box j label, F N a j (s.ownerAtom owner) ps := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
          exact sum_cell_rank_eq_fine_boxes k.property (by omega : 1 < N) hmesh j
            (F N a j (s.ownerAtom owner))
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_comm
    have hpay (j : ActualExtendedThirdDyadicLabel m) (hj : j ∈ C) (label : Fin k.val.val → ℕ) :
        ‖∑ a ∈ small N, ∑ ps ∈ box j label, F N a j (s.ownerAtom owner) ps‖ ≤
          D * N / Real.log N ^ A :=
      hDsave s hNs owner ho (cap N) j hj label (slotPrimes N mesh (carrier N) j label) (hcost k)
        (fun i => filter_subset _ _) (fun i p hp => (mem_filter.mp hp).2.1)
        (fun i p hp => (mem_filter.mp hp).2.2 i.isLt)
    rw [hsum]
    calc
      _ ≤ ∑ _j ∈ C, ∑ _l ∈ L, D * (N : ℝ) / Real.log N ^ A :=
        (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
          (norm_sum_le _ _).trans (sum_le_sum fun l _ => hpay j hj l))
      _ = ((C.card : ℝ)*L.card) * (D * N / Real.log N ^ A) := by simp [mul_assoc]
      _ ≤ ((C.card : ℝ)*L.card+1) * (D * N / Real.log N ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  choose D hD hpay using hSlice
  refine ⟨(∑ k : Rank R, D k)+1, by
    have hn : 0 ≤ ∑ k : Rank R, D k := sum_nonneg fun k _ => (hD k).le
    linarith, ?_⟩
  have hAll := Filter.eventually_all.2 hpay
  filter_upwards [eventually_ge_atTop (2 : ℕ),hAll] with N hN hpay
  intro Q ρ s hNs owner ho
  let d := s.ownerAtom owner
  have hsplit : (∑ q ∈ Q, (ρ q : ℂ) * d.discrepancy q) =
      ∑ k : Rank R, ∑ a ∈ small N, ∑ j ∈ C,
        ∑ ps ∈ cellWords m N (carrier N) j with ps.length = k.val.val, F N a j d ps := by
    have heq := sum_attachedUpperCoefficient_high_rank_eq_cell_words (e := e)
      (epsilon := epsilon) cap (by omega : 1 < N) he₀ he (hm.trans (by linarith)) halign d.discrepancy
    change (∑ q ∈ Q, (ρ q : ℂ) * d.discrepancy q) =
      ∑ a ∈ small N, ∑ j ∈ C, ∑ ps ∈ cellWords m N (carrier N) j, F N a j d ps at heq
    rw [heq]
    calc
      _ = ∑ a ∈ small N, ∑ j ∈ C, ∑ k : Rank R,
          ∑ ps ∈ cellWords m N (carrier N) j with ps.length = k.val.val, F N a j d ps := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
        exact sum_cell_eq_ranks (by omega : 1 < N) he₀.le hε₀ j
          (fun ps => signedSmall N (cap N) ((N : ℝ)^epsilon^2) ((N : ℝ)^epsilon)
            ps.length a * d.discrepancy (a*ps.prod))
      _ = ∑ a ∈ small N, ∑ k : Rank R, ∑ j ∈ C,
          ∑ ps ∈ cellWords m N (carrier N) j with ps.length = k.val.val, F N a j d ps :=
        sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_comm
  change ‖∑ q ∈ Q, (ρ q : ℂ) * d.discrepancy q‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ k : Rank R, D k * (N : ℝ) / Real.log N ^ A :=
      (norm_sum_le _ _).trans (sum_le_sum fun k _ => hpay k s hNs owner ho)
    _ = (∑ k : Rank R, D k) * N / Real.log N ^ A := by rw [sum_mul,sum_div]
    _ ≤ _ := by gcongr; linarith


end
end ImbalancedChen.P5Z.ActualCompactWordAssembly
