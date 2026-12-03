import ImbalancedChen.P3BActualCompactLeadingWordMedium

/-! The original compact selected blocks in rows 2, 3, 6 and 7.
Every capacity decision uses the same original fine-label endpoints. -/
namespace ImbalancedChen.P5Z.ActualCompactSelectedWordMedium

noncomputable section
open Classical Filter
open Part3.ActualWFineWordAdapter Part3.ActualWThreeCapacityRun
open Part3.ActualWResidualCompletion Part3.ActualWCloseFullRepair
open Part3.ActualWCloseSameKeyMonomials Part3.ActualWSameKeyMonomials
open ActualCompactWordCoefficient VariableEnvelope
open U1011OriginalFifteenMediumNumericGates (NumericGates innerQuery)
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open private compact_word_support fine_word_squares squares_on_labels eventually_inner_query_bounds
  medium_box_with_small from ImbalancedChen.P3BActualCompactLeadingWordMedium

/-- The selected occurrences of the four remaining non-W winners. -/
inductive Selection
  | xy | xyz | xz | yz
  deriving DecidableEq

def Selection.winner : Selection → Fin 8
  | .xy => 2
  | .xyz => 3
  | .xz => 6
  | .yz => 7

def Selection.front : Selection → List (Fin 3)
  | .xy => [0, 1]
  | .xyz => [0, 1, 2]
  | .xz => [0, 2]
  | .yz => [1, 2]

def Selection.complement : Selection → List (Fin 3)
  | .xy => [2]
  | .xyz => []
  | .xz => [1]
  | .yz => [0]

def Selection.parameter {m : ℕ} (r : Selection) (e : ℝ) (j : ActualExtendedThirdDyadicLabel m)
    (t : Fin 3 → ℝ) : ℝ :=
  match r with
  | .xy | .xyz => actualExtendedThirdBaseParameter e m j
  | .xz => actualExtendedThirdPairParameter e m j t false
  | .yz => actualExtendedThirdPairParameter e m j t true

private def Selection.mass (r : Selection) (u : Fin 3 → ℝ) : ℝ :=
  (r.front.map u).sum

private def Selection.firstSquare (r : Selection) (u : Fin 3 → ℝ) : ℝ :=
  r.mass u + 2 * (r.complement.map u).sum

private theorem Selection.perm {α : Type*} (r : Selection) (p : Fin 3 → α) (tail : List α) :
    ((r.front.map p) ++ (r.complement.map p ++ tail)).Perm (p 0 :: p 1 :: p 2 :: tail) := by
  cases r
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact (List.Perm.swap (p 1) (p 2) tail).cons (p 0)
  · exact ((List.Perm.swap (p 0) (p 2) tail).cons (p 1)).trans
      (List.Perm.swap (p 0) (p 1) (p 2 :: tail))

private theorem selection_geometry {e : ℝ} {m : ℕ} {j : ActualExtendedThirdDyadicLabel m}
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hfull : actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e)
    (r : Selection) (hw : actualExtendedThirdLeastWinningIndex e m j = r.winner)
    {t s : Fin 3 → ℝ} (ht : t ∈ actualExtendedThirdPhysicalCell m j)
    (hs : s ∈ actualExtendedThirdPhysicalCell m j) :
    let θ := r.parameter e j t
    1 / 2 ≤ θ ∧ θ ≤ 5 / 8 ∧ actualExtendedThirdPhysicalLevel e m j + e ≤ θ ∧
      θ + e / 4 ≤ v (r.mass s) ∧ ((r = .xz ∨ r = .yz) → r.firstSquare s + e / 4 ≤ θ) := by
  have hbase := actualExtendedThirdBaseParameter_range he₀ he ⟨t, ht⟩ hfull
  have hlevel := actualExtendedThirdBaseParameter_above_level hfull
  cases r with
  | xy =>
    have ht' := actualExtendedThirdSelectedBase_pointwise (2 : Fin 6) hw hs
    change actualExtendedThirdBaseParameter e m j + e ≤ v (s 0 + s 1) at ht'
    refine ⟨hbase.1, hbase.2.le, hlevel, ?_, by simp⟩
    have : actualExtendedThirdBaseParameter e m j + e / 4 ≤ v (s 0 + s 1) := by linarith
    simpa [Selection.mass, Selection.front, Selection.parameter] using this
  | xyz =>
    have ht' := actualExtendedThirdSelectedBase_pointwise (3 : Fin 6) hw hs
    change actualExtendedThirdBaseParameter e m j + e ≤ v (s 0 + s 1 + s 2) at ht'
    refine ⟨hbase.1, hbase.2.le, hlevel, ?_, by simp⟩
    have : actualExtendedThirdBaseParameter e m j + e / 4 ≤ v (s 0 + s 1 + s 2) := by linarith
    simpa [Selection.mass, Selection.front, Selection.parameter, add_assoc] using this
  | xz =>
    obtain ⟨hlo, hhi, hl, hcell⟩ := actualExtendedThirdSelectedPair_wholeCell
      he₀ he hm hfull ht false hw
    obtain ⟨hgate, hb⟩ := hcell s hs
    refine ⟨hlo, hhi.le, hl, ?_, fun _ => ?_⟩
    · simpa [Selection.mass, Selection.front, Selection.parameter] using hb
    · simp only [Selection.firstSquare, Selection.mass, Selection.front, Selection.complement,
        Selection.parameter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change s 0 + 2 * s 1 + s 2 + e / 4 ≤ _ at hgate
      linarith
  | yz =>
    obtain ⟨hlo, hhi, hl, hcell⟩ := actualExtendedThirdSelectedPair_wholeCell
      he₀ he hm hfull ht true hw
    obtain ⟨hgate, hb⟩ := hcell s hs
    refine ⟨hlo, hhi.le, hl, ?_, fun _ => ?_⟩
    · simpa [Selection.mass, Selection.front, Selection.parameter] using hb
    · simp only [Selection.firstSquare, Selection.mass, Selection.front, Selection.complement,
        Selection.parameter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change 2 * s 0 + s 1 + s 2 + e / 4 ≤ _ at hgate
      linarith

private theorem box_cons {α : Type*} (B : α → Finset ℕ) {l : α} {labels : List α}
    {p : ℕ} {ps : List ℕ} (h : p :: ps ∈ actualPrimeSlotBox B (l :: labels)) :
    p ∈ B l ∧ ps ∈ actualPrimeSlotBox B labels := by
  obtain ⟨⟨q, qs⟩, hm, he⟩ := Finset.mem_image.mp h
  rcases List.cons.inj he with ⟨rfl, rfl⟩
  exact Finset.mem_product.mp hm

private theorem fine_log_bounds {N : ℕ} {mesh : ℝ} {q l : ℕ}
    (hN : 1 < N) (hq : q ∈ actualPrimeFineLabelFinset N mesh l) :
    let x := (N : ℝ)
    let t := Real.log (q : ℝ) / Real.log x
    let u := Real.log (actualPrimeFineLabelIntegerUpper N mesh l : ℝ) / Real.log x
    t ≤ u ∧ u ≤ t + mesh := by
  intro x t u
  have hx : 1 < x := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast hN
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hq0 : 0 < (q : ℝ) := by
    exact_mod_cast (mem_actualPrimeFineLabelFinset.mp hq).1.pos
  have hqu : (q : ℝ) ≤ actualPrimeFineLabelIntegerUpper N mesh l := by
    exact_mod_cast actualPrimeFineLabelFinset_le_integerUpper hq
  have hu0 := hq0.trans_le hqu
  refine ⟨div_le_div_of_nonneg_right (Real.log_le_log hq0 hqu) hl.le, ?_⟩
  have hqpow : (actualPrimeFineLabelIntegerUpper N mesh l : ℝ) ≤ x ^ mesh * q :=
    fine_key_inflation (Nat.zero_lt_of_lt hN) hq
  have hlog := Real.log_le_log hu0 hqpow
  rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne' hq0.ne', Real.log_rpow hx0] at hlog
  dsimp [u, t]
  apply (div_le_iff₀ hl).mpr
  rw [add_mul, div_mul_cancel₀ _ hl.ne']
  linarith

private theorem selected_mass_power {N : ℕ} (hN : 1 < N) (r : Selection)
    (q : Fin 3 → ℕ) (hq : ∀ i, 0 < q i) :
    (N : ℝ) ^ r.mass (actualSelectedPrimeCoordinates (N : ℝ) q) =
      wp (fun i => (q i : ℝ)) r.front := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  induction r <;> simp [Selection.mass, Selection.front, wp,
    Real.rpow_add hNp, rpow_actualSelectedPrimeCoordinates _ hNr q hq]

private theorem selected_key_bounds {N : ℕ} {e mesh θ : ℝ} (r : Selection)
    (hN : 1 < N) (he : 0 < e) (hm : mesh ≤ e / 64)
    (p labels : Fin 3 → ℕ) (hbox : ∀ i, p i ∈ actualPrimeFineLabelFinset N mesh (labels i))
    (hθ : θ + e / 4 ≤ v (r.mass (actualSelectedPrimeCoordinates (N : ℝ) p))) :
    let upper (i : Fin 3) := actualPrimeFineLabelIntegerUpper N mesh (labels i)
    let b := wp (fun i => (upper i : ℝ)) r.front
    (N : ℝ) ^ (2 * θ - 1) ≤ b ∧ b ≤ (N : ℝ) ^ actualSelectedSubproductUpper 1 θ := by
  intro q b
  let s := actualSelectedPrimeCoordinates (N : ℝ) p
  let u := actualSelectedPrimeCoordinates (N : ℝ) q
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hpos (i : Fin 3) : 0 < q i :=
    (mem_actualPrimeFineLabelFinset.mp (hbox i)).1.pos.trans_le (actualPrimeFineLabelFinset_le_integerUpper (hbox i))
  have hdiff (i : Fin 3) : s i ≤ u i ∧ u i ≤ s i + mesh := fine_log_bounds hN (hbox i)
  have h0 := hdiff 0
  have h1 := hdiff 1
  have h2 := hdiff 2
  have hdist : |r.mass u - r.mass s| ≤ e / 16 := by
    apply abs_le.mpr
    cases r <;> simp only [Selection.mass, Selection.front, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] <;> exact ⟨by linarith, by linarith⟩
  have hv := (abs_le.mp (v_abs_sub_le_of_le hdist)).1
  have hend : θ ≤ v (r.mass u) := by linarith
  rw [← actualSelectedSubproductV_one] at hend
  obtain ⟨hlo, hhi⟩ := (actualSelectedSubproduct_critical_iff 1 θ _).mp hend
  have hb : (N : ℝ) ^ r.mass u = b := selected_mass_power hN r q hpos
  rw [← hb]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hNr.le hlo, Real.rpow_le_rpow_of_exponent_le hNr.le hhi⟩

private theorem selected_extra_square {N : ℕ} {e mesh θ : ℝ} (r : Selection)
    (hN : 1 < N) (he : 0 ≤ e) (hm : mesh ≤ e / 64) (p labels : Fin 3 → ℕ)
    (hbox : ∀ i, p i ∈ actualPrimeFineLabelFinset N mesh (labels i))
    (hgate : r.firstSquare (actualSelectedPrimeCoordinates (N : ℝ) p) + e / 4 ≤ θ)
    (hr : r = .xz ∨ r = .yz) :
    let q (i : Fin 3) := actualPrimeFineLabelIntegerUpper N mesh (labels i)
    wp (fun i => (q i : ℝ)) r.front * (wp (fun i => (q i : ℝ)) r.complement)^2 ≤
      (N : ℝ) ^ (θ - e / 32) := by
  intro q
  let s := actualSelectedPrimeCoordinates (N : ℝ) p
  let u := actualSelectedPrimeCoordinates (N : ℝ) q
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hpos (i : Fin 3) : 0 < q i :=
    (mem_actualPrimeFineLabelFinset.mp (hbox i)).1.pos.trans_le (actualPrimeFineLabelFinset_le_integerUpper (hbox i))
  have hdiff (i : Fin 3) : u i ≤ s i + mesh := (fine_log_bounds hN (hbox i)).2
  have hpow (i : Fin 3) : (N : ℝ) ^ u i = (q i : ℝ) :=
    rpow_actualSelectedPrimeCoordinates _ hNr q hpos i
  change r.firstSquare s + e / 4 ≤ θ at hgate
  have hmargin : r.firstSquare u ≤ θ - e / 32 := by
    rcases hr with rfl | rfl <;>
      simp only [Selection.firstSquare, Selection.mass, Selection.front, Selection.complement,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hgate ⊢ <;>
      linarith [hdiff 0, hdiff 1, hdiff 2]
  have hmonomial : (N : ℝ) ^ r.firstSquare u =
      wp (fun i => (q i : ℝ)) r.front * (wp (fun i => (q i : ℝ)) r.complement)^2 := by
    rcases hr with rfl | rfl <;>
      simp only [Selection.firstSquare, Selection.mass, Selection.front, Selection.complement,
        wp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.prod_cons, List.prod_nil, mul_one, Real.rpow_add hNp, hpow,
        show ∀ a : ℝ, (N : ℝ) ^ (2 * a) = ((N : ℝ)^a)^2 by
          intro a
          rw [two_mul, Real.rpow_add hNp, pow_two]]
  exact hmonomial ▸ Real.rpow_le_rpow_of_exponent_le hNr.le hmargin

private theorem selected_complement_squares {D : ℝ} (r : Selection) (upper : ℕ → ℕ)
    (labels : Fin 3 → ℕ) (tail : List ℕ) (hpos : ∀ i, 0 < upper (labels i))
    (hfull : actualDwellSupport D ((labels 0 :: labels 1 :: labels 2 :: tail).map upper))
    (hgate : (r = .xz ∨ r = .yz) →
      wp (fun i => (upper (labels i) : ℝ)) r.front *
        (wp (fun i => (upper (labels i) : ℝ)) r.complement)^2 ≤ D) :
    PrefixSquareBound (fun l => (upper l : ℝ))
      (D / wp (fun l => (upper l : ℝ)) (r.front.map labels))
      (r.complement.map labels ++ tail) := by
  let q (i : Fin 3) := upper (labels i)
  have hpos₀ := hpos 0
  have hpos₁ := hpos 1
  have hpos₂ := hpos 2
  have hfull' : actualDwellSupport D (q 0 :: q 1 :: q 2 :: tail.map upper) := hfull
  apply squares_on_labels
  cases r with
  | xy =>
    have hc := actualDwell_selected_prefix_budget [q 0, q 1] (q 2 :: tail.map upper)
      (by simpa only [List.prod_cons, List.prod_nil, mul_one] using Nat.mul_pos hpos₀ hpos₁) hfull'
    simpa [Selection.front, Selection.complement, wp, q, mul_assoc] using hc
  | xyz =>
    have hc := actualDwell_selected_prefix_budget [q 0, q 1, q 2] (tail.map upper)
      (by simpa only [List.prod_cons, List.prod_nil, mul_one] using Nat.mul_pos hpos₀ (Nat.mul_pos hpos₁ hpos₂))
      hfull'
    simpa [Selection.front, Selection.complement, wp, q, mul_assoc] using hc
  | xz =>
    have hg := hgate (Or.inl rfl)
    have hg' : (q 0 : ℝ) * (q 1 : ℝ)^2 * (q 2 : ℝ) ≤ D := by
      simpa [Selection.front, Selection.complement, wp, q, mul_assoc, mul_left_comm, mul_comm] using hg
    have hc := actualDwell_selected_p1p3_budget (q 0) (q 1) (q 2) _ hpos₀ hpos₂ hfull' hg'
    simpa [Selection.front, Selection.complement, wp, q] using hc
  | yz =>
    have hg := hgate (Or.inr rfl)
    have hg' : (q 0 : ℝ)^2 * (q 1 : ℝ) * (q 2 : ℝ) ≤ D := by
      simpa [Selection.front, Selection.complement, wp, q, mul_assoc, mul_left_comm, mul_comm] using hg
    have hc := actualDwell_selected_p2p3_budget (q 0) (q 1) (q 2) _ hpos₁ hpos₂ hfull' hg'
    simpa [Selection.front, Selection.complement, wp, q] using hc

/-- The original two-capacity allocation, using the chosen occurrences
in the middle group, or the full original word in the repair case. -/
def selectedSlots (key : ℕ → ℝ) (D A : ℝ) (r : Selection)
    (labels : Fin 3 → ℕ) (tail : List ℕ) : Bins ℕ :=
  let front := r.front.map labels
  let rest := r.complement.map labels ++ tail
  if 1 ≤ D / (A * wp key front) then
    let ac := actualTwoCapacityGreedy key A rest
    ⟨ac.1, front, ac.2⟩
  else
    let ab := actualTwoCapacityGreedy key A (labels 0 :: labels 1 :: labels 2 :: tail)
    ⟨ab.1, ab.2, []⟩

private theorem fine_key_one {N : ℕ} {mesh : ℝ} (hN : 1 < N) (hmesh : 0 ≤ mesh) (l : ℕ) :
    (1 : ℝ) ≤ (actualPrimeFineLabelIntegerUpper N mesh l : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hreal : (1 : ℝ) ≤ (N : ℝ) ^ (mesh * ((l : ℝ) + 1)) :=
    Real.one_le_rpow hNr (by positivity)
  have hfloor : 1 ≤ actualPrimeFineLabelIntegerUpper N mesh l :=
    Nat.le_floor (by simpa only [Nat.cast_one] using hreal)
  exact_mod_cast hfloor

private theorem wp_one_le (key : ℕ → ℝ) (hkey : ∀ l, 1 ≤ key l) (ls : List ℕ) :
    1 ≤ wp key ls := by
  induction ls with
  | nil => norm_num [wp]
  | cons a ls ih =>
    simpa only [wp, List.map_cons, List.prod_cons] using one_le_mul_of_one_le_of_one_le (hkey a) ih

private theorem selected_key_monomials {N : ℕ} {e θ A : ℝ}
    (hN : 1 < N) (he : e ≤ 1 / 384) (hθlo : 1 / 2 ≤ θ) (hθhi : θ ≤ 5 / 8)
    (hA : 1 ≤ A) (hAhi : A ≤ (N : ℝ)^(1/3 : ℝ)) (key : ℕ → ℝ)
    (hkey : ∀ l, 1 ≤ key l) (r : Selection) (labels : Fin 3 → ℕ) (tail : List ℕ)
    (hfull : PrefixSquareBound key ((N : ℝ)^(θ-e/32)) (labels 0 :: labels 1 :: labels 2 :: tail))
    (hcomp : PrefixSquareBound key ((N : ℝ)^(θ-e/32) / wp key (r.front.map labels))
      (r.complement.map labels ++ tail))
    (hlo : (N : ℝ)^(2*θ-1) ≤ wp key (r.front.map labels))
    (hhi : wp key (r.front.map labels) ≤ (N : ℝ)^actualSelectedSubproductUpper 1 θ) :
    let out := selectedSlots key ((N : ℝ)^(θ-e/32)) A r labels tail
    (flatten out).Perm (labels 0 :: labels 1 :: labels 2 :: tail) ∧ wp key out.left ≤ A ∧
      1 ≤ wp key out.left ∧ 1 ≤ wp key out.middle ∧ 1 ≤ wp key out.right ∧
      Monomials (N : ℝ) (e/64) A (wp key out.left) (wp key out.middle) (wp key out.right) := by
  let D := (N : ℝ)^(θ-e/32)
  let b := wp key (r.front.map labels)
  let out := selectedSlots key D A r labels tail
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hAp := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le (wp_one_le key hkey (r.front.map labels))
  have hpos (ls : List ℕ) := zero_lt_one.trans_le (wp_one_le key hkey ls)
  have hD : D = (N : ℝ)^(θ - 2 * (e/64)) := by dsimp [D]; congr 1; ring
  have hresult : (flatten out).Perm (labels 0 :: labels 1 :: labels 2 :: tail) ∧
      wp key out.left ≤ A ∧ Monomials (N : ℝ) (e/64) A
        (wp key out.left) (wp key out.middle) (wp key out.right) := by
    by_cases hC : 1 ≤ D / (A * b)
    · have hsplit : A * (D / (A*b)) = D/b := by field_simp [hAp.ne', hb.ne']
      have hbudget : PrefixSquareBound key (A * (D/(A*b))) (r.complement.map labels ++ tail) := by
        rwa [hsplit]
      let ac := actualTwoCapacityGreedy key A (r.complement.map labels ++ tail)
      obtain ⟨hpart, ha, hc⟩ := actualTwoCapacityGreedy_correct key hA hC _ hbudget
      have hmove : (ac.1 ++ r.front.map labels ++ ac.2).Perm
          ((r.front.map labels) ++ (ac.1 ++ ac.2)) := by
        simpa only [List.append_assoc] using
          (List.perm_append_comm (l₁ := ac.1) (l₂ := r.front.map labels)).append_right ac.2
      have hperm := hmove.trans ((hpart.perm.append_left (r.front.map labels)).trans (r.perm labels tail))
      have hcap : A * b * wp key ac.2 ≤ D := by
        rw [mul_comm (A*b)]
        exact (le_div_iff₀ (mul_pos hAp hb)).mp hc
      rw [hD] at hcap
      have hm : Monomials (N : ℝ) (e/64) A (wp key ac.1) b (wp key ac.2) := by
        simpa only [Monomials, mul_one] using
          selectedPair_monomials (α := 1) hNr hAp (hpos ac.1) hb (hpos ac.2) hcap hlo hhi ha
      have hout : out = ⟨ac.1, r.front.map labels, ac.2⟩ := by
        dsimp only [out, selectedSlots, b, ac] at hC ⊢
        rw [if_pos hC]
      rw [hout]
      exact ⟨hperm, ha, hm⟩
    · let ab := actualTwoCapacityGreedy key A (labels 0 :: labels 1 :: labels 2 :: tail)
      have hDA := (actual_close_repair_capacity hN he hθlo hA hAhi).le
      have hsplit : A * (D / A) = D := by field_simp [hAp.ne']
      have hbudget : PrefixSquareBound key (A * (D/A)) (labels 0 :: labels 1 :: labels 2 :: tail) := by
        rwa [hsplit]
      obtain ⟨hpart, ha, hbnd⟩ := actualTwoCapacityGreedy_correct key hA hDA _ hbudget
      have hbcap : A * wp key ab.2 ≤ (N : ℝ)^(θ-2*(e/64)) := by
        rw [← hD, mul_comm A]
        exact (le_div_iff₀ hAp).mp hbnd
      have hsmall := (div_lt_one (mul_pos hAp hb)).mp (lt_of_not_ge hC)
      have hlt : D / A < b := (div_lt_iff₀ hAp).mpr (by simpa only [mul_comm] using hsmall)
      have hbound := (hbnd.trans hlt.le).trans hhi
      have hm := weak_medium_repair_monomials hNr (by linarith : e/64 ≤ 1/48) hθhi
        hAp (hpos ab.1) (hpos ab.2) hAhi ha hbcap hbound
      have hout : out = ⟨ab.1, ab.2, []⟩ := by
        dsimp only [out, selectedSlots, b, ab] at hC ⊢
        rw [if_neg hC]
      rw [hout]
      exact ⟨by simpa only [flatten, List.append_nil] using hpart.perm, ha, hm⟩
  exact ⟨hresult.1, hresult.2.1, wp_one_le key hkey _, wp_one_le key hkey _,
    wp_one_le key hkey _, hresult.2.2⟩

/-- All four Medium size conditions on the original occupied fine box
for each of the four selected-block winners. A single reference point
of the coarse cell fixes the pair parameter before the box is read. -/
theorem eventually_actual_compact_selected_word_medium
    {e mesh epsilon z κ C : ℝ} {m : ℕ}
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hmesh₀ : 0 ≤ mesh) (hmesh : mesh ≤ e / 64)
    (hε₀ : 0 ≤ epsilon) (hε : epsilon ≤ e / 128)
    (hz : 0 < z) (hzmax : z ≤ e / 128) (hC : 0 < C)
    (hk₀ : 0 ≤ κ) (hk : κ ≤ (z / 2000) / 200) :
    ∀ᶠ N : ℕ in atTop, ∀ {x U : ℝ} {cap : ℕ},
    1 < x → x ≤ C * N → (N : ℝ) ≤ x ^ (1 + κ) →
    x ^ (2 * z) ≤ U → U ≤ x ^ (1 / 3 + z / 2) →
    ∀ {j : ActualExtendedThirdDyadicLabel m},
    actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e →
    ∀ (r : Selection), actualExtendedThirdLeastWinningIndex e m j = r.winner →
    ∀ t ∈ actualExtendedThirdPhysicalCell m j,
    ∀ (p labels : Fin 3 → ℕ) (tail rest : List ℕ),
    let input := labels 0 :: labels 1 :: labels 2 :: rest
    mesh * ((input.length : ℝ) + 1) ≤ e / 2 →
    p 0 :: p 1 :: p 2 :: tail ∈ cellWords m N
      (roughPrimeUniverse N cap ((N : ℝ)^epsilon^2) ((N : ℝ)^thirdPrefixRho)) j →
    wordFitsCell e m N j (p 0 :: p 1 :: p 2 :: tail) →
    p 0 :: p 1 :: p 2 :: tail ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) input →
    let D := (N : ℝ)^(r.parameter e j t - e / 32)
    let key := fun l => (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)
    let out := selectedSlots key D (innerQuery x U z) r labels rest
    let B₁ := wp key out.left
    let B₂ := wp key out.middle
    let B₃ := (N : ℝ)^epsilon * wp key out.right
    (flatten out).Perm input ∧
      1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧ NumericGates N x U B₁ B₂ B₃ (z / 2000) ∧
      ∀ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) input,
        ∀ a : ℕ,
          let w := (N : ℝ)^epsilon^2
          let L := (N : ℝ)^epsilon
          signAttachedCoefficient ((-1 : ℝ)^ps.length)
            (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) ≠ 0 →
        ∃ ls ms rs,
          ls ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.left ∧
          ms ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.middle ∧
          rs ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.right ∧
          ls.prod * ms.prod * (a * rs.prod) = a * ps.prod ∧
          (ls.prod : ℝ) ≤ B₁ ∧ (ms.prod : ℝ) ≤ B₂ ∧ (a * rs.prod : ℝ) ≤ B₃ := by
  have hzsmall : z ≤ 1 / 128 := by linarith
  filter_upwards [eventually_inner_query_bounds hz hzsmall hC] with N hN
  intro x U cap hx hxN hNx hlo hhi j hfull r hw t ht p labels tail rest input
    hwidth hword hfit hbox D key out B₁ B₂ B₃
  let upper := actualPrimeFineLabelIntegerUpper N mesh
  let θ := r.parameter e j t
  have hU : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hlo
  obtain ⟨hA, hAhi⟩ := hN.2 hx hxN hlo hhi
  obtain ⟨_, hpt, hsupport⟩ := compact_word_support p tail hword hfit
  obtain ⟨hθlo, hθhi, hlevel, htent, hgate⟩ := selection_geometry he₀ he hm hfull r hw ht hpt
  obtain ⟨h0, hrest⟩ := box_cons _ hbox
  obtain ⟨h1, hrest⟩ := box_cons _ hrest
  obtain ⟨h2, _⟩ := box_cons _ hrest
  have hfine (i : Fin 3) : p i ∈ actualPrimeFineLabelFinset N mesh (labels i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hkey (l : ℕ) : 1 ≤ key l := fine_key_one hN.1 hmesh₀ l
  have hpositive (i : Fin 3) : 0 < upper (labels i) := by
    have h : (0 : ℝ) < (upper (labels i) : ℝ) := zero_lt_one.trans_le (hkey (labels i))
    exact_mod_cast h
  have hfullKeys := fine_word_squares hN.1 he₀ hmesh₀ hlevel input _ hwidth hbox hsupport
  have hcomp := selected_complement_squares r upper labels rest hpositive hfullKeys
    (fun hr => selected_extra_square r hN.1 he₀.le hmesh p labels hfine (hgate hr) hr)
  obtain ⟨hfrontLo, hfrontHi⟩ := selected_key_bounds r hN.1 he₀ hmesh p labels hfine htent
  have hlo' : (N : ℝ)^(2*θ-1) ≤ wp key (r.front.map labels) := by
    simpa only [wp, List.map_map, Function.comp_def] using hfrontLo
  have hhi' : wp key (r.front.map labels) ≤ (N : ℝ)^actualSelectedSubproductUpper 1 θ := by
    simpa only [wp, List.map_map, Function.comp_def] using hfrontHi
  obtain ⟨hperm, haA, ha, hb, hc, hmono⟩ := selected_key_monomials hN.1 he hθlo hθhi hA hAhi
    key hkey r labels rest (squares_on_labels _ _ hfullKeys) hcomp hlo' hhi'
  exact ⟨hperm, medium_box_with_small hN.1 he hε₀ hε hx hU hz hzmax hk₀ hk hNx input out hperm
    hA haA ha hb hc hmono⟩

end
end ImbalancedChen.P5Z.ActualCompactSelectedWordMedium
