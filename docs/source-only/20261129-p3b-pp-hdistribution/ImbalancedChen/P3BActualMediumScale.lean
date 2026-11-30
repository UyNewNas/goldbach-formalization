import ImbalancedChen.P3BActualMediumComplement
import ImbalancedChen.P3BActualFirstMediumPosition
import ImbalancedChen.P3BActualComplementaryBlockBank
import ImbalancedChen.P3BSelectedFibreSupport
import ImbalancedChen.P3BActualSmoothNoMediumGeometry
import Batteries.Tactic.OpenPrivate

/-! The native medium scale uses the selected slot and the owner of the
complete complementary product. The lower wall of the actual smooth
outer profile is normalized by log N, so its width must be included
in the moving-residue power budget. -/
namespace ImbalancedChen.P3BActualMediumScale
noncomputable section
open Classical Filter Finset Part3 P4B
open scoped BigOperators ArithmeticFunction Topology
open P3BActualMediumComplement P3BActualComplementaryBlockBank
open P3BActualNormalizedOccurrences P3BActualMellinConvolution
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualSmoothRoughCutoff P3BActualSmoothChartPartition
open P3BActualSmoothNoMediumGeometry P3BActualSmoothCarrierWidening
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition
open P4BLabelledLogGeometry P4BSmoothProfileCommonCompactSupport
open private weighted_nonzero_parts arithmetic_nonzero_rows chartRoughness_nonneg chartWeight_ne_zero_geometry from ImbalancedChen.P3BActualSmoothCarrierWidening
open private nonzero_chart_coordinate_bounds from ImbalancedChen.P3BActualSmoothRoughCutoff

/-- The lower product wall is a normalized-log wall, unlike the upper
wall. Its exact consequence is the enlarged power scale. -/
theorem occupied_chart_product_gt_lower_power {b kappa width : ℝ}
    {N : ℕ} (hN : 2≤N) (hwidth : 0<width)
    {j : Fin 2 → ℕ} {t : Fin 2 → Fin (N+1)}
    (hc : chartWeight b kappa width N j t ≠ 0) :
    2*(N:ℝ)^(1-kappa-width) < (t 0).val*(t 1).val := by
  obtain ⟨hp,hpProfile,_⟩ := chartWeight_ne_zero_geometry hN hwidth hc
  let p := primeTuplePoint N t
  have hx1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hx := zero_lt_one.trans hx1
  have hlog := Real.log_pos hx1
  have hT : 0 < manuscriptHalfProductCutoff kappa N := by
    unfold manuscriptHalfProductCutoff
    positivity
  have hm := smoothPhysicalProfile_nonzero_margin_support hwidth hpProfile (2:Fin 4)
  simp only [smoothPhysicalProfileMargin, physicalProductWallScale, show (2:Fin 4) ≠ 3 by decide, ite_false, one_mul] at hm
  change -width < Real.log (p 0)/Real.log (N:ℝ) +
    Real.log (p 1)/Real.log (N:ℝ) -
    Real.log (manuscriptHalfProductCutoff kappa N)/Real.log (N:ℝ) at hm
  have hm' : -width*Real.log (N:ℝ) <
      Real.log (p 0)+Real.log (p 1)-Real.log (manuscriptHalfProductCutoff kappa N) := by
    have h := (lt_div_iff₀ hlog).mp (show -width <
        (Real.log (p 0)+Real.log (p 1)-Real.log (manuscriptHalfProductCutoff kappa N))/Real.log (N:ℝ) by
          rw [sub_div,add_div]
          exact hm)
    exact h
  change 2*(N:ℝ)^(1-kappa-width) < p 0*p 1
  apply (Real.log_lt_log_iff (by positivity) (mul_pos (hp 0) (hp 1))).mp
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne',
    Real.log_rpow hx,Real.log_mul (hp 0).ne' (hp 1).ne']
  unfold manuscriptHalfProductCutoff at hm'
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne',Real.log_rpow hx] at hm'
  linarith only [hm']

private theorem rawProduct_pos (bs : List Block) : 0<rawProduct bs := by
  unfold rawProduct
  exact_mod_cast (List.prod_pos (fun d hd => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
    exact lower_pos b) : 0<(bs.map lower).prod)

private theorem rawProduct_append_eq (bs cs : List Block) :
    rawProduct (bs++cs)=rawProduct bs*rawProduct cs := by
  simp [rawProduct,List.map_append,List.prod_append,Nat.cast_mul]

private theorem lower_mul_rawProduct_erase (bs : List Block) (i : Fin bs.length) :
    (lower (bs[i.val]'i.isLt):ℝ)*rawProduct (bs.eraseIdx i.val)=rawProduct bs := by
  have h := ((List.getElem_cons_eraseIdx_perm i.isLt).map lower).prod_eq
  have h' : lower (bs[i.val]'i.isLt)*((bs.eraseIdx i.val).map lower).prod =
      (bs.map lower).prod := by simpa only [List.map_cons,List.prod_cons] using h
  unfold rawProduct
  exact_mod_cast h'

/-- Every nonzero mixed normalized complementary coefficient has an
actual assignment to all original remaining slots, with exact product. -/
theorem mixedComplement_nonzero_owned_word
    (z y₀ y₁ eta₀ eta₁ : ℝ) (rs₀ rs₁ : List Role) (bs₀ bs₁ : List Block)
    (h₀ : rs₀.length=bs₀.length) (h₁ : rs₁.length=bs₁.length) (m : ℕ)
    (hm : (mellinTwist eta₀ (normalizedOccurrenceFactors z y₀ rs₀ bs₀).prod *
      mellinTwist eta₁ (normalizedOccurrenceFactors z y₁ rs₁ bs₁).prod) m ≠ 0) :
    ∃ ps : List ℕ, List.Forall₂ Owns (bs₀++bs₁) ps ∧ ps.prod=m := by
  rw [ArithmeticFunction.mul_apply] at hm
  have hterm : ∃ d∈m.divisorsAntidiagonal,
      mellinTwist eta₀ (normalizedOccurrenceFactors z y₀ rs₀ bs₀).prod d.1 *
      mellinTwist eta₁ (normalizedOccurrenceFactors z y₁ rs₁ bs₁).prod d.2 ≠ 0 := by
    by_contra hno
    apply hm
    apply sum_eq_zero
    intro d hd
    by_contra hne
    exact hno ⟨d,hd,hne⟩
  obtain ⟨d,hd,hdne⟩ := hterm
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hdne
  have hfa := (mul_ne_zero_iff.mp ha).1
  have hfb := (mul_ne_zero_iff.mp hb).1
  obtain ⟨p₀,hp₀,he₀⟩ := normalizedOccurrenceFactors_nonzero_owned_word z y₀ rs₀ bs₀ h₀ d.1 hfa
  obtain ⟨p₁,hp₁,he₁⟩ := normalizedOccurrenceFactors_nonzero_owned_word z y₁ rs₁ bs₁ h₁ d.2 hfb
  have happ : List.Forall₂ Owns (bs₀++bs₁) (p₀++p₁) := by
    exact List.rel_append hp₀ hp₁
  exact ⟨p₀++p₁,happ,by rw [List.prod_append,he₀,he₁,(Nat.mem_divisorsAntidiagonal.mp hd).1]⟩

theorem mixedComplement_owner_mem_bank
    (z y₀ y₁ eta₀ eta₁ : ℝ) (rs₀ rs₁ : List Role) (bs₀ bs₁ : List Block)
    (h₀ : rs₀.length=bs₀.length) (h₁ : rs₁.length=bs₁.length) (m : ℕ)
    (hm : (mellinTwist eta₀ (normalizedOccurrenceFactors z y₀ rs₀ bs₀).prod *
      mellinTwist eta₁ (normalizedOccurrenceFactors z y₁ rs₁ bs₁).prod) m ≠ 0) :
    owner m∈complementaryBlockBank (((bs₀++bs₁).map lower).prod) (bs₀++bs₁).length := by
  obtain ⟨ps,hps,he⟩ := mixedComplement_nonzero_owned_word z y₀ y₁ eta₀ eta₁ rs₀ rs₁ bs₀ bs₁ h₀ h₁ m hm
  rw [←he]
  exact owner_mem_complementaryBlockBank_of_owns hps

/-- The selected occurrence and the actual complementary owner give
the complete scale U*V within fixed factors of the occupied tuple and
the original chart. No independent support premise is used. -/
theorem occupied_medium_owner_scale_bounds
    (K N : ℕ) {b kappa width : ℝ} (hN : 2≤N) (hwidth : 0<width)
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (t : Fin 2 → Fin (N+1))
    (hOcc : blockPairWeight K b kappa width N j order pair t ≠ 0)
    (i : Fin (pair.1++pair.2).length) (C : Block) (ps : List ℕ)
    (hOwn : List.Forall₂ Owns ((pair.1++pair.2).eraseIdx i.val) ps)
    (hC : Owns C ps.prod) :
    let U := (lower ((pair.1++pair.2)[i.val]'i.isLt):ℝ)
    let V := (lower C:ℝ)
    let X := completeChartScale j
    1≤U ∧ 1≤V ∧
      (N:ℝ)^(1-kappa-width)/4096 ≤ U*V ∧ U*V ≤ 2048*Real.exp width*(N:ℝ) ∧
      X/32768 ≤ U*V ∧ U*V ≤ 8192*X := by
  intro U V X
  obtain ⟨hChart,hArith⟩ := weighted_nonzero_parts hOcc
  obtain ⟨hr₀,hr₁⟩ := arithmetic_nonzero_rows hArith
  have hz := chartRoughness_nonneg K j
  obtain ⟨hLen₀,hLo₀,hHi₀⟩ := actual_block_six_slot_window hz (mem_range.mpr (order 0).isLt) hr₀
  obtain ⟨hLen₁,hLo₁,hHi₁⟩ := actual_block_six_slot_window hz (mem_range.mpr (order 1).isLt) hr₁
  let bs := pair.1++pair.2
  let T : ℝ := (t 0).val*(t 1).val
  let D := rawProduct bs
  let E := rawProduct (bs.eraseIdx i.val)
  have hLen : bs.length ≤ 12 := by dsimp [bs]; rw [List.length_append]; omega
  have hi : i.val < bs.length := i.isLt
  have hErLen : (bs.eraseIdx i.val).length ≤ 11 := by rw [List.length_eraseIdx_of_lt hi]; omega
  have hD : D≤T := by
    change rawProduct (pair.1++pair.2)≤_
    rw [rawProduct_append_eq]
    unfold rawProduct T
    exact mul_le_mul (by exact_mod_cast hLo₀) (by exact_mod_cast hLo₁) (by positivity) (by positivity)
  have hT : T≤4096*D := by
    change T≤4096*rawProduct (pair.1++pair.2)
    rw [rawProduct_append_eq]
    have h₀ : ((t 0).val:ℝ)≤64*rawProduct pair.1 := by unfold rawProduct; exact_mod_cast hHi₀
    have h₁ : ((t 1).val:ℝ)≤64*rawProduct pair.2 := by unfold rawProduct; exact_mod_cast hHi₁
    calc
      T ≤ (64*rawProduct pair.1)*(64*rawProduct pair.2) :=
        mul_le_mul h₀ h₁ (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (rawProduct_nonneg pair.1))
      _ = _ := by ring
  have hUE : U*E=D := lower_mul_rawProduct_erase bs i
  obtain ⟨hpLo,hpHi⟩ := owns_product_window hOwn
  obtain ⟨hcLo,hcHi⟩ := owns_bounds hC
  have hpLo' : E≤(ps.prod:ℝ) := by dsimp [E,rawProduct]; exact_mod_cast hpLo
  have hpHi' : (ps.prod:ℝ)≤2048*E := by
    have hpow : (2:ℕ)^(bs.eraseIdx i.val).length ≤ 2048 :=
      (Nat.pow_le_pow_right (by norm_num) hErLen).trans (by norm_num)
    have hp := hpHi.trans (Nat.mul_le_mul_right _ hpow)
    dsimp [E,rawProduct]
    exact_mod_cast hp
  have hcLo' : V≤(ps.prod:ℝ) := by dsimp [V]; exact_mod_cast hcLo
  have hcHi' : (ps.prod:ℝ)≤2*V := by dsimp [V]; exact_mod_cast hcHi
  have hU1 : 1≤U := lower_one_le _
  have hV1 : 1≤V := lower_one_le _
  have hDlow : D≤2*(U*V) := by
    rw [←hUE]
    have h := mul_le_mul_of_nonneg_left (hpLo'.trans hcHi') (zero_le_one.trans hU1)
    linarith only [h,show U*(2*V)=2*(U*V) by ring]
  have hDhigh : U*V≤2048*D := by
    rw [←hUE]
    calc
      _ ≤ U*(2048*E) := mul_le_mul_of_nonneg_left (hcLo'.trans hpHi') (zero_le_one.trans hU1)
      _ = _ := by ring
  have hTL : 2*(N:ℝ)^(1-kappa-width)<T := occupied_chart_product_gt_lower_power hN hwidth hChart
  have hTU := (chartWeight_ne_zero_geometry hN hwidth hChart).2.2.le
  change T≤Real.exp width*(N:ℝ) at hTU
  have hWin (s:Fin 2) := nonzero_chart_coordinate_bounds hChart s
  have hXlow : X≤4*T := by
    change (2:ℝ)^j 0*(2:ℝ)^j 1 ≤ _
    calc
      _ ≤ (2*((t 0).val:ℝ))*(2*((t 1).val:ℝ)) :=
        mul_le_mul (hWin 0).2.le (hWin 1).2.le (by positivity) (by positivity)
      _ = _ := by dsimp [T]; ring
  have hXhigh : T≤4*X := by
    change T≤4*((2:ℝ)^j 0*(2:ℝ)^j 1)
    calc
      _ ≤ (2*(2:ℝ)^j 0)*(2*(2:ℝ)^j 1) :=
        mul_le_mul (hWin 0).1.le (hWin 1).1.le (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨hU1,hV1,?_,?_,?_,?_⟩
  · linarith only [hTL,hT,hDlow]
  · nlinarith only [hDhigh,hD,hTU,show 2048*(Real.exp width*(N:ℝ))=2048*Real.exp width*(N:ℝ) by ring]
  · linarith only [hXlow,hT,hDlow]
  · linarith only [hDhigh,hD,hXhigh]

/-- Parameter order: a strict reserve between the enlarged lower-wall
exponent and 1/(1+kappa) absorbs the entire fixed owner loss. -/
theorem eventually_actual_medium_moving_residue
    (K : ℕ) {b kappa width kap : ℝ} (hwidth : 0<width) (hkap : 0<kap)
    (hgap : 1/(1+kap)<1-kappa-width) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N+1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
      ∀ (i : Fin (pair.1++pair.2).length) (C : Block) (ps : List ℕ),
        List.Forall₂ Owns ((pair.1++pair.2).eraseIdx i.val) ps →
        Owns C ps.prod →
        let x := (lower ((pair.1++pair.2)[i.val]'i.isLt):ℝ)*(lower C:ℝ)
        Real.exp (Real.exp 1)<x ∧
          (1/(2048*Real.exp width))*x≤(N:ℝ) ∧ (N:ℝ)≤x^(1+kap) := by
  let d := 1-kappa-width
  let r := 1/(1+kap)
  have hr : 0<r := by dsimp [r]; positivity
  have hd : 0<d := hr.trans hgap
  have hpow := eventually_const_mul_rpow_le_rpow 4096 (alpha:=r) (beta:=d) hgap
  have hlarge : ∀ᶠ N : ℕ in atTop, 4096*Real.exp (Real.exp 1)<(N:ℝ)^d :=
    ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop _)
  filter_upwards [hpow,hlarge,eventually_ge_atTop (2:ℕ)] with N hPay hLarge hN
  intro j order pair t hOcc i C ps hOwn hC x
  have h := occupied_medium_owner_scale_bounds K N hN hwidth j order pair t hOcc i C ps hOwn hC
  dsimp only at h
  have hlo : (N:ℝ)^d/4096≤x := h.2.2.1
  have hhi : x≤2048*Real.exp width*(N:ℝ) := h.2.2.2.1
  have hx1 : 0≤x := by
    change 0≤(lower ((pair.1++pair.2)[i.val]'i.isLt):ℝ)*(lower C:ℝ)
    positivity
  have hscale : (N:ℝ)^r≤x := by
    apply le_trans _ hlo
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hPay)
  refine ⟨by linarith only [hLarge,hlo],?_,?_⟩
  · rw [one_div, ← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : 0 < 2048*Real.exp width)).mpr
    simpa only [one_mul,mul_comm] using hhi
  · calc
      _ = ((N:ℝ)^r)^(1+kap) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        have hrk : r*(1+kap)=1 := by dsimp [r]; field_simp
        rw [hrk,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hscale (by linarith)

end
end ImbalancedChen.P3BActualMediumScale

