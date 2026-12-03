import ImbalancedChen.P3BActualTaggedPhysicalCut

/-! F043 on the actual tagged boxes whose complete squarefree rough
words have one history and whose fixed slot endpoints pass F041. -/
namespace ImbalancedChen.P3BActualTaggedRegularMedium

noncomputable section
open Classical Filter Finset Part3 P3BActualMediumFamily
open scoped BigOperators Topology
open P4AUpperTaggedParityCompiler («universe» label)
open P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedPhysicalCut P3BActualTaggedUnitSlots
open P5Z.ActualCompactWeightedSlots P5Z.ActualCompactWordMediumReturn
open P5Z.U1011OriginalFifteenMediumNumericGates
open Part3.MarkedWholeBoxTensor Part3.ActualWThreeCapacityRun
open Part3.M001.F041Drappeau20261203 MeasureTheory
open private factorTest coefficient_active tensor_product_support
  from ImbalancedChen.P3BActualCompactWordMediumReturn
open private groupSupport_rough from ImbalancedChen.P3BMarkedWholeBoxTensor
open private group_ceiling from ImbalancedChen.P3BActualCompactWeightedSlots
open private Row.atom_product_mem_widened from ImbalancedChen.P3BActualMediumAtomSum

/-- The historical tag and physical rough carrier on every squarefree
product of this very box. This finite test can be applied before
inspecting the arithmetic discrepancy. -/
def regularBox (N cap : ℕ) (w z tau : ℝ) (tag : ℕ → List Bool) (key : Key) : Prop :=
  ∀ ps ∈ actualPrimeSlotBox (indexedBins N tau w key) (List.finRange (word key).length),
    Squarefree ps.prod → ps.prod ∈ «universe» N cap w z ∧ tag ps.prod = key.1

open private physical_indexed_box rough_box indexed_box
  from ImbalancedChen.P3BActualTaggedGroupTensor
open private box_eq_pi from ImbalancedChen.P3BActualCompactWeightedSlots

/-- The history is fixed on the squarefree words of the exact physical bin. -/
def physicalRegularBox (N cap : ℕ) (w z tau : ℝ) (tag : ℕ → List Bool) (key : Key) : Prop :=
  ∀ ps ∈ actualPrimeSlotBox (physicalIndexedBins N cap w z tau key)
      (List.finRange (word key).length),
    Squarefree ps.prod → tag ps.prod = key.1

theorem regularBox_physical {N cap : ℕ} {w z tau : ℝ} {tag : ℕ → List Bool} {key : Key}
    (h : regularBox N cap w z tau tag key) : physicalRegularBox N cap w z tau tag key := by
  intro ps hs hf
  obtain ⟨hbin, hcarrier⟩ := (physical_indexed_box N cap w z tau key ps).mp hs
  apply (h ps ?_ hf).2
  rw [box_eq_pi, ← indexed_box]
  exact (rough_box N tau w (word key) ps).mpr
    ⟨hbin, fun p hp => mem_roughPrimeUniverse_lower (hcarrier p hp)⟩

private theorem physical_squarefree_mem_universe {N cap : ℕ} {w z tau : ℝ} {key : Key}
    {ps : List ℕ}
    (hs : ps ∈ actualPrimeSlotBox (physicalIndexedBins N cap w z tau key)
      (List.finRange (word key).length)) (hf : Squarefree ps.prod) :
    ps.prod ∈ «universe» N cap w z := by
  let U := roughPrimeUniverse N cap w z
  have hcarrier := ((physical_indexed_box N cap w z tau key ps).mp hs).2
  have hprime (p : ℕ) (hp : p ∈ ps) : p.Prime := mem_roughPrimeUniverse_prime (hcarrier p hp)
  have hperm : ps.Perm ps.prod.primeFactorsList :=
    Nat.primeFactorsList_unique rfl hprime
  have hsub : ps.prod.primeFactors ⊆ U.toFinset := by
    intro p hp
    have hm : p ∈ ps.prod.primeFactorsList := by simpa using hp
    exact List.mem_toFinset.mpr (hcarrier p (hperm.mem_iff.mpr hm))
  refine Nat.mem_divisors.mpr ⟨?_, (P2LowerFiniteCellRounding.roughProduct_squarefree N cap w z).ne_zero⟩
  have hU : (∏ p ∈ U.toFinset, p) = P2LowerFiniteCellRounding.roughProduct N cap w z := by
    simpa only [U, P2LowerFiniteCellRounding.roughProduct, List.map_id_fun', id_eq] using
      List.prod_toFinset (fun p : ℕ => p) (roughPrimeUniverse_nodup N cap w z)
  rw [← hU, ← Nat.prod_primeFactors_of_squarefree hf]
  exact Finset.prod_dvd_prod_of_subset _ _ id hsub

def slotEndpoint (N : ℕ) (tau : ℝ) (key : Key) (I : List (Fin (word key).length)) : ℝ :=
  wp (fun i => (actualPrimeFineLabelIntegerUpper N tau ((word key).get i) : ℝ)) I

private theorem product_mem_original_box {ι : Type*} (B : ι → Finset ℕ)
    {I I₁ I₂ I₃ : List ι} (hI : I.Perm (I₁ ++ I₂ ++ I₃))
    {a b c : ℕ} (ha : a ∈ groupSupport B I₁) (hb : b ∈ groupSupport B I₂)
    (hc : c ∈ groupSupport B I₃) :
    a*b*c ∈ (actualPrimeSlotBox B I).image List.prod := by
  obtain ⟨pa, hpa, rfl⟩ := mem_image.mp ha
  obtain ⟨pb, hpb, rfl⟩ := mem_image.mp hb
  obtain ⟨pc, hpc, rfl⟩ := mem_image.mp hc
  have ht : pa ++ pb ++ pc ∈ actualPrimeSlotBox B (I₁ ++ I₂ ++ I₃) :=
    (actualPrimeSlotBox_mem_append B (I₁ ++ I₂) I₃ _).mpr
      ⟨pa ++ pb, (actualPrimeSlotBox_mem_append B I₁ I₂ _).mpr ⟨pa, hpa, pb, hpb, rfl⟩,
        pc, hpc, rfl⟩
  let F (q : ℕ) : ℝ := if q = pa.prod*pb.prod*pc.prod then 1 else 0
  have hF : F (pa ++ pb ++ pc).prod = 1 := by simp [F, List.prod_append, mul_assoc]
  have hpos : 0 < ∑ ps ∈ actualPrimeSlotBox B I, F ps.prod := by
    rw [actualPrimeSlotBox_product_sum_perm B hI F]
    exact (by rw [hF]; norm_num : 0 < F (pa ++ pb ++ pc).prod).trans_le
      (single_le_sum (f := fun ps => F ps.prod) (fun ps _ => by unfold F; split_ifs <;> norm_num) ht)
  obtain ⟨ps, hps, hn⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact mem_image.mpr ⟨ps, hps, by_contra fun h => hn (if_neg h)⟩

private theorem history_iff_squarefree {N cap : ℕ} {w z tau L : ℝ}
    {tag : ℕ → List Bool} {key : Key}
    (hreg : physicalRegularBox N cap w z tau tag key)
    {J₁ J₂ J₃ : List (Fin (word key).length)}
    (hp : (List.finRange (word key).length).Perm (J₁ ++ J₂ ++ J₃))
    {a b c : ℕ}
    (ha : a ∈ groupSupport (physicalIndexedBins N cap w z tau key) J₁)
    (hb : b ∈ groupSupport (physicalIndexedBins N cap w z tau key) J₂)
    (hc : attachedCoefficient (physicalIndexedBins N cap w z tau key) (fun _ _ => 1) J₃
      N cap w L (word key).length c ≠ 0) :
    tagAtPhysical N cap w z tag key.1 (a*b*c) ↔ Squarefree (a*b*c) := by
  constructor
  · rintro ⟨v, hv, d, hd, he, _⟩
    have hq : a*b*c ∈ P4AUpperTaggedBetaAttachment.support N cap w z :=
      mem_image.mpr ⟨(v,d), mem_product.mpr ⟨hv,hd⟩, he.symm⟩
    exact P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hq
  · intro hsq
    obtain ⟨v, d, hv, _, hd, rfl⟩ := attached_coefficient_active hc
    have hprod : a*b*(v*d) = v*(a*b*d) := by ac_rfl
    have hsq' : Squarefree (a*b*d) :=
      hsq.squarefree_of_dvd ⟨v, by rw [hprod, mul_comm v]⟩
    obtain ⟨ps, hps, he⟩ := mem_image.mp (product_mem_original_box _ hp ha hb hd)
    have hs : Squarefree ps.prod := he.symm ▸ hsq'
    have hu := physical_squarefree_mem_universe hps hs
    have htag := hreg ps hps hs
    rw [he] at hu htag
    exact ⟨v, hv, a*b*d, hu, hprod, htag⟩

/-- The contribution of one original active word to the still unpaid
F040 sum, preserving the exact coprime-mean discrepancy. -/
def regularCellError (N cap : ℕ) (w z tau L ζ : ℝ) (tag : ℕ → List Bool)
    (key : Key) (d : MediumAtom) : ℂ :=
  ∑ a ∈ actualSmallRosserSupport N cap w,
    ∑ q ∈ «universe» N cap w z with label tag N tau q = key,
      signedSmall N cap w L (word key).length a *
        (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
          then d.discrepancy (a*q) else 0)

private theorem group_facts {N cap : ℕ} {w z tau : ℝ} {key : Key}
    (I : List (Fin (word key).length)) {q : ℕ}
    (hq : q ∈ groupSupport (physicalIndexedBins N cap w z tau key) I) :
    RoughPrimeSupportedAt w q ∧ q.Coprime N ∧ (q : ℝ) ≤ slotEndpoint N tau key I := by
  let B := physicalIndexedBins N cap w z tau key
  have hb (i) (p) (hp : p ∈ B i) : p.Prime ∧ w ≤ (p : ℝ) :=
    ⟨(mem_actualPrimeFineLabelFinset.mp (mem_filter.mp hp).1).1, mem_roughPrimeUniverse_lower (mem_filter.mp hp).2⟩
  refine ⟨groupSupport_rough B I (fun i _ p hp => hb i p hp) hq, ?_, ?_⟩
  · obtain ⟨ps, hs, rfl⟩ := mem_image.mp hq
    exact Nat.coprime_list_prod_left_iff.mpr
      (actualPrimeSlotBox_forall B I (fun p => p.Coprime N)
        (fun _ _ _ hp => by
          have h := mem_actualPrimeFineLabelFinset.mp (mem_filter.mp hp).1
          exact h.1.coprime_iff_not_dvd.mpr h.2.1) ps hs)
  · exact group_ceiling B _ I
      (fun _ _ hp => actualPrimeFineLabelFinset_le_integerUpper (mem_filter.mp hp).1) hq

private theorem attached_facts {N cap : ℕ} {w z tau L : ℝ} {key : Key}
    (I : List (Fin (word key).length)) {q : ℕ}
    (hq : attachedCoefficient (physicalIndexedBins N cap w z tau key) (fun _ _ => 1) I N cap w L
      (word key).length q ≠ 0) :
    q ∈ attachedGroupSupport (physicalIndexedBins N cap w z tau key) I N cap w ∧
      0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ L * slotEndpoint N tau key I ∧
      ∃ a d, q = a*d ∧ Squarefree a ∧ RoughPrimeSupportedAt w d := by
  obtain ⟨a, d, ha, hLa, hd, rfl⟩ := attached_coefficient_active hq
  obtain ⟨hr, hcop, hbound⟩ := group_facts I hd
  have hs := actualSmallRosserSupport_squarefree _ _ _ ha
  refine ⟨mem_image.mpr ⟨(a,d), mem_product.mpr ⟨ha,hd⟩, rfl⟩,
    Nat.mul_pos (Nat.pos_of_ne_zero hs.ne_zero) (Nat.pos_of_ne_zero hr.1),
    (actualSmallRosserSupport_coprime_target _ _ _ ha).mul_left hcop, ?_,
    a, d, rfl, hs, hr⟩
  rw [Nat.cast_mul]
  exact mul_le_mul hLa.le hbound (Nat.cast_nonneg _) ((Nat.cast_nonneg a).trans hLa.le)


set_option maxHeartbeats 1800000 in
/-- On an actual tagged box that passes the finite history test and
the four whole-box size gates, the F043 residue has the signed saving.
The test and partition only read the box and the actual F040 owner. -/
theorem eventually_tagged_physical_cell_owner_saving
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1/(1+κ) < 1-trim-width) (hω : 0 < ω)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau) (L : ℕ → ℝ)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^(19/96:ℝ)
      ∀ s : Row K b trim width ζ, s.N = N → ∀ owner ∈ s.ownerBank,
      ∀ key ∈ highCells (keep N) (tag N) N (cap N) w z tau,
      physicalRegularBox N (cap N) w z tau (tag N) key →
      ∀ J₁ J₂ J₃ : List (Fin (word key).length),
      (List.finRange (word key).length).Perm (J₁ ++ J₂ ++ J₃) →
      let E₁ := slotEndpoint N tau key J₁
      let E₂ := slotEndpoint N tau key J₂
      let E₃ := L N * slotEndpoint N tau key J₃
      let d := s.ownerAtom owner
      let C : ℂ := (actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
        J₁.length.factorial * J₂.length.factorial * J₃.length.factorial
      1 ≤ E₁ → 1 ≤ E₂ → 1 ≤ E₃ → E₁*E₂*E₃ < N →
      NumericGates N d.scale d.U E₁ E₂ E₃ (ζ/2000) →
      ‖regularCellError N (cap N) w z tau (L N) ζ (tag N) key d‖ ≤
        D * ‖C‖ * N / Real.log N ^ A := by
  obtain ⟨D, hD, hSave⟩ := eventually_actual_squarefree_tensor_saving K hK (b := b)
    hwidth hζ hζmax hκ hκmax hgap hω J hJ t khol RM RH lambda RE inputs (A+1)
  let Clog := 11 + Real.log (8:ℝ)
  have hlog8 : 0 ≤ Real.log (8:ℝ) := Real.log_nonneg (by norm_num)
  have hClog : 0 < Clog := by dsimp [Clog]; linarith
  refine ⟨D*Clog, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log, hSave]
    with N hN hlog hSave
  intro w z s hs owner ho key hk hreg J₁ J₂ J₃ hp E₁ E₂ E₃ d C hE₁ hE₂ hE₃ hcap hnum
  obtain ⟨v, hvN, hv⟩ := s.ownerAtom_in_family ho
  have hvN' := hvN.trans hs
  have hAtom : v.atom = d := hv
  have hU : 0 ≤ d.U := by
    change 0 ≤ ((2^s.k:ℕ):ℝ)
    positivity
  have hSource (n : ℕ) (hn : n ∈ v.atom.alphaCarrier) (m : ℕ) (hm : m ∈ v.atom.betaCarrier)
      (hne : v.atom.alpha n * v.atom.beta m ≠ 0) :
      n*m ∈ Icc 1 ⌈4096 * (Real.exp width * (N : ℝ))⌉₊ := by
    rw [hv] at hn hm hne
    rw [← hs]
    exact Row.atom_product_mem_widened s (hs.symm ▸ hN) hwidth owner n m hn hm hne
  let B := physicalIndexedBins N (cap N) w z tau key
  let g₀ : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
  let S₁ := groupSupport B J₁
  let S₂ := groupSupport B J₂
  let S₃ := attachedGroupSupport B J₃ N (cap N) w
  let γ₁ := coefficient B g₀ J₁
  let γ₂ := coefficient B g₀ J₂
  let γ₃ := attachedCoefficient B g₀ J₃ N (cap N) w (L N) (word key).length
  let history := tagAtPhysical N (cap N) w z (tag N) key.1
  have hγ₁ (q : ℕ) (h : γ₁ q ≠ 0) :
      q ∈ S₁ ∧ RoughPrimeSupportedAt w q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₁ :=
    ⟨coefficient_active h, group_facts J₁ (coefficient_active h)⟩
  have hγ₂ (q : ℕ) (h : γ₂ q ≠ 0) :
      q ∈ S₂ ∧ RoughPrimeSupportedAt w q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₂ :=
    ⟨coefficient_active h, group_facts J₂ (coefficient_active h)⟩
  have hγ₃ (q : ℕ) (h : γ₃ q ≠ 0) :
      q ∈ S₃ ∧ 0 < q ∧ q.Coprime N ∧ (q : ℝ) ≤ E₃ ∧
        ∃ a e, q = a*e ∧ Squarefree a ∧ RoughPrimeSupportedAt w e :=
    attached_facts J₃ h
  have hEnd (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : a ≤ a*b*c := by
    calc
      a = a*1*1 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hb (zero_le_one.trans ha)) hc (by norm_num) (by positivity)
  have hE₁N : E₁ ≤ N := (hEnd E₁ E₂ E₃ hE₁ hE₂ hE₃).trans hcap.le
  have hE₂N : E₂ ≤ N := (hEnd E₂ E₁ E₃ hE₂ hE₁ hE₃).trans
    (by simpa only [mul_comm E₂ E₁] using hcap.le)
  have hE₃N : E₃ ≤ N := (hEnd E₃ E₁ E₂ hE₃ hE₁ hE₂).trans
    (by simpa only [show E₃*E₁*E₂ = E₁*E₂*E₃ by ac_rfl] using hcap.le)
  have hb (i) (q) (hq : q ∈ B i) : q.Prime ∧ w ≤ (q : ℝ) :=
    ⟨(mem_actualPrimeFineLabelFinset.mp (mem_filter.mp hq).1).1, mem_roughPrimeUniverse_lower (mem_filter.mp hq).2⟩
  have hg₀ (i) (q) : ‖g₀ i q‖ = 1 := norm_one
  obtain ⟨c, hc, g, hg, hMode⟩ := grouped_residual_cut_modes N hN ζ d hU
  let f₁ r q := γ₁ q * g r 0 q
  let f₂ r q := γ₂ q * g r 1 q
  let f₃ r q := γ₃ q * g r 2 q
  have hn₁ q : ‖γ₁ q‖ ≤ 1 :=
    norm_coefficient_le_one B g₀ J₁ q (fun i _ p hp => (hb i p hp).1) hg₀
  have hn₂ q : ‖γ₂ q‖ ≤ 1 :=
    norm_coefficient_le_one B g₀ J₂ q (fun i _ p hp => (hb i p hp).1) hg₀
  have hn₃ q : ‖γ₃ q‖ ≤ 1 :=
    norm_attached_coefficient_le_one B g₀ J₃ N (cap N) w (L N) (word key).length q
      (fun i _ p hp => hb i p hp) hg₀
  have hReenter (r) :
      ‖factorTest S₁ S₂ S₃ (f₁ r) (f₂ r) (f₃ r) d‖ ≤ D*N / Real.log N ^ (A+1) := by
    have hf₁ q (h : f₁ r q ≠ 0) := hγ₁ q (mul_ne_zero_iff.mp h).1
    have hf₂ q (h : f₂ r q ≠ 0) := hγ₂ q (mul_ne_zero_iff.mp h).1
    have hf₃ q (h : f₃ r q ≠ 0) := hγ₃ q (mul_ne_zero_iff.mp h).1
    rw [← hAtom]
    exact hSave v hvN' hSource S₁ S₂ S₃ (f₁ r) (f₂ r) (f₃ r) E₁ E₂ E₃ hE₁ hE₂ hE₃ hcap
      (hAtom.symm ▸ hnum)
      (fun q => ⟨by simpa only [f₁, norm_mul, hg, mul_one] using hn₁ q,
        by simpa only [f₂, norm_mul, hg, mul_one] using hn₂ q,
        by simpa only [f₃, norm_mul, hg, mul_one] using hn₃ q⟩)
      (fun q hq => ⟨(hf₁ q hq).1, Nat.pos_of_ne_zero (hf₁ q hq).2.1.1, (hf₁ q hq).2.2⟩)
      (fun q hq => ⟨(hf₂ q hq).1, Nat.pos_of_ne_zero (hf₂ q hq).2.1.1, (hf₂ q hq).2.2⟩)
      (fun q hq => ⟨(hf₃ q hq).1,(hf₃ q hq).2.1,(hf₃ q hq).2.2.1,(hf₃ q hq).2.2.2.1⟩)
      (fun _ _ _ h => tensor_product_support hcap
        (fun q hq => ⟨(hf₁ q hq).2.1, (hf₁ q hq).2.2.2⟩)
        (fun q hq => ⟨(hf₂ q hq).2.1, (hf₂ q hq).2.2.2⟩)
        (fun q hq => ⟨(hf₃ q hq).2.1, (hf₃ q hq).2.2.2.1, (hf₃ q hq).2.2.2.2⟩) h)
  have heq : regularCellError N (cap N) w z tau (L N) ζ (tag N) key d =
      C * ∑ r, c r * factorTest S₁ S₂ S₃ (f₁ r) (f₂ r) (f₃ r) d := by
    unfold regularCellError
    rw [tagged_cell_physical_groups (L := L N) (by omega : 1 < N) ht hk J₁ J₂ J₃ hp
      (fun q => if (N : ℝ)^(21/100:ℝ) < (q:ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j q
        then d.discrepancy q else 0)]
    congr 1
    have hm := hMode S₁ S₂ S₃ γ₁ γ₂ γ₃ history
      (fun q _ h => mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hγ₁ q h).2.1.1,
        by exact_mod_cast (hγ₁ q h).2.2.2.trans hE₁N⟩)
      (fun q _ h => mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hγ₂ q h).2.1.1,
        by exact_mod_cast (hγ₂ q h).2.2.2.trans hE₂N⟩)
      (fun q _ h => mem_Icc.mpr ⟨(hγ₃ q h).2.1,
        by exact_mod_cast (hγ₃ q h).2.2.2.1.trans hE₃N⟩)
    simp only [history, ite_and] at hm
    simp only [ite_and]
    refine hm.trans ?_
    apply sum_congr rfl
    intro r _
    congr 1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro e he
    by_cases he' : γ₃ e = 0
    · simp [f₁, f₂, f₃, he']
    · have h := history_iff_squarefree hreg hp ha hb he'
      simp only [history, h, f₁, f₂, f₃]
  have hCost : ∑ r, ‖c r‖ ≤ Clog*Real.log N := by
    apply hc.trans
    dsimp [Clog]
    nlinarith only [hlog, hlog8, mul_nonneg hlog8 (sub_nonneg.mpr hlog)]
  have hSum :
      ‖∑ r, c r * factorTest S₁ S₂ S₃ (f₁ r) (f₂ r) (f₃ r) d‖ ≤
        (Clog*Real.log N) * (D*N / Real.log N ^ (A+1)) := by
    calc
      _ ≤ ∑ r, ‖c r‖ * (D*N / Real.log N ^ (A+1)) := by
        apply (norm_sum_le _ _).trans
        exact sum_le_sum (fun r _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hReenter r) (norm_nonneg _))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hCost (by positivity)
  rw [heq, norm_mul]
  calc
    _ ≤ ‖C‖ * ((Clog*Real.log N)*(D*N / Real.log N ^ (A+1))) :=
      mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
    _ = _ := by rw [pow_succ]; field_simp


/-- The original regular-box conclusion follows with its original statement. -/
theorem eventually_tagged_regular_cell_owner_saving
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ ω : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (hgap : 1/(1+κ) < 1-trim-width) (hω : 0 < ω)
    (cap : ℕ → ℕ) {tau : ℝ} (ht : 0 < tau) (L : ℕ → ℝ)
    (keep : ℕ → List ℕ → Bool) (tag : ℕ → ℕ → List Bool)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120))))) (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let w := (N : ℝ)^ω
      let z := (N : ℝ)^(19/96:ℝ)
      ∀ s : Row K b trim width ζ, s.N = N → ∀ owner ∈ s.ownerBank,
      ∀ key ∈ highCells (keep N) (tag N) N (cap N) w z tau,
      regularBox N (cap N) w z tau (tag N) key →
      ∀ J₁ J₂ J₃ : List (Fin (word key).length),
      (List.finRange (word key).length).Perm (J₁ ++ J₂ ++ J₃) →
      let E₁ := slotEndpoint N tau key J₁
      let E₂ := slotEndpoint N tau key J₂
      let E₃ := L N * slotEndpoint N tau key J₃
      let d := s.ownerAtom owner
      let C : ℂ := (actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
        J₁.length.factorial * J₂.length.factorial * J₃.length.factorial
      1 ≤ E₁ → 1 ≤ E₂ → 1 ≤ E₃ → E₁*E₂*E₃ < N →
      NumericGates N d.scale d.U E₁ E₂ E₃ (ζ/2000) →
      ‖regularCellError N (cap N) w z tau (L N) ζ (tag N) key d‖ ≤
        D * ‖C‖ * N / Real.log N ^ A := by
  obtain ⟨D, hD, hSave⟩ := eventually_tagged_physical_cell_owner_saving K hK (b := b)
    hwidth hζ hζmax hκ hκmax hgap hω cap ht L keep tag J hJ t khol RM RH lambda RE inputs A
  refine ⟨D, hD, ?_⟩
  filter_upwards [hSave] with N hSave
  intro w z s hs owner howner key hk hreg
  exact hSave s hs owner howner key hk (regularBox_physical hreg)


end
end ImbalancedChen.P3BActualTaggedRegularMedium
