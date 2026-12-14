import ImbalancedChen.F043V4CommonBetaTail

/-!
F043.11.rev1. SOURCE CANDIDATE.
Count the ACTUAL chart-dependent skeleton bank from shapeSum, not
the different historical universal hbBank cap.  The original signed
order scalar is used.  A full rectangle is kept if its integer
profile is live; every point of that rectangle has a uniform O(N)
complete-product cap.  Dead rectangles are omitted before truncation,
not by claiming their retained frequencies vanish.
-/
namespace ImbalancedChen.P5Z.F043V4AtlasTailAssembly
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen
open F043V4AtlasSkeleton F043V4SkeletonProfile F043V4CommonBetaTail
open F043V4RectangleTail F043V4ComplementCount
open ActualHBAtlasScalarInventory (dyadicConstant dyadicConstant_pos log2_count_le)
open CompleteProductTailDivisorBudgets (logScale logScale_one_le)
open ActualHBPostModulusLogCutoff (completeProduct massConstant)
open ActualAllRankOccurrenceFourierBridge
open AdmissibleAllRankIntegerGeometricFamily
open ExactOriginalSmoothDyadicPartition (chartBank cutoffIndex words_spec)
open OriginalDyadicRankUnion (actual_chartBank_card)
open PerGroupIntegerHBAtlasPushforward (hbCap)
open ActualHBDyadicOccurrenceFamily (blockWords blockWords_card)
open HBRightClosedDyadicRoles (Block)
open OrderedFactorTupleRectangleReindex (rectangle)
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open F043V4AtlasRowDictionary (live_ambient_upper)

inductive Valid : List ℕ → List Shape → Prop
  | nil : Valid [] []
  | cons {cj : ℕ} {js : List ℕ} {j : ℕ} {bs : List Block} {ss : List Shape}
      (hj : j∈Finset.range 3) (hb : bs∈blockWords (hbCap cj) (2*(j+1)))
      (ht : Valid js ss) :
      Valid (cj::js) ({chart:=cj,order:=j,blocks:=bs}::ss)

theorem valid_length_dim {js : List ℕ} {ss : List Shape} (h : Valid js ss) :
    ss.length=js.length ∧ dim ss≤6*js.length := by
  induction h with
  | nil => simp [dim]
  | @cons cj js j bs ss hj hb ht ih =>
    have hj' := Finset.mem_range.mp hj
    simp only [List.length_cons,dim]
    exact ⟨by omega,by omega⟩

/-- Actual original chart bank fixes its own hbCap.  A factor four
allows the two dyadic endpoint paddings. -/
theorem chart_hbCap_le {cap k : ℕ} (hc : 0<cap)
    {js : List ℕ} (hjs : js∈chartBank cap k) {cj : ℕ} (hj : cj∈js) :
    hbCap cj≤4*cap := by
  have h := (words_spec _ _ js hjs).2 cj hj
  have hidx := Finset.mem_range.mp h
  have he : cj+1≤Nat.log2 cap+2 := by unfold cutoffIndex at hidx; omega
  unfold hbCap
  calc
    _ ≤ 2^(Nat.log2 cap+2) := Nat.pow_le_pow_right (by omega : 0<2) he
    _ = 4*2^Nat.log2 cap := by rw [pow_add]; ring
    _ ≤ 4*cap := Nat.mul_le_mul_left _ (Nat.log2_self_le hc.ne')

theorem one_shape_mass (cj : ℕ) :
    (∑ j∈Finset.range 3, ‖SmoothChartHBDyadicPartition.scalar j‖ *
      ((blockWords (hbCap cj) (2*(j+1))).card:ℝ)) ≤
      7*((Nat.log2 (hbCap cj-1)+2:ℕ):ℝ)^6 := by
  let L : ℝ := (Nat.log2 (hbCap cj-1)+2:ℕ)
  have hL : 1≤L := by dsimp [L]; exact_mod_cast (show 1≤Nat.log2 (hbCap cj-1)+2 by omega)
  have h2 : L^2≤L^6 := pow_le_pow_right₀ hL (by omega)
  have h4 : L^4≤L^6 := pow_le_pow_right₀ hL (by omega)
  simp only [blockWords_card,Nat.cast_pow]
  change _ ≤ 7*L^6
  norm_num [Finset.sum_range_succ,SmoothChartHBDyadicPartition.scalar,Complex.norm_real,
    Real.norm_eq_abs,←show L=((Nat.log2 (hbCap cj-1)+2:ℕ):ℝ) from rfl]
  linarith

/-- Norm bound for the very recursive shapeSum. The test is bounded
ONLY on its actual valid skeletons, not all arbitrary lists. -/
theorem shapeSum_norm_bound (L M : ℝ) (hL : 1≤L) (hM : 0≤M) :
    ∀ (js : List ℕ) (G : List Shape → ℂ),
      (∀ cj∈js, ((Nat.log2 (hbCap cj-1)+2:ℕ):ℝ)≤L) →
      (∀ ss, Valid js ss → ‖G ss‖≤M) →
      ‖shapeSum js G‖≤(7*L^6)^js.length*M := by
  intro js
  induction js with
  | nil =>
    intro G hcap hG
    simpa [shapeSum] using hG [] Valid.nil
  | cons cj js ih =>
    intro G hcap hG
    let A := (7*L^6)^js.length*M
    have hA : 0≤A := by dsimp [A]; positivity
    have H (j : ℕ) (hj : j∈Finset.range 3) (bs : List Block)
        (hb : bs∈blockWords (hbCap cj) (2*(j+1))) :
        ‖shapeSum js (fun ss => G ({chart:=cj,order:=j,blocks:=bs}::ss))‖≤A :=
      ih _ (fun c hc => hcap c (List.mem_cons_of_mem cj hc))
        (fun ss hs => hG _ (Valid.cons hj hb hs))
    have hlocal := (one_shape_mass cj).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hcap cj (by simp)) 6) (by norm_num))
    calc
      ‖shapeSum (cj::js) G‖ ≤
        ∑ j∈Finset.range 3, ‖SmoothChartHBDyadicPartition.scalar j‖ *
          ∑ bs∈blockWords (hbCap cj) (2*(j+1)),
            ‖shapeSum js (fun ss => G ({chart:=cj,order:=j,blocks:=bs}::ss))‖ := by
        unfold shapeSum
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ∑ j∈Finset.range 3, ‖SmoothChartHBDyadicPartition.scalar j‖ *
          ((blockWords (hbCap cj) (2*(j+1))).card:ℝ)*A := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (Finset.sum_le_sum (H j hj)).trans_eq (by simp)
      _ ≤ (7*L^6)*A := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hlocal hA
      _ = _ := by simp only [List.length_cons,pow_succ,A]; ring

/-- Take X large enough for both actual chart caps and the full live
rectangles. This fixed multiplier depends only on F and K. -/
def sourceCap {K : ℕ} (F : Family K) (N : ℕ) : ℕ :=
  ⌈F.upper*(N:ℝ)⌉₊

def globalFactor {K : ℕ} (F : Family K) : ℝ :=
  (2:ℝ)^(6*K+3)*(max 1 F.upper+1)

def globalX {K : ℕ} (F : Family K) (N : ℕ) : ℝ := globalFactor F*N

theorem global_geometry {K : ℕ} (F : Family K) {N : ℕ} (hN : 0<N) :
    0<sourceCap F N ∧ 1≤globalX F N ∧ (N:ℝ)≤globalX F N ∧
      4*(sourceCap F N:ℝ)≤6*globalX F N ∧
      (2:ℝ)^(6*K)*F.upper*N≤6*globalX F N := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hpos : 0<F.upper*(N:ℝ) := by have := F.upper_pos; positivity
  have hc : 0<sourceCap F N := by
    unfold sourceCap
    by_contra hn'
    have hz : ⌈F.upper*(N:ℝ)⌉₊=0 := by omega
    have h := Nat.le_ceil (F.upper*(N:ℝ))
    rw [hz] at h
    norm_num at h
    linarith
  have hceil : (sourceCap F N:ℝ)≤(max 1 F.upper+1)*N := by
    unfold sourceCap
    have h := Nat.ceil_lt_add_one hpos.le
    have hmax := mul_le_mul_of_nonneg_right (le_max_right 1 F.upper) (Nat.cast_nonneg N)
    nlinarith
  have hpow : (1:ℝ)≤2^(6*K) := one_le_pow₀ (by norm_num)
  have hmax : 1≤max 1 F.upper+1 := by linarith [le_max_left (1:ℝ) F.upper]
  have hmax' : F.upper≤max 1 F.upper+1 := by linarith [le_max_right (1:ℝ) F.upper]
  have hbase : (1:ℝ)≤2^(6*K)*(max 1 F.upper+1) := one_le_mul hpow hmax
  have hA : (max 1 F.upper+1)*N≤globalX F N := by
    unfold globalX globalFactor
    rw [pow_add]
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow)
      (show 0≤(max 1 F.upper+1)*(N:ℝ) by positivity)]
  have hNX : (N:ℝ)≤globalX F N := by
    exact (le_mul_of_one_le_left (Nat.cast_nonneg N) hmax).trans hA
  have hprod : (2:ℝ)^(6*K)*F.upper*N≤globalX F N := by
    unfold globalX globalFactor
    rw [pow_add]
    norm_num
    nlinarith [mul_nonneg (show 0≤(2:ℝ)^(6*K)*(N:ℝ) by positivity)
      (sub_nonneg.mpr hmax')]
  exact ⟨hc,hn.trans hNX,hNX,by linarith [hceil.trans hA],by linarith⟩

/-- On a live full rectangle, including its zero-profile points,
the common X is a complete-product cap. -/
theorem live_fullRectangle_cap {K t : ℕ} (F : Family K)
    {N : ℕ} (hN : 0<N) (k : Fin (K+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block) (ht : t≤6*K)
    (hlive : ∃ y∈rectangle bs,integerChartWeight F N k own R trim y≠0)
    (z : Fin t → ℕ) (hz : z∈rectangle bs) :
    (completeProduct z:ℝ)≤6*globalX F N := by
  obtain ⟨y,hy,hw⟩ := hlive
  have hcompare : (completeProduct z:ℝ)≤(2:ℝ)^t*(completeProduct y:ℝ) := by
    exact_mod_cast rectangle_product_compare bs hy hz
  have hp := live_ambient_upper F N k own R trim y hw
  have hpow : (2:ℝ)^t≤(2:ℝ)^(6*K) :=
    pow_le_pow_right₀ (by norm_num) ht
  exact hcompare.trans ((mul_le_mul hpow hp (Nat.cast_nonneg _) (by positivity)).trans
    (by simpa only [mul_assoc] using (global_geometry F hN).2.2.2.2))

/-- Exact outer atlas norm assembly with a local bound on the actual
skeletons.  Its scalar loss is 7K, including the genuine chart bank.
No hypothetical hbBank equality is needed. -/
theorem actual_atlas_norm_bound (K cap : ℕ) (X M : ℝ)
    (hc : 0<cap) (hX : 1≤X) (hcap : 4*(cap:ℝ)≤6*X) (hM : 0≤M)
    (G : (k : Fin (K+1)) → List ℕ → List Shape → ℂ)
    (hG : ∀ k js,js∈chartBank cap k.val → ∀ ss,Valid js ss → ‖G k js ss‖≤M) :
    ‖∑ k : Fin (K+1),∑ js∈chartBank cap k.val,shapeSum js (G k js)‖≤
      ((K+1:ℕ):ℝ)*7^K*(dyadicConstant*logScale X)^(7*K)*M := by
  let L := dyadicConstant*logScale X
  have hC : 1≤dyadicConstant := by
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold dyadicConstant
    linarith [div_nonneg (by norm_num : (0:ℝ)≤1) hh.le]
  have hL : 1≤L := one_le_mul hC (logScale_one_le hX)
  have hc' : (cap:ℝ)≤6*X := by linarith [Nat.cast_nonneg cap]
  have hcount : ((cutoffIndex cap+1:ℕ):ℝ)≤L := by
    simpa [cutoffIndex,L,Nat.add_assoc] using log2_count_le hX cap hc'
  have hshape (k : Fin (K+1)) (js : List ℕ) (hjs : js∈chartBank cap k.val) :
      ‖shapeSum js (G k js)‖≤(7*L^6)^k.val*M := by
    have hlen := (words_spec _ _ js hjs).1
    rw [←hlen]
    apply shapeSum_norm_bound L M hL hM js _ _ (hG k js hjs)
    intro cj hj
    have hb := chart_hbCap_le hc hjs hj
    have hbr : ((hbCap cj-1:ℕ):ℝ)≤6*X :=
      (show ((hbCap cj-1:ℕ):ℝ)≤(4:ℝ)*cap by exact_mod_cast
        (Nat.sub_le (hbCap cj) 1).trans hb).trans hcap
    exact log2_count_le hX _ hbr
  have hrank (k : Fin (K+1)) :
      (∑ js∈chartBank cap k.val,‖shapeSum js (G k js)‖)≤7^K*L^(7*K)*M := by
    have hk : k.val≤K := by omega
    calc
      _ ≤ ∑ _js∈chartBank cap k.val,(7*L^6)^k.val*M :=
        Finset.sum_le_sum (hshape k)
      _ = ((cutoffIndex cap+1:ℕ):ℝ)^k.val*((7*L^6)^k.val*M) := by
        rw [Finset.sum_const,nsmul_eq_mul,actual_chartBank_card,Nat.cast_pow]
      _ ≤ L^k.val*((7*L^6)^k.val*M) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcount _) (by positivity)
      _ = 7^k.val*L^(7*k.val)*M := by
        rw [mul_pow,←pow_mul,show 7*k.val=k.val+6*k.val by omega,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤7) hk)
          (pow_le_pow_right₀ hL (Nat.mul_le_mul_left 7 hk)) (by positivity) (by positivity)) hM
  calc
    _ ≤ ∑ k : Fin (K+1),∑ js∈chartBank cap k.val,‖shapeSum js (G k js)‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
    _ ≤ ∑ _k : Fin (K+1),7^K*L^(7*K)*M :=
      Finset.sum_le_sum (fun k _ => hrank k)
    _ = _ := by simp [L,nsmul_eq_mul,mul_assoc]

/-- The actual shape tail, with one literal rank transport.
The live test is made on the entire integer rectangle BEFORE the
Fourier truncation. A dead rectangle contributes neither retained
piece nor tail; this is not a modewise assertion. -/
def shapeTail {K : ℕ} (F : Family K)
    (n N : ℕ) (eta : ℚ) (nu0 epsilon trim : ℝ)
    (mask : ℕ×ℕ → Prop) (accuracy E : ℕ)
    (k : Fin (K+1)) (js : List ℕ) (ss : List Shape) : ℂ :=
  if hr : ss.length=k.val then
    let own := fun a : Fin (dim ss) => Fin.cast hr (shapeOwner ss a)
    let R := fun j : Fin k.val => shapeScales ss (Fin.cast hr.symm j)
    let bs := blockVec ss
    if ∃ y∈rectangle bs,integerChartWeight F N k own R trim y≠0 then
      let w := (N:ℝ)^(nu0*epsilon^2)
      let B := (N:ℝ)^(nu0*epsilon)
      rectTail F N k own R trim bs (rectangle bs)
        (ExactOriginalSmoothDyadicPartition.beforeHBCutoff K js)
        (shapeCutoffs ss) (shapeRoles ss)
        (jointSupport n N eta w mask) (jointRho n N eta w B mask)
        (commonCutoff K (globalX F N) accuracy E)
    else 0
  else 0

def atlasTail {K : ℕ} (F : Family K)
    (n N : ℕ) (eta : ℚ) (nu0 epsilon trim : ℝ)
    (mask : ℕ×ℕ → Prop) (accuracy E : ℕ) : ℂ :=
  ∑ k : Fin (K+1),∑ js∈chartBank (sourceCap F N) k.val,
    shapeSum js (shapeTail F n N eta nu0 epsilon trim mask accuracy E k js)

/-- Uniform aggregate for the explicit chart-dependent atlasTail.
This consumes the original common-beta local theorem and the proven
skeleton inventory, with one common cutoff. The final identification
with the original prime-source decomposition still keeps its trim,
proper power, rough-prime, wall and remainder terms separate. -/
theorem exists_actual_atlas_tail {K : ℕ} (F : Family K) :
    ∃ C : ℝ,∃ E : ℕ,0≤C ∧
      ∀ (n N : ℕ) (eta : ℚ) (nu0 epsilon trim : ℝ)
        (mask : ℕ×ℕ → Prop) (accuracy : ℕ),
        1<N → 0<eta → 0<nu0 → 0<epsilon → epsilon<epsilonBudget n eta nu0 →
        ‖atlasTail F n N eta nu0 epsilon trim mask accuracy E‖≤
          C*(N:ℝ)/logScale (N:ℝ)^(accuracy+3) := by
  obtain ⟨CD,CC,E,hCD,hCC,H⟩ := exists_commonBeta_rectangle_tail F
  let C1 : ℝ := (6*K:ℕ)*CD*(massConstant 0+CC)
  let C2 : ℝ := (K+1:ℕ)*7^K*dyadicConstant^(7*K)*C1
  have hC1 : 0≤C1 := by unfold C1 massConstant; positivity
  have hC2 : 0≤C2 := by
    have := dyadicConstant_pos
    dsimp [C2]
    positivity
  have hGF : 0≤globalFactor F := by unfold globalFactor; positivity
  refine ⟨C2*globalFactor F,E,mul_nonneg hC2 hGF,?_⟩
  intro n N eta nu0 epsilon trim mask accuracy hN heta hnu he heb
  have hNp : 0<N := by omega
  obtain ⟨hc,hX,hNX,hcap,_⟩ := global_geometry F hNp
  let X := globalX F N
  let M := C1*X/logScale X^(accuracy+7*K+3)
  have hM : 0≤M := by dsimp [M]; positivity
  have hpiece (k : Fin (K+1)) (js : List ℕ) (hjs : js∈chartBank (sourceCap F N) k.val)
      (ss : List Shape) (hv : Valid js ss) :
      ‖shapeTail F n N eta nu0 epsilon trim mask accuracy E k js ss‖≤M := by
    obtain ⟨hl,hd⟩ := valid_length_dim hv
    have hjslen := (words_spec _ _ js hjs).1
    have hr : ss.length=k.val := hl.trans hjslen
    have ht : dim ss≤6*K := hd.trans (Nat.mul_le_mul_left 6 (by omega))
    simp only [shapeTail,dif_pos hr]
    let own := fun a : Fin (dim ss) => Fin.cast hr (shapeOwner ss a)
    let R := fun j : Fin k.val => shapeScales ss (Fin.cast hr.symm j)
    let bs := blockVec ss
    by_cases live : ∃ y∈rectangle bs,integerChartWeight F N k own R trim y≠0
    · rw [if_pos live]
      exact H n N eta nu0 epsilon mask k (dim ss) own R trim bs
        (rectangle bs) (ExactOriginalSmoothDyadicPartition.beforeHBCutoff K js)
        (shapeCutoffs ss) (shapeRoles ss) X accuracy hN heta hnu he heb ht
        (fun j => shapeScales_pos ss _) (Finset.Subset.refl _) hX hNX
        (fun y hy => live_fullRectangle_cap F hNp k own R trim bs ht live y hy)
    · rw [if_neg live,norm_zero]
      exact hM
  have hb := actual_atlas_norm_bound K (sourceCap F N) X M hc hX hcap hM
    (fun k js => shapeTail F n N eta nu0 epsilon trim mask accuracy E k js) hpiece
  have hLX : 0<logScale X := zero_lt_one.trans_le (logScale_one_le hX)
  have hLN : 1≤logScale (N:ℝ) :=
    logScale_one_le (by exact_mod_cast hNp)
  have hlog : logScale (N:ℝ)≤logScale X := by
    unfold logScale
    exact add_le_add_left (Real.log_le_log (by positivity) (by linarith)) _
  unfold atlasTail
  apply hb.trans
  calc
    _ = C2*X/logScale X^(accuracy+3) := by
      dsimp [M,C2]
      rw [mul_pow,show accuracy+7*K+3=(accuracy+3)+7*K by omega,pow_add]
      field_simp [hLX.ne']
      ring
    _ ≤ C2*X/logScale (N:ℝ)^(accuracy+3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (zero_le_one.trans hLN) hlog _)
    _ = _ := by dsimp [X,globalX]; ring

/-- The full integer piece, with exactly the same rank transport,
physical coefficient and original HB test as shapeTail. -/
def shapeFull {K : ℕ} (F : Family K)
    (n N : ℕ) (eta : ℚ) (nu0 epsilon trim : ℝ)
    (mask : ℕ×ℕ → Prop) (k : Fin (K+1)) (js : List ℕ) (ss : List Shape) : ℂ :=
  if hr : ss.length=k.val then
    let own := fun a : Fin (dim ss) => Fin.cast hr (shapeOwner ss a)
    let R := fun j : Fin k.val => shapeScales ss (Fin.cast hr.symm j)
    let w := (N:ℝ)^(nu0*epsilon^2)
    let B := (N:ℝ)^(nu0*epsilon)
    ImbalancedChen.PrimeProducts.MellinInsertion20261028.exactDiscrepancy
      (rectangle (blockVec ss)) (jointSupport n N eta w mask)
      (jointRho n N eta w B mask) completeProduct N
      (fun y => ActualHBPostModulusLogCutoff.hbSlots
        (ExactOriginalSmoothDyadicPartition.beforeHBCutoff K js)
        (shapeCutoffs ss) (shapeRoles ss) y *
          (integerChartWeight F N k own R trim y:ℂ))
  else 0

/-- The retained piece discards a dead rectangle only at the whole
integer-rectangle level. On every live rectangle it uses the same
full rectangular carrier, including its zero-profile points. -/
def shapeRetained {K : ℕ} (F : Family K)
    (n N : ℕ) (eta : ℚ) (nu0 epsilon trim : ℝ)
    (mask : ℕ×ℕ → Prop) (accuracy E : ℕ)
    (k : Fin (K+1)) (js : List ℕ) (ss : List Shape) : ℂ :=
  if hr : ss.length=k.val then
    let own := fun a : Fin (dim ss) => Fin.cast hr (shapeOwner ss a)
    let R := fun j : Fin k.val => shapeScales ss (Fin.cast hr.symm j)
    let bs := blockVec ss
    if ∃ y∈rectangle bs,integerChartWeight F N k own R trim y≠0 then
      let w := (N:ℝ)^(nu0*epsilon^2)
      let B := (N:ℝ)^(nu0*epsilon)
      ImbalancedChen.PrimeProducts.MellinInsertion20261028.exactDiscrepancy
        (rectangle bs) (jointSupport n N eta w mask)
        (jointRho n N eta w B mask) completeProduct N
        (fun y => ActualHBPostModulusLogCutoff.hbSlots
          (ExactOriginalSmoothDyadicPartition.beforeHBCutoff K js)
          (shapeCutoffs ss) (shapeRoles ss) y *
            ActualEuclideanPhysicalFourier.truncatedPhysical (dim ss)
              (actualEuclideanChart F N k own
                (P4BUpperPairOrderedRowGeometry.blockScales bs) R trim)
              (commonCutoff K (globalX F N) accuracy E)
              (WithLp.toLp 2 (logOccurrence
                (P4BUpperPairOrderedRowGeometry.blockScales bs) y)))
    else 0
  else 0

theorem shapeTail_eq_sub {K : ℕ} (F : Family K)
    (n N : ℕ) (eta : ℚ) (nu0 epsilon trim : ℝ)
    (mask : ℕ×ℕ → Prop) (accuracy E : ℕ)
    (k : Fin (K+1)) (js : List ℕ) (ss : List Shape) :
    shapeTail F n N eta nu0 epsilon trim mask accuracy E k js ss =
      shapeFull F n N eta nu0 epsilon trim mask k js ss -
        shapeRetained F n N eta nu0 epsilon trim mask accuracy E k js ss := by
  by_cases hr : ss.length=k.val
  · simp only [shapeTail,shapeFull,shapeRetained,dif_pos hr]
    let own := fun a : Fin (dim ss) => Fin.cast hr (shapeOwner ss a)
    let R := fun j : Fin k.val => shapeScales ss (Fin.cast hr.symm j)
    let bs := blockVec ss
    by_cases hl : ∃ y∈rectangle bs,integerChartWeight F N k own R trim y≠0
    · rw [if_pos hl,if_pos hl]
      rfl
    · rw [if_neg hl,if_neg hl,sub_zero]
      symm
      unfold ImbalancedChen.PrimeProducts.MellinInsertion20261028.exactDiscrepancy
        ImbalancedChen.PrimeProducts.MellinInsertion20261028.functional
      apply Finset.sum_eq_zero
      intro y hy
      have hz : integerChartWeight F N k own R trim y=0 := by
        by_contra h
        exact hl ⟨y,hy,h⟩
      simp [own,R,bs] at hz
      simp [hz]
  · simp [shapeTail,shapeFull,shapeRetained,hr]

theorem shapeSum_sub : ∀ (js : List ℕ) (G H : List Shape → ℂ),
    shapeSum js (fun ss => G ss-H ss)=shapeSum js G-shapeSum js H := by
  intro js
  induction js with
  | nil => intro G H; rfl
  | cons cj js ih =>
    intro G H
    simp only [shapeSum]
    simp_rw [ih,Finset.sum_sub_distrib,mul_sub]

/-- Actual aggregate tail is exactly the full integer atlas minus
the retained atlas with dead rectangles removed before separation. -/
theorem atlasTail_eq_sub {K : ℕ} (F : Family K)
    (n N : ℕ) (eta : ℚ) (nu0 epsilon trim : ℝ)
    (mask : ℕ×ℕ → Prop) (accuracy E : ℕ) :
    atlasTail F n N eta nu0 epsilon trim mask accuracy E =
      (∑ k : Fin (K+1),∑ js∈chartBank (sourceCap F N) k.val,
        shapeSum js (shapeFull F n N eta nu0 epsilon trim mask k js)) -
      (∑ k : Fin (K+1),∑ js∈chartBank (sourceCap F N) k.val,
        shapeSum js (shapeRetained F n N eta nu0 epsilon trim mask accuracy E k js)) := by
  unfold atlasTail
  simp_rw [shapeTail_eq_sub,shapeSum_sub,Finset.sum_sub_distrib]

#print axioms shapeTail_eq_sub
#print axioms shapeSum_sub
#print axioms atlasTail_eq_sub

#print axioms exists_actual_atlas_tail

#print axioms valid_length_dim
#print axioms chart_hbCap_le
#print axioms one_shape_mass
#print axioms shapeSum_norm_bound
#print axioms global_geometry
#print axioms live_fullRectangle_cap
#print axioms actual_atlas_norm_bound
end
end ImbalancedChen.P5Z.F043V4AtlasTailAssembly
