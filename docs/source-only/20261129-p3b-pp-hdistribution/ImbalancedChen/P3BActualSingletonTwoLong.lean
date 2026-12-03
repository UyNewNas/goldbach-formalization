import ImbalancedChen.P3BActualSingletonOneLong
import ImbalancedChen.P3BSharpTwoLongReserve
import ImbalancedChen.P5OriginalHBMediumChartReserves
import Batteries.Tactic.OpenPrivate

/-! The two-long part of the original singleton Heath–Brown expansion
in 1106 `coef:prime-product-insertion` and `app:brun`. Both long
occurrences come from one original prime group. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler

noncomputable section
open Classical Filter Finset Part3
open scoped BigOperators Topology
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition P5Z.ActualHBMediumRoleSupports
open P3BActualHBSelectedOccurrence P3BActualTwoLongFibres P3BActualTwoLongProfile
open P3BActualMediumRoleProfile P3BSharpTwoLongMellin P3BSharpTwoLongReserve
open P3BActualSmoothFourierInsertion P3BActualSmoothChartPartition P4B
open P5Z.OriginalHBMediumChartReserves
open AnalyticNumberTheory.Mertens
open OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open private sum_eq_of_mutual_support from ImbalancedChen.P3BActualTwoLongFibres
open private twoLongProductError_eq_sum_kernel twoLongDiscrepancyKernel from ImbalancedChen.Part3TwoLongBrunComparison
open private mass mass_occurrences_le from ImbalancedChen.P3BActualTwoLongMass
open private orderScalar_norm_le from ImbalancedChen.P3BActualBlockFibreDivisorMass
open private dirichletProduct_positive_le_of_nonzero from ImbalancedChen.P3BActualNoMediumShortSupport
open private occupied_singleton_chart_bounds eventually_singleton_rough_budget
  eventually_singleton_mobius_below_long from ImbalancedChen.P3BActualSingletonOneLong

open private dyadicCutoff_lo dyadicCutoff_hi from ImbalancedChen.P3BActualSmoothChartPartition

set_option autoImplicit false

private abbrev Occurrence := Role × Block

private def factors (z y : ℝ) (rs : List Occurrence) : List (ArithmeticFunction ℂ) :=
  rs.map fun r => occurrenceFactor z y r.1 r.2

private def lowerProduct (rs : List Occurrence) : ℕ := (rs.map fun r => lower r.2).prod

private theorem zipFactors (z y : ℝ) (rs : List Role) (bs : List Block) :
    factors z y (rs.zip bs) = occurrenceFactors z y rs bs := by
  induction rs generalizing bs with
  | nil => simp [factors, occurrenceFactors]
  | cons r rs ih =>
    cases bs with
    | nil => simp [factors, occurrenceFactors]
    | cons b bs =>
      change occurrenceFactor z y r b :: factors z y (rs.zip bs) =
        occurrenceFactor z y r b :: occurrenceFactors z y rs bs
      rw [ih]

private theorem twoLongOccurrences {A B : ℝ} (rs : List Role) (row : List Block)
    (hlen : rs.length = row.length) (hBranch : firstMedium A B row = none)
    (hTwo : (longBlocks B row).length = 2) :
    ∃ u v : Occurrence, ∃ short : List Occurrence,
      (u :: v :: short).Perm (rs.zip row) ∧
      u ∈ rs.zip row ∧ v ∈ rs.zip row ∧
      B < (lower u.2 : ℝ) ∧ B < (lower v.2 : ℝ) ∧
      (∀ p ∈ short, (lower p.2 : ℝ) < A) := by
  let p (r : Occurrence) := decide (B < (lower r.2 : ℝ))
  let source := rs.zip row
  let long := source.filter p
  let short := source.filter (fun r => !p r)
  have hblocks : long.map Prod.snd = longBlocks B row := by
    change (source.filter ((fun b : Block => decide (B < (lower b : ℝ))) ∘ Prod.snd)).map Prod.snd = _
    rw [← List.filter_map]
    simp only [source, List.map_snd_zip hlen.symm.le, longBlocks]
  have hLength : long.length = 2 := by
    rw [← List.length_map (f := Prod.snd), hblocks, hTwo]
  obtain ⟨u, v, huv⟩ := List.length_eq_two.mp hLength
  have hu : u ∈ long := by rw [huv]; simp
  have hv : v ∈ long := by rw [huv]; simp
  have hp := List.filter_append_perm p source
  change (long ++ short).Perm source at hp
  rw [huv] at hp
  refine ⟨u, v, short, hp, (List.mem_filter.mp hu).1, (List.mem_filter.mp hv).1,
    of_decide_eq_true (List.mem_filter.mp hu).2, of_decide_eq_true (List.mem_filter.mp hv).2, ?_⟩
  intro r hr
  have hmem := (List.mem_filter.mp hr).1
  have hnot : ¬ B < (lower r.2 : ℝ) := by
    have h := (List.mem_filter.mp hr).2
    simpa [p] using h
  exact (noMedium_short_or_long hBranch (List.of_mem_zip hmem).2).resolve_right hnot

private theorem convolution_pair_fibre
    (f g : ArithmeticFunction ℂ) (S T : Finset ℕ)
    (hf : ∀ n, f n ≠ 0 → n ∈ S) (hg : ∀ n, g n ≠ 0 → n ∈ T)
    (b : ℕ) (hb : b ≠ 0) :
    (f*g) b = ∑ n ∈ S, ∑ m ∈ T, if n*m=b then f n*g m else 0 := by
  let term (d : ℕ × ℕ) : ℂ := if d.1*d.2=b then f d.1*g d.2 else 0
  rw [ArithmeticFunction.mul_apply]
  change _ = ∑ n ∈ S, ∑ m ∈ T, term (n,m)
  rw [← sum_product]
  calc
    _ = ∑ d ∈ b.divisorsAntidiagonal, term d := by
      apply sum_congr rfl
      intro d hd
      simp only [term, if_pos (Nat.mem_divisorsAntidiagonal.mp hd).1]
    _ = _ := by
      apply sum_eq_of_mutual_support
      · intro d hd h
        rw [show term d = f d.1*g d.2 by simp only [term, if_pos (Nat.mem_divisorsAntidiagonal.mp hd).1]] at h
        exact mem_product.mpr ⟨hf _ (mul_ne_zero_iff.mp h).1, hg _ (mul_ne_zero_iff.mp h).2⟩
      · intro d _ h
        by_cases he : d.1*d.2=b
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨he,hb⟩
        · exact (h (if_neg he)).elim

private theorem convolution_triple_fibre
    (f g c : ArithmeticFunction ℂ) (S T M : Finset ℕ)
    (hf : ∀ n, f n ≠ 0 → n ∈ S) (hg : ∀ n, g n ≠ 0 → n ∈ T)
    (hc : ∀ n, c n ≠ 0 → n ∈ M) (b : ℕ) (hb : b ≠ 0) :
    (f*(g*c)) b = ∑ n ∈ S, ∑ v ∈ T, ∑ m ∈ M, if n*v*m=b then f n*g v*c m else 0 := by
  let U := (T ×ˢ M).image (fun d => d.1*d.2)
  have hU (u : ℕ) (hn : (g*c) u ≠ 0) : u∈U := by
    have hu : u ≠ 0 := by
      intro h
      subst u
      exact hn ArithmeticFunction.map_zero
    by_contra ht
    apply hn
    rw [convolution_pair_fibre g c T M hg hc u hu]
    apply sum_eq_zero
    intro v hv
    apply sum_eq_zero
    intro m hm
    have he : v*m ≠ u := fun he => ht (Finset.mem_image.mpr ⟨(v,m), mem_product.mpr ⟨hv,hm⟩, he⟩)
    rw [if_neg he]
  rw [convolution_pair_fibre f (g*c) S U hf hU b hb]
  apply sum_congr rfl
  intro n _
  let w (v m u : ℕ) : ℂ := if v*m=u ∧ n*u=b then f n*g v*c m else 0
  calc
    _ = ∑ u ∈ U, ∑ v ∈ T, ∑ m ∈ M, w v m u := by
      apply sum_congr rfl
      intro u hu
      by_cases hn : n*u=b
      · have hu0 : u ≠ 0 := by intro h; apply hb; simpa only [h, mul_zero] using hn.symm
        rw [if_pos hn, convolution_pair_fibre g c T M hg hc u hu0, mul_sum]
        apply sum_congr rfl
        intro v _
        rw [mul_sum]
        apply sum_congr rfl
        intro m _
        by_cases h : v*m=u <;> simp [w, h, hn, mul_assoc]
      · simp [w, hn]
    _ = ∑ v ∈ T, ∑ m ∈ M, ∑ u ∈ U, w v m u := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro m hm
      rw [sum_eq_single (v*m)]
      · simp only [w, true_and, mul_assoc]
      · intro u _ h
        simp [w, Ne.symm h]
      · intro h
        exact (h (Finset.mem_image.mpr ⟨(v,m), mem_product.mpr ⟨hv,hm⟩, rfl⟩)).elim

private def shortCoefficient (z y τ : ℝ) (short : List Occurrence) (m : ℕ) : ℂ :=
  (factors z y short).prod m * (m:ℂ)^(Complex.I*(τ:ℂ))

private theorem actual_occurrence_profile
    (z y τ : ℝ) (hz : 0 ≤ z) (o : Fin 3) (row : List Block)
    (hlen : row.length = 2*(o.val+1)) (a : Occurrence)
    (ha : a ∈ (roles o.val).zip row)
    (k : ℕ) (hk : a.2 = .dyadic k) (hk1 : (1:ℝ) < ((2^k:ℕ):ℝ))
    (hr : a.1 = .one ∨ a.1 = .logarithm)
    (n : ℕ) (hn : n ∈ Ioc (2^k) (2^(k+1))) :
    occurrenceFactor z y a.1 a.2 n * (n:ℂ)^(Complex.I*(τ:ℂ)) =
      (roleScalar ((2^k:ℕ):ℝ) a.1:ℂ) * longProfile k a.1 τ n *
        (brunRoughIndicator (primesUpTo (Nat.floor z)) n:ℂ) := by
  obtain ⟨i,hi,hpair⟩ := List.mem_iff_getElem.mp ha
  have hri : i < row.length := by
    rw [List.length_zip,roles_length,←hlen,min_self] at hi
    exact hi
  rw [List.getElem_zip] at hpair
  have hrEq : (roles o.val)[i]'(by rw [roles_length,←hlen]; exact hri) = a.1 :=
    congrArg Prod.fst hpair
  have hbEq : row[i]'hri = a.2 := congrArg Prod.snd hpair
  have hb : row[i]'hri = .dyadic k := hbEq.trans hk
  have h := selectedLongCoefficient_eq_profile z y τ hz o row hlen ⟨i,hri⟩ k hb hk1 a.1 hrEq hr n hn
  change blockValue z y ((roles o.val)[i]'(by rw [roles_length,←hlen]; exact hri))
    (row[i]'hri) n * (n:ℂ)^(Complex.I*(τ:ℂ)) = _ at h
  rw [hrEq, hbEq] at h
  exact h

private theorem actual_twoLong_weighted_fibre
    (z y τ : ℝ) (o : Fin 3) (row : List Block) (hlen : row.length = 2*(o.val+1))
    (u v : Occurrence) (short : List Occurrence) (hp : (u::v::short).Perm ((roles o.val).zip row))
    (S T M : Finset ℕ)
    (hf : ∀ n, occurrenceFactor z y u.1 u.2 n ≠ 0 → n∈S)
    (hg : ∀ k, occurrenceFactor z y v.1 v.2 k ≠ 0 → k∈T)
    (hshort : ∀ m, (factors z y short).prod m ≠ 0 → m∈M)
    (b : ℕ) (hb : b ≠ 0) :
    singletonRetainedMass z y τ o row b =
      finiteProductMass (M ×ˢ (S ×ˢ T)) (fun t => t.1*t.2.1*t.2.2)
        (fun t => orderScalar o * shortCoefficient z y τ short t.1 *
          (occurrenceFactor z y u.1 u.2 t.2.1*(t.2.1:ℂ)^(Complex.I*(τ:ℂ))) *
          (occurrenceFactor z y v.1 v.2 t.2.2*(t.2.2:ℂ)^(Complex.I*(τ:ℂ)))) b := by
  let f := occurrenceFactor z y u.1 u.2
  let g := occurrenceFactor z y v.1 v.2
  let c := (factors z y short).prod
  have hProd : f*(g*c) = (occurrenceFactors z y (roles o.val) row).prod := by
    rw [← zipFactors]
    exact (hp.map (fun r => occurrenceFactor z y r.1 r.2)).prod_eq
  unfold singletonRetainedMass finiteProductMass
  rw [blockCoefficient_eq_occurrenceProduct z y _ b row hlen, ← hProd,
    convolution_triple_fibre f g c S T M hf hg hshort b hb]
  simp only [sum_product, mul_sum, sum_mul]
  rw [sum_comm (s := M) (t := S)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s := M) (t := T)]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro m _
  by_cases he : n*k*m=b
  · have he' : m*n*k=b := by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using he
    rw [if_pos he, if_pos he', ←he, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    unfold shortCoefficient
    dsimp [c, f, g]
    ring
  · have he' : m*n*k≠b := by
      intro h
      exact he (by simpa only [mul_comm m n, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h)
    simp only [if_neg he, if_neg he', zero_mul, mul_zero]

private theorem singletonTwoLong_error_eq
    (N k l : ℕ) (z y τ : ℝ) (hz : 0≤z) (o : Fin 3) (row : List Block)
    (hlen : row.length = 2*(o.val+1)) (u v : Occurrence) (short : List Occurrence)
    (hp : (u::v::short).Perm ((roles o.val).zip row))
    (hu : u∈(roles o.val).zip row) (hv : v∈(roles o.val).zip row)
    (hk : u.2 = .dyadic k) (hl : v.2 = .dyadic l)
    (hk1 : (1:ℝ) < ((2^k:ℕ):ℝ)) (hl1 : (1:ℝ) < ((2^l:ℕ):ℝ))
    (hr : u.1 = .one ∨ u.1 = .logarithm) (hs : v.1 = .one ∨ v.1 = .logarithm)
    (hH : 2^(k+1) ≤ 2*N) (hV : 2^(l+1) ≤ 2*N)
    (Q : Finset ℕ) (rho : ℕ → ℂ)
    (hshort : ∀ m, (factors z y short).prod m ≠ 0 → m ∈ Icc 1 N) :
    let P := primesUpTo (Nat.floor z)
    finiteProductSignedError (Icc 1 (4*N*N*N)) Q N rho (singletonRetainedMass z y τ o row) =
      (orderScalar o * ((roleScalar ((2^k:ℕ):ℝ) u.1:ℂ) * (roleScalar ((2^l:ℕ):ℝ) v.1:ℂ))) *
      twoLongJointSignedError Q (Icc 1 N) (Ioc (2^k) (2^(k+1))) (Ioc (2^l) (2^(l+1))) N rho
        (fun m n p => shortCoefficient z y τ short m * longProfile k u.1 τ n * longProfile l v.1 τ p *
          ((brunRoughIndicator P n * brunRoughIndicator P p:ℤ):ℂ)) := by
  intro P
  let S := Ioc (2^k) (2^(k+1))
  let T := Ioc (2^l) (2^(l+1))
  let M := Icc 1 N
  let B := Icc 1 (4*N*N*N)
  let f (n : ℕ) := occurrenceFactor z y u.1 u.2 n * (n:ℂ)^(Complex.I*(τ:ℂ))
  let g (p : ℕ) := occurrenceFactor z y v.1 v.2 p * (p:ℂ)^(Complex.I*(τ:ℂ))
  let w (t : ℕ × (ℕ × ℕ)) := orderScalar o * shortCoefficient z y τ short t.1 * f t.2.1 * g t.2.2
  let prod (t : ℕ × (ℕ × ℕ)) := t.1*t.2.1*t.2.2
  have ownsLong (a : Occurrence) (e : ℕ) (he : a.2 = .dyadic e) (n : ℕ)
      (hn : occurrenceFactor z y a.1 a.2 n ≠ 0) : n∈Ioc (2^e) (2^(e+1)) := by
    change blockValue z y a.1 a.2 n ≠ 0 at hn
    rw [he, blockValue] at hn
    by_contra h
    exact hn (if_neg (show ¬Owns (.dyadic e) n from fun hp => h (mem_Ioc.mpr hp)))
  have hMass (b : ℕ) (hbB : b∈B) :
      singletonRetainedMass z y τ o row b = finiteProductMass (M ×ˢ (S ×ˢ T)) prod w b :=
    actual_twoLong_weighted_fibre z y τ o row hlen u v short hp S T M
      (ownsLong u k hk) (ownsLong v l hl) hshort b (Nat.ne_of_gt (mem_Icc.mp hbB).1)
  have hB (d : ℕ × (ℕ × ℕ)) (hd : d∈M ×ˢ (S ×ˢ T)) (_ : w d ≠ 0) : prod d ∈ B := by
    obtain ⟨hm,hst⟩ := mem_product.mp hd
    obtain ⟨hn,hp'⟩ := mem_product.mp hst
    refine mem_Icc.mpr ⟨by
      exact Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hm).1 ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1))
        ((Nat.zero_le _).trans_lt (mem_Ioc.mp hp').1), ?_⟩
    calc
      _ ≤ N*(2*N)*(2*N) := Nat.mul_le_mul
        (Nat.mul_le_mul (mem_Icc.mp hm).2 ((mem_Ioc.mp hn).2.trans hH)) ((mem_Ioc.mp hp').2.trans hV)
      _ = _ := by ring
  have hreplace : finiteProductSignedError B Q N rho (singletonRetainedMass z y τ o row) =
      finiteProductSignedError B Q N rho (finiteProductMass (M ×ˢ (S ×ˢ T)) prod w) := by
    unfold finiteProductSignedError
    apply sum_congr rfl
    intro q _
    congr 1
    exact sum_congr rfl fun b hb => by rw [hMass b hb]
  change finiteProductSignedError B Q N rho (singletonRetainedMass z y τ o row) = _
  rw [hreplace, finiteProductSignedError_fibres _ _ _ _ _ _ _ hB]
  simp only [sum_product, twoLongJointSignedError, twoLongJointError, twoLongProductError_eq_sum_kernel]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro p hp'
  dsimp only [prod,w]
  rw [show f n = _ from actual_occurrence_profile z y τ hz o row hlen u hu k hk hk1 hr n hn,
    show g p = _ from actual_occurrence_profile z y τ hz o row hlen v hv l hl hl1 hs p hp',
    Int.cast_mul]
  unfold finiteProductKernel twoLongDiscrepancyKernel
  ring

private theorem shortCoefficient_mass
    (N : ℕ) (z y τ : ℝ) (short : List Occurrence) :
    (∑ m ∈ Icc 1 N, ‖shortCoefficient z y τ short m‖) ≤
      (1+Real.log (N:ℝ))^short.length * (lowerProduct short:ℝ) := by
  have hzip : (short.map Prod.fst).zip (short.map Prod.snd) = short := by
    rw [List.zip_map']
    exact List.map_id' short
  have hFactors : occurrenceFactors z y (short.map Prod.fst) (short.map Prod.snd) =
      factors z y short := by rw [← zipFactors, hzip]
  have h := mass_occurrences_le N z y (short.map Prod.fst) (short.map Prod.snd) (by simp)
  rw [hFactors, List.length_map, List.map_map] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro m hm
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp hm).1
  have hmellin : ‖(m:ℂ)^(Complex.I*(τ:ℂ))‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hm0 (Complex.I*(τ:ℂ))
  rw [shortCoefficient, norm_mul, hmellin, mul_one]

private theorem lowerProduct_le_pow (short : List Occurrence) (R : ℝ) (hR : 0 ≤ R)
    (hshort : ∀ d ∈ short, (lower d.2:ℝ) ≤ R) :
    (lowerProduct short:ℝ) ≤ R^short.length := by
  induction short with
  | nil => simp [lowerProduct]
  | cons d rest ih =>
    simp only [lowerProduct, List.map_cons, List.prod_cons, Nat.cast_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hshort d (by simp)) (ih (fun e he => hshort e (by simp [he])))
      (Nat.cast_nonneg _) hR

private theorem eventually_twoLong_short_budget {ζ : ℝ} (hζ : 0 < ζ) (hpower : 30*ζ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (X z y τ : ℝ) (short : List Occurrence),
      1 ≤ X → X ≤ 2*N → short.length ≤ 4 →
      (∀ a ∈ short, (lower a.2:ℝ) < originalLower X ζ) →
      (∀ m, (factors z y short).prod m ≠ 0 → m∈Icc 1 N) ∧
      (∑ m ∈ Icc 1 N, ‖shortCoefficient z y τ short m‖) ≤ (N:ℝ)^(1/20:ℝ) := by
  have hSupp := eventually_const_mul_rpow_le_rpow 32 (alpha:=1/40) (beta:=1) (by norm_num)
  have hPower := tendsto_natCast_atTop_atTop.eventually
    (eventually_const_mul_log_rpow_le_rpow 32 4 (1/40:ℝ) (by norm_num))
  filter_upwards [hSupp,hPower,eventually_one_le_nat_log,eventually_ge_atTop (1:ℕ)]
    with N hSuppN hPowerN hlog hN
  intro X z y τ short hX hXN hLen hShort
  let a := originalLower X ζ
  have hA : 1≤a := Real.one_le_rpow hX (by positivity)
  have hSmall : a^(4:ℕ) ≤ 2*(N:ℝ)^(1/40:ℝ) := by
    calc
      _ = X^(12*ζ) := by
        dsimp [a, originalLower]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hX)]
        congr 1
        norm_num
        ring
      _ ≤ X^(1/40:ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ ≤ (2*(N:ℝ))^(1/40:ℝ) := Real.rpow_le_rpow (by linarith) hXN (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hl : 0 < Real.log (N:ℝ) := zero_lt_one.trans_le hlog
  constructor
  · intro m hm
    obtain ⟨hmPos, hmb⟩ := dirichletProduct_positive_le_of_nonzero (factors z y short)
      (show 0≤2*a by positivity) (by
        intro f hf b hb
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hf
        change blockValue z y d.1 d.2 b ≠ 0 at hb
        have hown : Owns d.2 b := by
          by_contra hno
          exact hb (if_neg hno)
        obtain ⟨hlo,hhi⟩ := owns_bounds hown
        have hhi' : (b:ℝ) ≤ 2*(lower d.2:ℝ) := by exact_mod_cast hhi
        exact ⟨(lower_pos _).trans_le hlo,
          hhi'.trans (mul_le_mul_of_nonneg_left (hShort d hd).le (by norm_num))⟩) m hm
    apply mem_Icc.mpr
    refine ⟨hmPos,?_⟩
    have h : (m:ℝ) ≤ N := by
      calc
        _ ≤ (2*a)^(factors z y short).length := hmb
        _ ≤ (2*a)^(4:ℕ) := by
          apply pow_le_pow_right₀ (by linarith)
          simpa only [factors,List.length_map] using hLen
        _ = 16*a^(4:ℕ) := by rw [mul_pow]; norm_num
        _ ≤ 32*(N:ℝ)^(1/40:ℝ) := by linarith only [hSmall]
        _ ≤ _ := by simpa only [Real.rpow_one] using hSuppN
    exact_mod_cast h
  · let L := Real.log (N:ℝ)
    have hT := (lowerProduct_le_pow short a (zero_le_one.trans hA) (fun b hb => (hShort b hb).le)).trans
      (pow_le_pow_right₀ hA hLen)
    have hL : 1+L ≤ 2*L := by linarith
    calc
      _ ≤ (1+L)^short.length*(lowerProduct short:ℝ) := shortCoefficient_mass N z y τ short
      _ ≤ (2*L)^(4:ℕ)*(2*(N:ℝ)^(1/40:ℝ)) := by
        exact mul_le_mul ((pow_le_pow_right₀ (by linarith) hLen).trans
          (pow_le_pow_left₀ (by positivity) hL _)) (hT.trans hSmall) (Nat.cast_nonneg _) (by positivity)
      _ = (32*L^(4:ℕ))*(N:ℝ)^(1/40:ℝ) := by rw [mul_pow]; ring
      _ ≤ (N:ℝ)^(1/40:ℝ)*(N:ℝ)^(1/40:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [L,Real.rpow_ofNat] using hPowerN
      _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hN)]; norm_num

private theorem singleton_twoLong_carrier (N : ℕ) (z y τ : ℝ)
    (o : Fin 3) (row : List Block) {p : ℕ} (hpN : p ≤ N)
    (hz : 0 ≤ z) (hp : blockCoefficient z y o.val p row ≠ 0)
    (Q : Finset ℕ) (rho : ℕ → ℂ) (hN : 32 ≤ N) :
    finiteProductSignedError (Icc 1 (64*N)) Q N rho (singletonRetainedMass z y τ o row) =
      finiteProductSignedError (Icc 1 (4*N*N*N)) Q N rho (singletonRetainedMass z y τ o row) := by
  have hprod := (actual_block_product_window hz hp).2.1
  have hj : o.val ∈ Finset.range 3 := Finset.mem_range.mpr o.isLt
  have hcap : 64*N ≤ 4*N*N*N := by
    apply Nat.mul_le_mul_right N
    calc
      64 = 4*4*4 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  unfold finiteProductSignedError
  apply sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_subset
  · intro b hb
    exact mem_Icc.mpr ⟨(mem_Icc.mp hb).1, (mem_Icc.mp hb).2.trans hcap⟩
  · intro b hb hb'
    have hzero : blockCoefficient z y o.val b row = 0 := by
      by_contra h
      have hcap := (actual_block_six_slot_window hz hj h).2.2
      exact hb' (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,
        hcap.trans (Nat.mul_le_mul_left 64 (hprod.trans hpN))⟩)
    simp only [singletonRetainedMass, hzero, mul_zero, zero_mul]

private theorem singleton_long_dyadic (a : Occurrence) {B : ℝ}
    (hB : 1≤B) (ha : B < (lower a.2:ℝ)) :
    ∃ k : ℕ, a.2 = .dyadic k ∧ (1:ℝ)<((2^k:ℕ):ℝ) := by
  have hu : (1:ℝ)<(lower a.2:ℝ) := hB.trans_lt ha
  generalize a.2 = b at hu ⊢
  cases b with
  | unit => simp [lower] at hu
  | dyadic k => exact ⟨k,rfl,hu⟩

/-- The occupied no-Medium row with two long occurrences in the same
original singleton group has arbitrary retained-mode log accuracy on
the actual C high-modulus coefficient. -/
theorem eventually_actual_joint_singleton_twoLong_polylog_logAccuracy
    (K A freqPower : ℕ) {κ ζ : ℝ} (hκ : κ < 1) (hζ : 0 < ζ) (hpower : 30*ζ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ),
      0 < nu → 0 < eps → eps < epsilonBudget n eta nu →
      ∀ (E : ℕ × ℕ → Prop) (keep : ℕ → Prop) (_ : DecidablePred keep) (j : ℕ) (o : Fin 3) (row : List Block)
        (t : Fin 1 → Fin (N+1)) (τ : ℝ),
        |τ| ≤ 2*Real.pi*(1+Real.log (N:ℝ)^freqPower) →
        jointSingletonChartWeight 3 N κ j t ≠ 0 →
        let X := (2:ℝ)^j
        let z := singletonChartRoughness K j
        let y := (2*X)^(1/3:ℝ)
        blockCoefficient z y o.val (t 0).val row ≠ 0 →
        firstMedium (originalLower X ζ) (originalUpper X ζ) row = none →
        (longBlocks (originalUpper X ζ) row).length = 2 →
        let w := (N:ℝ)^(nu*eps^2)
        let B := (N:ℝ)^(nu*eps)
        let Q := (jointSupport n N eta w E).filter keep
        let rho := jointPresievedSigma n N eta w B E
        ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q:ℂ))
          (singletonRetainedMass z y τ o row)‖ ≤
          12*(N:ℝ)/Real.log (N:ℝ)^A := by
  let C : ℝ := 64+(2+4*Real.pi)^2
  have hC : 0≤C := by dsimp [C]; positivity
  have ha : 0 < 1-κ := sub_pos.mpr hκ
  let V := max 4 (2*freqPower)
  have hBrun := eventually_twoLongJointSignedError_logAccuracy (A+2) V C hC
  filter_upwards [eventually_twoLong_short_budget hζ hpower,
    eventually_singleton_rough_budget K ha, eventually_singleton_mobius_below_long ha hζ,
    hBrun, eventually_one_le_nat_log, eventually_ge_atTop (32:ℕ)]
    with N hShortN hRoughN hMobiusN hBrunN hlog hN
  intro n eta heta nu eps hnu heps he E keep _ j o row t τ hτ ht X z y hOcc hBranch hTwo w B Q rho
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hNpos : 0 < N := by omega
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hBounds := occupied_singleton_chart_bounds hNpos ht
  have hz : 0 ≤ z := by
    change 0 ≤ roughChartCutoff K (2*(2:ℝ)^j)
    unfold roughChartCutoff
    positivity
  have hpN : (t 0).val ≤ N := Nat.le_of_lt_succ (t 0).isLt
  have hProd := actual_block_product_window hz hOcc
  let l := Real.log (N:ℝ)
  have hl : 0<l := zero_lt_one.trans_le hlog
  have hLen : (roles o.val).length = row.length := (roles_length o.val).trans hProd.1.symm
  obtain ⟨u,v,short,hPerm,hu,hv,hLongU,hLongV,hs⟩ :=
    twoLongOccurrences (roles o.val) row hLen hBranch hTwo
  have hy := hMobiusN X hX hBounds.1
  have huRole := actual_long_role_is_unweighted hz hy hOcc u hu hLongU
  have hvRole := actual_long_role_is_unweighted hz hy hOcc v hv hLongV
  have hJ : 1 ≤ originalUpper X ζ := Real.one_le_rpow hX (by positivity)
  obtain ⟨k,hk,hk1⟩ := singleton_long_dyadic u hJ hLongU
  obtain ⟨r,hr,hr1⟩ := singleton_long_dyadic v hJ hLongV
  have hLenShort : short.length ≤ 4 := by
    have hh := hPerm.length_eq
    simp only [List.length_cons,List.length_zip,hLen,min_self] at hh
    have ho := o.isLt
    omega
  have hCapU : 2^k≤N := by
    have h := (hProd.2.2.2 _ (List.of_mem_zip hu).2).trans hpN
    rw [hk] at h
    exact h
  have hCapV : 2^r≤N := by
    have h := (hProd.2.2.2 _ (List.of_mem_zip hv).2).trans hpN
    rw [hr] at h
    exact h
  have hH : 2^(k+1) ≤ 2*N := by simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 hCapU
  have hV : 2^(r+1) ≤ 2*N := by simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 hCapV
  let P := primesUpTo (Nat.floor z)
  let S := Icc 1 N
  let α := shortCoefficient z y τ short
  let Q' := Q.filter (fun q => rho q ≠ 0)
  let ρ (q : ℕ) := (rho q:ℂ)
  let J := ∑ m ∈ S, ‖α m‖
  obtain ⟨hα,hMass⟩ := hShortN X z y τ short hX hBounds.2 hLenShort hs
  have hdata (q : ℕ) (hq : q ∈ Q') :=
    actual_joint_arithmetic_support (by omega : 1<N) heta hnu heps he E (mem_filter.mp hq).2
  have hQsub : Q' ⊆ Ioc 0 (Nat.floor ((N:ℝ)^(3/5:ℝ))) := by
    intro q hq
    have hScale := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (153/256:ℝ)≤3/5)
    exact mem_Ioc.mpr ⟨(hdata q hq).1, Nat.le_floor ((hdata q hq).2.2.2.2.le.trans hScale)⟩
  have hρ (q : ℕ) (hq : q ∈ Q') : ‖ρ q‖ ≤ 1 := by
    simpa only [ρ, Complex.norm_real, Real.norm_eq_abs] using (hdata q hq).2.2.2.1
  have hProdShort : 2^k * 2^r * lowerProduct short ≤ N := by
    have h1 := (hPerm.map (fun a : Occurrence => lower a.2)).prod_eq
    have hmap : ((roles o.val).zip row).map (fun a => lower a.2) = row.map lower := by
      change ((roles o.val).zip row).map (lower ∘ Prod.snd) = row.map lower
      simpa only [List.map_map] using congrArg (List.map lower) (List.map_snd_zip hLen.symm.le)
    rw [hmap] at h1
    simp only [List.map_cons,List.prod_cons,hk,hr] at h1
    change 2^k * (2^r * lowerProduct short) = _ at h1
    rw [Nat.mul_assoc,h1]
    exact hProd.2.1.trans hpN
  have hJoint : J * ((2^(k+1):ℕ):ℝ) * ((2^(r+1):ℕ):ℝ) ≤ C*(N:ℝ)*l^V := by
    let T := lowerProduct short
    have hL : 1+l≤2*l := by linarith
    have hMass' : J ≤ (2*l)^(4:ℕ)*(T:ℝ) := by
      refine (shortCoefficient_mass N z y τ short).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by linarith) hLenShort).trans
          (pow_le_pow_left₀ (by positivity) hL _)) (Nat.cast_nonneg _)
    have hProdReal : ((2^k*2^r*T:ℕ):ℝ) ≤ N := by exact_mod_cast hProdShort
    calc
      _ ≤ ((2*l)^(4:ℕ)*(T:ℝ)) * ((2^(k+1):ℕ):ℝ) * ((2^(r+1):ℕ):ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass' (by positivity)) (by positivity)
      _ = 64*l^4*((2^k*2^r*T:ℕ):ℝ) := by simp only [pow_succ,Nat.cast_mul,Nat.cast_ofNat]; ring
      _ ≤ 64*l^4*(N:ℝ) := mul_le_mul_of_nonneg_left hProdReal (by positivity)
      _ = 64*(N:ℝ)*l^4 := by ring
      _ ≤ _ := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [C]
          linarith only [sq_nonneg (2+4*Real.pi)]
        · exact pow_le_pow_right₀ hlog (le_max_left _ _)
        · positivity
        · positivity
  obtain ⟨hz1,hzx⟩ := hRoughN j hBounds.1 hBounds.2
  let f := longProfile k u.1 τ
  let g := longProfile r v.1 τ
  have hlF : 1 ≤ l^freqPower := one_le_pow₀ hlog
  have hFreq : |τ| ≤ 4*Real.pi*l^freqPower := hτ.trans (by
    nlinarith only [mul_nonneg (Real.pi_pos.le) (sub_nonneg.mpr hlF)])
  have longVar (k : ℕ) (a : Role) (hk1 : (1:ℝ)<((2^k:ℕ):ℝ)) :
      intervalVariation (2^k) (2^(k+1)) (longProfile k a τ) ≤ (2+4*Real.pi)*l^freqPower := by
    refine (longProfile_intervalVariation_le k a τ hk1).trans ?_
    nlinarith only [hFreq,hlF]
  have hVar :
      intervalVariation (2^k) (2^(k+1)) f * intervalVariation (2^r) (2^(r+1)) g ≤ C*l^V := by
    calc
      _ ≤ ((2+4*Real.pi)*l^freqPower)*((2+4*Real.pi)*l^freqPower) :=
        mul_le_mul (longVar k u.1 hk1) (longVar r v.1 hr1) (intervalVariation_nonneg _ _ _)
          (by positivity)
      _ = (2+4*Real.pi)^2*l^(2*freqPower) := by
        rw [Nat.mul_comm 2 freqPower,pow_mul]; ring
      _ ≤ _ := by
        exact mul_le_mul (by dsimp [C]; linarith)
          (pow_le_pow_right₀ hlog (le_max_right _ _)) (by positivity) hC
  have hEst := hBrunN Q' ρ (2^k) (2^(k+1)) (2^r) (2^(r+1)) (Nat.floor z) S P α f g
    hQsub (fun q hq => (hdata q hq).2.2.1.symm) hρ hz1 hzx
    (fun p hp => mem_primesUpTo.mp hp) (longProfile_norm_le_one k u.1 τ hk1)
    (longProfile_norm_le_one r v.1 τ hr1) hVar hMass hJoint
  have hQexact (D : Finset ℕ) :
      finiteProductSignedError D Q' N ρ (singletonRetainedMass z y τ o row) =
        finiteProductSignedError D Q N ρ (singletonRetainedMass z y τ o row) := by
    unfold finiteProductSignedError
    apply sum_subset (filter_subset _ _)
    intro q hq hnot
    have hzero : rho q = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hq,hn⟩)
    simp only [ρ,hzero,Complex.ofReal_zero,zero_mul]
  rw [←hQexact,singleton_twoLong_carrier N z y τ o row hpN hz hOcc Q' ρ hN,
    singletonTwoLong_error_eq N k r z y τ hz o row hProd.1 u v short hPerm
      hu hv hk hr hk1 hr1 huRole hvRole hH hV Q' ρ hα]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (roleScalar_pos hk1 u.1),abs_of_pos (roleScalar_pos hr1 v.1)]
  have hScalarU := longRoleScalar_le_log N k u.1 hk1 hCapU hlog
  have hScalarV := longRoleScalar_le_log N r v.1 hr1 hCapV hlog
  calc
    _ ≤ (3*((2*l)*(2*l)))*((N:ℝ)/l^(A+2)) := by
      apply mul_le_mul _ hEst (norm_nonneg _) (by positivity)
      exact mul_le_mul (orderScalar_norm_le o)
        (mul_le_mul hScalarU hScalarV (roleScalar_pos hr1 v.1).le (by positivity))
        (mul_nonneg (roleScalar_pos hk1 u.1).le (roleScalar_pos hr1 v.1).le) (by norm_num)
    _ = _ := by
      rw [pow_add]
      field_simp
      ring

private theorem eventually_singleton_scale_growth {a d D : ℝ}
    (ha : 0<a) (hd : 0<d) (hD : 0≤D) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, (N:ℝ)^a ≤ 2*X → D < X^d := by
  have h := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*(D+1)^d⁻¹))
  filter_upwards [h] with N hN
  intro X hX
  change 2*(D+1)^d⁻¹ ≤ (N:ℝ)^a at hN
  have hSmall : (D+1)^d⁻¹ ≤ X := by linarith only [hN,hX]
  calc
    D < D+1 := by linarith
    _ = ((D+1)^d⁻¹)^d := by
      rw [← Real.rpow_mul (by positivity : 0≤D+1), inv_mul_cancel₀ hd.ne', Real.rpow_one]
    _ ≤ X^d := Real.rpow_le_rpow (by positivity) hSmall hd.le

/-- The entire no-Medium retained-mode input for the actual C singleton.
An occupied chart row has one or two long occurrences by the original
chart reserves, and each of these cases has an actual same-coefficient
signed estimate. -/
theorem eventually_actual_joint_singleton_noMedium_polylog_logAccuracy
    (K A freqPower : ℕ) {κ ζ : ℝ} (hκ : κ < 1) (hζ : 0 < ζ) (hpower : 30*ζ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ),
      0 < nu → 0 < eps → eps < epsilonBudget n eta nu →
      ∀ (E : ℕ × ℕ → Prop) (keep : ℕ → Prop) (_ : DecidablePred keep) (j : ℕ) (o : Fin 3) (row : List Block)
        (t : Fin 1 → Fin (N+1)) (τ : ℝ),
        |τ| ≤ 2*Real.pi*(1+Real.log (N:ℝ)^freqPower) →
        jointSingletonChartWeight 3 N κ j t ≠ 0 →
        let X := (2:ℝ)^j
        let z := singletonChartRoughness K j
        let y := (2*X)^(1/3:ℝ)
        blockCoefficient z y o.val (t 0).val row ≠ 0 →
        firstMedium (originalLower X ζ) (originalUpper X ζ) row = none →
        let w := (N:ℝ)^(nu*eps^2)
        let B := (N:ℝ)^(nu*eps)
        let Q := (jointSupport n N eta w E).filter keep
        let rho := jointPresievedSigma n N eta w B E
        ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q:ℂ))
          (singletonRetainedMass z y τ o row)‖ ≤
          (12+2*(2+4*Real.pi))*(N:ℝ)/Real.log (N:ℝ)^A := by
  have ha : 0 < 1-κ := sub_pos.mpr hκ
  have hShort := eventually_singleton_scale_growth (D:=8192)
    (d:=(1/2:ℝ)-18*ζ) ha (by linarith) (by norm_num)
  have hLong := eventually_singleton_scale_growth (D:=4)
    (d:=3*ζ/4) ha (by positivity) (by norm_num)
  filter_upwards [hShort,hLong,eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log,
    eventually_actual_joint_singleton_oneLong_polylog_logAccuracy K A freqPower hκ hζ hpower,
    eventually_actual_joint_singleton_twoLong_polylog_logAccuracy K A freqPower hκ hζ hpower]
    with N hShortN hLongN hN hlog hOneN hTwoN
  intro n eta heta nu eps hnu heps he E keep _ j o row t τ hτ ht X z y hOcc hBranch w B Q rho
  have hBounds := occupied_singleton_chart_bounds (by omega : 0<N) ht
  have hX : 1≤X := one_le_pow₀ (by norm_num)
  have hz : 0≤z := by
    change 0 ≤ roughChartCutoff K (2*(2:ℝ)^j)
    unfold roughChartCutoff
    positivity
  have hWindow : originalDyadicWindow dyadicCutoff (j:ℤ) ((t 0).val:ℝ) ≠ 0 := by
    simpa only [originalDyadicChartWeight,Fin.prod_univ_one,zero_add] using (mul_ne_zero_iff.mp ht).2
  have hwin := originalDyadicWindow_support dyadicCutoff (j:ℤ) ((t 0).val:ℝ)
    dyadicCutoff_lo dyadicCutoff_hi hWindow
  rw [zpow_natCast] at hwin
  have hLow := (lt_div_iff₀ (by positivity)).mp hwin.1
  have hHigh := (div_lt_iff₀ (by positivity)).mp hwin.2
  have hDyadic : X/128 ≤ ((t 0).val:ℝ) := by dsimp [X]; linarith
  have hCube : y^(3:ℕ) = 2*X := by
    dsimp [y]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have hCases := (original_actual_noMedium_from_chart (a:=1/2) (C:=2)
    hz hX hζ.le (by norm_num) (Finset.mem_range.mpr o.isLt) hOcc
    (Real.rpow_le_self_of_one_le hX (by norm_num)) (by linarith) hDyadic hHigh.le
    (by positivity) hCube (hShortN X hBounds.1)
    (by simpa only [show (2:ℝ)*2=4 by norm_num] using hLongN X hBounds.1) hBranch).1
  have hden : 0 ≤ Real.log (N:ℝ)^A := pow_nonneg (zero_le_one.trans hlog) _
  rcases hCases with h₁ | h₂
  · exact (hOneN n eta heta nu eps hnu heps he E keep _ j o row t τ hτ ht hOcc hBranch h₁).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hden)
  · have hπ : 0 ≤ Real.pi := Real.pi_pos.le
    exact (hTwoN n eta heta nu eps hnu heps he E keep _ j o row t τ hτ ht hOcc hBranch h₂).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hden)

theorem eventually_actual_joint_singleton_twoLong_logAccuracy
    (K A : ℕ) {κ ζ : ℝ} (hκ : κ < 1) (hζ : 0 < ζ) (hpower : 30*ζ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ),
      0 < nu → 0 < eps → eps < epsilonBudget n eta nu →
      ∀ (E : ℕ × ℕ → Prop) (cutoff j : ℕ) (o : Fin 3) (row : List Block)
        (t : Fin 1 → Fin (N+1)) (τ : ℝ),
        |τ| ≤ 2*Real.pi*(1+Real.log (N:ℝ)) →
        jointSingletonChartWeight 3 N κ j t ≠ 0 →
        let X := (2:ℝ)^j
        let z := singletonChartRoughness K j
        let y := (2*X)^(1/3:ℝ)
        blockCoefficient z y o.val (t 0).val row ≠ 0 →
        firstMedium (originalLower X ζ) (originalUpper X ζ) row = none →
        (longBlocks (originalUpper X ζ) row).length = 2 →
        let w := (N:ℝ)^(nu*eps^2)
        let B := (N:ℝ)^(nu*eps)
        let Q := (jointSupport n N eta w E).filter (fun q => cutoff < q)
        let rho := jointPresievedSigma n N eta w B E
        ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q:ℂ))
          (singletonRetainedMass z y τ o row)‖ ≤
          12*(N:ℝ)/Real.log (N:ℝ)^A := by
  filter_upwards [eventually_actual_joint_singleton_twoLong_polylog_logAccuracy K A 1 hκ hζ hpower] with N hN
  intro n eta heta nu eps hnu heps he E cutoff
  simpa only [pow_one] using hN n eta heta nu eps hnu heps he E (fun q => cutoff < q) inferInstance

theorem eventually_actual_joint_singleton_noMedium_logAccuracy
    (K A : ℕ) {κ ζ : ℝ} (hκ : κ < 1) (hζ : 0 < ζ) (hpower : 30*ζ < 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ),
      0 < nu → 0 < eps → eps < epsilonBudget n eta nu →
      ∀ (E : ℕ × ℕ → Prop) (cutoff j : ℕ) (o : Fin 3) (row : List Block)
        (t : Fin 1 → Fin (N+1)) (τ : ℝ),
        |τ| ≤ 2*Real.pi*(1+Real.log (N:ℝ)) →
        jointSingletonChartWeight 3 N κ j t ≠ 0 →
        let X := (2:ℝ)^j
        let z := singletonChartRoughness K j
        let y := (2*X)^(1/3:ℝ)
        blockCoefficient z y o.val (t 0).val row ≠ 0 →
        firstMedium (originalLower X ζ) (originalUpper X ζ) row = none →
        let w := (N:ℝ)^(nu*eps^2)
        let B := (N:ℝ)^(nu*eps)
        let Q := (jointSupport n N eta w E).filter (fun q => cutoff < q)
        let rho := jointPresievedSigma n N eta w B E
        ‖finiteProductSignedError (Icc 1 (64*N)) Q N (fun q => (rho q:ℂ))
          (singletonRetainedMass z y τ o row)‖ ≤
          (12+2*(2+4*Real.pi))*(N:ℝ)/Real.log (N:ℝ)^A := by
  filter_upwards [eventually_actual_joint_singleton_noMedium_polylog_logAccuracy K A 1 hκ hζ hpower] with N hN
  intro n eta heta nu eps hnu heps he E cutoff
  simpa only [pow_one] using hN n eta heta nu eps hnu heps he E (fun q => cutoff < q) inferInstance

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
