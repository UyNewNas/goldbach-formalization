import ImbalancedChen.P3BActualCompactRankTwo
import ImbalancedChen.P3BActualCompactShortMedium
import ImbalancedChen.P3BMarkedMediumSquarefreeReturn

/-! Medium return for the original rough-rank-two compact upper coefficient.
The smaller scale places the raw prime in factor three. The larger scale
places it in factor one. The positive small-prime attachment always stays
with the other prime in factor two. -/

namespace ImbalancedChen.P5Z.ActualCompactRankTwo

noncomputable section
open Classical Filter Finset
open scoped BigOperators Topology
open Part3 P3BActualMediumFamily P3BActualMediumScale
open P3BActualSmoothFourierInsertion P3BActualSmoothNoMediumGeometry
open P3BActualSmoothCarrierWidening P3BActualAttachedCoarseCap
open HBRightClosedDyadicRoles
open U1011OriginalFifteenMediumNumericGates UniqueHalfOpenDyadicFactors
open ActualCommonFineWEndpointInputs
open Part3.M001.F041Drappeau20261203 MeasureTheory
open MarkedMediumSquarefreeReturn
open private sum_factor_eq_dyadic card_indices_le from ImbalancedChen.P3BAll16ComputedWModeSum

private theorem numeric_rankTwo {x U q b v s kap : ℝ} {N : ℕ}
    (hx : 1 < x) (hv : 0 < v) (hvmax : v ≤ 1/1000) (hs : s = v/2000)
    (hkap : kap ≤ s/200) (hUlo : x^(2*v) ≤ U) (hUhi : U ≤ x^(1/3+v/2))
    (hq : 1 ≤ q) (hb : 1 ≤ b)
    (hqN : q ≤ (N : ℝ)^thirdPrefixRho) (hbN : b ≤ (N : ℝ)^(77/384 : ℝ))
    (hNx : (N : ℝ) ≤ x^(1+kap)) :
    NumericGates N x U (if x^(1/5 : ℝ) ≤ U then q else 1) b
      (if x^(1/5 : ℝ) ≤ U then 1 else q) s := by
  have hxp := zero_lt_one.trans hx
  have hU0 : 0 ≤ U := (Real.rpow_nonneg hxp.le _).trans hUlo
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hUpper : U ≤ x^(7/20 : ℝ) := hUhi.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have hNX : (N : ℝ) ≤ x^(100001/100000 : ℝ) := hNx.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have hA (a d : ℝ) (ha : 0 ≤ a) (hd : (100001/100000 : ℝ)*a ≤ d) :
      (N : ℝ)^a ≤ x^d := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hNX ha).trans ?_
    rw [← Real.rpow_mul hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hd
  have hqX : q ≤ x^(99/500 : ℝ) := hqN.trans
    (hA _ _ (by norm_num [thirdPrefixRho]) (by norm_num [thirdPrefixRho]))
  have hbX : b ≤ x^(201/1000 : ℝ) := hbN.trans (hA _ _ (by norm_num) (by norm_num))
  have hR := hA (7/32) (221/1000) (by norm_num) (by norm_num)
  by_cases hBig : x^(1/5 : ℝ) ≤ U
  · simp only [if_pos hBig, NumericGates, one_pow, mul_one, Real.one_rpow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        q ≤ x^(99/500 : ℝ) := hqX
        _ < x^(1/5-s) := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
        _ = x^(1/5 : ℝ)*x^(-s) := by rw [← Real.rpow_add hxp, sub_eq_add_neg]
        _ ≤ _ := mul_le_mul_of_nonneg_right hBig (Real.rpow_nonneg hxp.le _)
    · calc
        _ ≤ (x^(7/20 : ℝ))^2*x^(201/1000 : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ hU0 hUpper _) hbX hb0 (by positivity)
        _ = x^(901/1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
          norm_num
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
    · calc
        _ ≤ x^(221/1000 : ℝ)*x^(7/20 : ℝ)*x^(99/500 : ℝ)*(x^(201/1000 : ℝ))^5 :=
          mul_le_mul (mul_le_mul (mul_le_mul hR hUpper hU0 (by positivity)) hqX hq0 (by positivity))
            (pow_le_pow_left₀ hb0 hbX _) (by positivity) (by positivity)
        _ = x^(887/500 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le,
            ← Real.rpow_add hxp, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
          norm_num
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
    · calc
        _ ≤ (x^(7/20 : ℝ))^(23/16 : ℝ)*x^(99/500 : ℝ)*(x^(201/1000 : ℝ))^(73/16 : ℝ) :=
          mul_le_mul (mul_le_mul (Real.rpow_le_rpow hU0 hUpper (by norm_num)) hqX hq0 (by positivity))
            (Real.rpow_le_rpow hb0 hbX (by norm_num)) (by positivity) (by positivity)
        _ = x^(25891/16000 : ℝ) := by
          rw [← Real.rpow_mul hxp.le, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
          norm_num
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  · have hUpper' := (lt_of_not_ge hBig).le
    simp only [if_neg hBig, NumericGates, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        _ < x^(2*v-s) := Real.one_lt_rpow hx (by linarith)
        _ = x^(2*v)*x^(-s) := by rw [← Real.rpow_add hxp, sub_eq_add_neg]
        _ ≤ _ := mul_le_mul_of_nonneg_right hUlo (Real.rpow_nonneg hxp.le _)
    · calc
        _ ≤ (x^(1/5 : ℝ))^2*x^(201/1000 : ℝ)*(x^(99/500 : ℝ))^2 :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ hU0 hUpper' _) hbX hb0 (by positivity))
            (pow_le_pow_left₀ hq0 hqX _) (by positivity) (by positivity)
        _ = x^(997/1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hxp.le,
            ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
          norm_num
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
    · calc
        _ ≤ x^(221/1000 : ℝ)*x^(1/5 : ℝ)*(x^(201/1000 : ℝ))^5*(x^(99/500 : ℝ))^2 :=
          mul_le_mul (mul_le_mul (mul_le_mul hR hUpper' hU0 (by positivity))
            (pow_le_pow_left₀ hb0 hbX _) (by positivity) (by positivity))
            (pow_le_pow_left₀ hq0 hqX _) (by positivity) (by positivity)
        _ = x^(911/500 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hxp.le,
            ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
          norm_num
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
    · calc
        _ ≤ (x^(1/5 : ℝ))^(23/16 : ℝ)*(x^(201/1000 : ℝ))^(73/16 : ℝ)*(x^(99/500 : ℝ))^(39/16 : ℝ) :=
          mul_le_mul (mul_le_mul (Real.rpow_le_rpow hU0 hUpper' (by norm_num))
            (Real.rpow_le_rpow hb0 hbX (by norm_num)) (by positivity) (by positivity))
            (Real.rpow_le_rpow hq0 hqX (by norm_num)) (by positivity) (by positivity)
        _ = x^(5399/3200 : ℝ) := by
          simp only [← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
          norm_num
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)

open private admitted_spec admitted_prime from ImbalancedChen.P3BActualCompactRankTwo

private abbrev primes (e epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  admittedPrimes e m N (cap N) ((N : ℝ)^(epsilon^2)) ((N : ℝ)^thirdPrefixRho)

private abbrev attached (e epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : Finset ℕ :=
  attachedPrimeModuli e m N (cap N) ((N : ℝ)^(epsilon^2)) ((N : ℝ)^thirdPrefixRho)

private def primeWeight (e epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) (p : ℕ) : ℝ :=
  if p ∈ primes e epsilon m N cap then 1 else 0

private abbrev attachedWeight (e epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ) : ℕ → ℝ :=
  attachedPrimeCoefficient e m N (cap N) ((N : ℝ)^(epsilon^2)) ((N : ℝ)^thirdPrefixRho)
    ((N : ℝ)^epsilon)

private theorem primeWeight_active {e epsilon : ℝ} {m N : ℕ} {cap : ℕ → ℕ} {q : ℕ}
    (hq : primeWeight e epsilon m N cap q ≠ 0) :
    q ∈ primes e epsilon m N cap ∧ 0 < q ∧ q.Coprime N ∧
      (q : ℝ) ≤ (N : ℝ)^thirdPrefixRho := by
  have hm : q ∈ primes e epsilon m N cap := by
    by_contra hn
    exact hq (if_neg hn)
  have hU := (admitted_spec hm).1
  have hp := mem_roughPrimeUniverse_prime hU
  exact ⟨hm, hp.pos, hp.coprime_iff_not_dvd.mpr (mem_roughPrimeUniverse_not_dvd hU),
    (mem_roughPrimeUniverse_upper hU).le⟩

private theorem attachedWeight_bound {e epsilon : ℝ} {m N : ℕ} {cap : ℕ → ℕ}
    (hN : 1 < N) (heps : epsilon ≤ 1/384) {q : ℕ}
    (hq : attachedWeight e epsilon m N cap q ≠ 0) :
    (q : ℝ) ≤ (N : ℝ)^(77/384 : ℝ) := by
  obtain ⟨_, _, a, p, rfl, _, ha, hp, _⟩ := attachedPrime_active hq
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hpz := (mem_roughPrimeUniverse_upper (admitted_spec hp).1).le
  rw [Nat.cast_mul]
  calc
    _ ≤ (N : ℝ)^epsilon * (N : ℝ)^thirdPrefixRho :=
      mul_le_mul ha.le hpz (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (N : ℝ)^(epsilon+thirdPrefixRho) := (Real.rpow_add (zero_lt_one.trans hN') _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN'.le (by norm_num [thirdPrefixRho] at heps ⊢; linarith)

private def unitWeight (p : ℕ) : ℂ := if p = 1 then 1 else 0

private theorem unitWeight_mem (q N : ℕ) :
    ‖unitWeight q‖ ≤ 1 ∧ (unitWeight q ≠ 0 → q.Coprime N) := by
  by_cases hq : q = 1 <;> simp [unitWeight, hq]

private def factored (d : MediumAtom) (e epsilon : ℝ) (m N : ℕ) (cap : ℕ → ℕ)
    (i j : ℕ) : MediumAtom :=
  let big := d.scale^(1/5 : ℝ) ≤ d.U
  let α := fun q => (piece (primeWeight e epsilon m N cap) i q : ℂ)
  { d with
    Q1 := if big then length i else 1
    Q2 := length j
    Q3 := if big then 1 else length i
    gamma1 := if big then α else unitWeight
    gamma2 := fun q => (piece (attachedWeight e epsilon m N cap) j q : ℂ)
    gamma3 := if big then unitWeight else α }

private structure RankTwoRow (K : ℕ) (v b trim width e epsilon : ℝ)
    (mesh : ℕ) (cap : ℕ → ℕ) where
  source : Row K b trim width v
  i : ℕ
  j : ℕ
  primeActive : ∃ p, piece (primeWeight e epsilon mesh source.N cap) i p ≠ 0
  attachedActive : ∃ p, piece (attachedWeight e epsilon mesh source.N cap) j p ≠ 0

private abbrev RankTwoRow.atom {K : ℕ} {v b trim width e epsilon : ℝ}
    {mesh : ℕ} {cap : ℕ → ℕ} (a : RankTwoRow K v b trim width e epsilon mesh cap) : MediumAtom :=
  factored a.source.atom e epsilon mesh a.source.N cap a.i a.j

private theorem rankTwo_family
    (K : ℕ) (hK : 2 ≤ K) {v b trim width kap : ℝ}
    (hv : 0 < v) (hvmax : v ≤ 1/1000) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (e epsilon : ℝ) (heps : epsilon ≤ 1/384) (mesh : ℕ) (cap : ℕ → ℕ) :
    ∃ N₀ : ℕ,
      let I := {w : RankTwoRow K v b trim width e epsilon mesh cap // N₀ ≤ w.source.N}
      UniformAuxiliarySW (fun i : I => i.val.atom) 1 ∧ ∀ i : I,
        MediumAdmissible 11 (v/2000) kap (1 / (2048 * Real.exp width)) i.val.atom := by
  have hgap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  obtain ⟨Ns, hSW, hsrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b := b) hwidth hkap hv hgap
  let N₀ := max 2 Ns
  let I := {w : RankTwoRow K v b trim width e epsilon mesh cap // N₀ ≤ w.source.N}
  refine ⟨N₀, ?_, ?_⟩
  · intro A hA
    obtain ⟨D,hD,x₀,hx₀,hBound⟩ := hSW A hA
    refine ⟨D,hD,x₀,hx₀,?_⟩
    intro i hi k q a hk hq ha
    exact hBound ⟨i.val.source, (le_max_right _ _).trans i.property⟩ hi k q a hk hq ha
  · intro i
    let w := i.val
    let s := w.source
    have hN1 : 1 < s.N := (by norm_num : 1 < (2 : ℕ)).trans_le
      ((le_max_left _ _).trans i.property)
    obtain ⟨hU,hV,hx,hLo,hHi,hUlo,hUhi,hα,hrough,hβ⟩ :=
      hsrc ⟨s, (le_max_right _ _).trans i.property⟩
    have hres : s.atom.residue.natAbs = s.N := by rw [s.atom_residue, Int.natAbs_natCast]
    have hQ : length w.i ≤ (s.N : ℝ)^thirdPrefixRho := by
      obtain ⟨q,hq⟩ := w.primeActive
      exact active_length_le hq (primeWeight_active (piece_nonzero hq).1).2.2.2
    have hB : length w.j ≤ (s.N : ℝ)^(77/384 : ℝ) := by
      obtain ⟨q,hq⟩ := w.attachedActive
      exact active_length_le hq (attachedWeight_bound hN1 heps (piece_nonzero hq).1)
    have hx1 : 1 < s.atom.scale := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hx
    have hNum := numeric_rankTwo hx1 hv hvmax rfl hsmall hUlo hUhi
      (length_one_le w.i) (length_one_le w.j) hQ hB (by simpa only [hres] using hHi)
    have hPrime (q : ℕ) : ‖(piece (primeWeight e epsilon mesh s.N cap) w.i q : ℂ)‖ ≤ 1 ∧
        ((piece (primeWeight e epsilon mesh s.N cap) w.i q : ℂ) ≠ 0 → q.Coprime s.N) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine ⟨piece_unit _ (fun q => by unfold primeWeight; split <;> norm_num) _ _, ?_⟩
      intro hq
      have hq' : piece (primeWeight e epsilon mesh s.N cap) w.i q ≠ 0 := by exact_mod_cast hq
      exact (primeWeight_active (piece_nonzero hq').1).2.2.1
    have hAttached (q : ℕ) : ‖(piece (attachedWeight e epsilon mesh s.N cap) w.j q : ℂ)‖ ≤ 1 ∧
        ((piece (attachedWeight e epsilon mesh s.N cap) w.j q : ℂ) ≠ 0 → q.Coprime s.N) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine ⟨piece_unit _ (fun q => ?_) _ _, ?_⟩
      · by_cases hq : attachedWeight e epsilon mesh s.N cap q = 0
        · simp [hq]
        · exact (attachedPrime_active hq).2.1
      · intro hq
        have hq' : piece (attachedWeight e epsilon mesh s.N cap) w.j q ≠ 0 := by exact_mod_cast hq
        obtain ⟨_,_,_,_,_,_,_,_,hcop⟩ := attachedPrime_active (piece_nonzero hq').1
        exact hcop
    refine ⟨hU,hV,?_,length_one_le w.j,?_,hx,hLo,hHi,hNum.1,hNum.2.1,?_,?_,hα,hrough,hβ,?_,?_,?_⟩
    · dsimp only [RankTwoRow.atom, factored, w, s]
      split <;> first | exact length_one_le _ | exact le_rfl
    · dsimp only [RankTwoRow.atom, factored, w, s]
      split <;> first | exact length_one_le _ | exact le_rfl
    · rw [show i.val.atom.residue.natAbs = s.N from hres]
      exact hNum.2.2.1
    · norm_num [NumericGates, RankTwoRow.atom, factored] at hNum ⊢
      exact hNum.2.2.2
    · intro q _
      rw [show i.val.atom.residue.natAbs = s.N from hres]
      dsimp only [RankTwoRow.atom, factored, w, s]
      split <;> first | exact hPrime q | exact unitWeight_mem q s.N
    · intro q _
      rw [show i.val.atom.residue.natAbs = s.N from hres]
      exact hAttached q
    · intro q _
      rw [show i.val.atom.residue.natAbs = s.N from hres]
      dsimp only [RankTwoRow.atom, factored, w, s]
      split <;> first | exact hPrime q | exact unitWeight_mem q s.N

open private Row.atom_product_mem_widened from ImbalancedChen.P3BActualMediumAtomSum

private theorem factored_squarefree_sum (d : MediumAtom) (e epsilon : ℝ) (m N : ℕ)
    (cap : ℕ → ℕ) (i j : ℕ) :
    squarefreeSignedError (factored d e epsilon m N cap i j) =
      ∑ p ∈ factorCarrier (length i), ∑ b ∈ factorCarrier (length j),
        (piece (primeWeight e epsilon m N cap) i p : ℂ) *
        (piece (attachedWeight e epsilon m N cap) j b : ℂ) *
          (if Squarefree (p*b) then d.discrepancy (p*b) else 0) := by
  have hOne : factorCarrier 1 = {1,2} := by norm_num [factorCarrier]; decide
  have hD (q : ℕ) : (factored d e epsilon m N cap i j).discrepancy q = d.discrepancy q := rfl
  unfold squarefreeSignedError
  simp only [hD]
  by_cases hBig : d.scale^(1/5 : ℝ) ≤ d.U
  · simp only [factored, if_pos hBig, hOne]
    simp [unitWeight, mul_ite]
  · simp only [factored, if_neg hBig, hOne]
    simp [unitWeight, mul_ite]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun b _ => ?_
    rw [show b*p = p*b by ac_rfl, mul_comm (↑(piece (attachedWeight e epsilon m N cap) j b) : ℂ)]

private theorem owner_rankTwo_eq_dyadic (d : MediumAtom) {e h epsilon : ℝ} (he : 0 ≤ e)
    {m N : ℕ} (hN : 1 < N) (hpε : epsilon ≤ 1/384) (cap : ℕ → ℕ) :
    let Q := rankTwoModuli e h epsilon m N cap
    let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun n => actualExtendedThirdCompactUpperPolicy e h m n false) cap N
    (∑ q ∈ Q, (ρ q : ℂ) * d.discrepancy q) =
      (1 / 2 : ℂ) * ∑ j ∈ indices ((N : ℝ)^(77/384 : ℝ)),
        ∑ i ∈ indices ((N : ℝ)^thirdPrefixRho),
          squarefreeSignedError (factored d e epsilon m N cap i j) := by
  intro Q ρ
  rw [rankTwo_signed_eq_squarefree_tensor he hN cap d.discrepancy]
  congr 1
  let fp := primeWeight e epsilon m N cap
  let fb := attachedWeight e epsilon m N cap
  let P := primes e epsilon m N cap
  let B := attached e epsilon m N cap
  let H (p b : ℕ) := if Squarefree (p*b) then d.discrepancy (p*b) else 0
  let I := indices ((N : ℝ)^thirdPrefixRho)
  let J := indices ((N : ℝ)^(77/384 : ℝ))
  have hp (p : ℕ) (hp : fp p ≠ 0) := primeWeight_active hp
  have hab (b : ℕ) (hb : fb b ≠ 0) := attachedPrime_active hb
  have hfp0 : fp 0 = 0 := by
    by_contra h
    exact (lt_irrefl _) (hp 0 h).2.1
  have hfb0 : fb 0 = 0 := by
    by_contra h
    obtain ⟨_,_,a,p,hap,ha,_,hp,_⟩ := hab 0 h
    exact (mul_ne_zero (actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ ha).1
      (admitted_prime hp).ne_zero) hap.symm
  have hTrans :
      (∑ p ∈ P, ∑ b ∈ B, if Squarefree (p*b) then (fb b : ℂ) * d.discrepancy (p*b) else 0) =
      ∑ j ∈ J, ∑ i ∈ I, squarefreeSignedError (factored d e epsilon m N cap i j) := by
    have hbEq (p : ℕ) :
        (∑ b ∈ B, (fb b : ℂ) * H p b) =
          ∑ j ∈ J, ∑ b ∈ factorCarrier (length j), (piece fb j b : ℂ) * H p b :=
      sum_factor_eq_dyadic B J fb (fun b hb => (hab b hb).1)
        (reconstruct fb _ hfb0 (fun b hb => attachedWeight_bound hN hpε hb)) (H p)
    have hpEq (j b : ℕ) :
        (∑ p ∈ P, (fp p : ℂ) * ((piece fb j b : ℂ) * H p b)) =
          ∑ i ∈ I, ∑ p ∈ factorCarrier (length i),
            (piece fp i p : ℂ) * ((piece fb j b : ℂ) * H p b) :=
      sum_factor_eq_dyadic P I fp (fun p hp' => (hp p hp').1)
        (reconstruct fp _ hfp0 (fun p hp' => (hp p hp').2.2.2)) (fun p => _)
    calc
      _ = ∑ p ∈ P, ∑ b ∈ B, (fb b : ℂ) * H p b := by simp only [H, mul_ite, mul_zero]
      _ = ∑ p ∈ P, ∑ j ∈ J, ∑ b ∈ factorCarrier (length j), (piece fb j b : ℂ) * H p b :=
        sum_congr rfl fun p _ => hbEq p
      _ = ∑ j ∈ J, ∑ b ∈ factorCarrier (length j), ∑ p ∈ P,
          (piece fb j b : ℂ) * H p b := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
      _ = ∑ j ∈ J, ∑ b ∈ factorCarrier (length j), ∑ i ∈ I, ∑ p ∈ factorCarrier (length i),
          (piece fp i p : ℂ) * ((piece fb j b : ℂ) * H p b) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
        rw [← hpEq]
        exact sum_congr rfl fun p hp => by simp [fp, primeWeight, P, hp]
      _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm, factored_squarefree_sum]
        exact sum_congr rfl fun p _ => sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

  exact hTrans

private theorem factored_modulus_support (d : MediumAtom) (e epsilon : ℝ) (m N : ℕ)
    (cap : ℕ → ℕ) (i j : ℕ) (hN : 1 < N) (heps : epsilon ≤ 1/384)
    (u b v : ℕ)
    (hn : (factored d e epsilon m N cap i j).gamma1 u *
      (factored d e epsilon m N cap i j).gamma2 b *
      (factored d e epsilon m N cap i j).gamma3 v ≠ 0) :
    u*b*v ∈ Icc 1 N ∧ ∃ a r : ℕ, u*b*v = a*r ∧ Squarefree a ∧
      ∀ p : ℕ, p.Prime → p ∣ r → (N : ℝ)^(epsilon^2) ≤ (p : ℝ) := by
  have hn₁ : (factored d e epsilon m N cap i j).gamma1 u ≠ 0 := by
    intro hz
    exact hn (by rw [hz,zero_mul,zero_mul])
  have hn₂ : (factored d e epsilon m N cap i j).gamma2 b ≠ 0 := by
    intro hz
    exact hn (by rw [hz,mul_zero,zero_mul])
  have hn₃ : (factored d e epsilon m N cap i j).gamma3 v ≠ 0 := by
    intro hz
    exact hn (by rw [hz,mul_zero])
  change (piece (attachedWeight e epsilon m N cap) j b : ℂ) ≠ 0 at hn₂
  have hb : piece (attachedWeight e epsilon m N cap) j b ≠ 0 := by
    exact_mod_cast hn₂
  have hb' := (piece_nonzero hb).1
  obtain ⟨p, hp, heq⟩ : ∃ p, primeWeight e epsilon m N cap p ≠ 0 ∧ u*b*v = p*b := by
    by_cases hBig : d.scale^(1/5 : ℝ) ≤ d.U
    · have hu : piece (primeWeight e epsilon m N cap) i u ≠ 0 := by
        simp only [factored, if_pos hBig] at hn₁
        exact_mod_cast hn₁
      have hv : v = 1 := by
        by_contra hne
        exact hn₃ (by simp only [factored, if_pos hBig, unitWeight, if_neg hne])
      exact ⟨u, (piece_nonzero hu).1, by simp [hv]⟩
    · have hv : piece (primeWeight e epsilon m N cap) i v ≠ 0 := by
        simp only [factored, if_neg hBig] at hn₃
        exact_mod_cast hn₃
      have hu : u = 1 := by
        by_contra hne
        exact hn₁ (by simp only [factored, if_neg hBig, unitWeight, if_neg hne])
      exact ⟨v, (piece_nonzero hv).1, by simp [hu,mul_comm]⟩
  obtain ⟨hpM, hp0, _, hpz⟩ := primeWeight_active hp
  have hb0 := (piece_nonzero hb).2.1
  have hbz := attachedWeight_bound hN heps hb'
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hBound : (p*b : ℝ) ≤ N := by
    calc
      _ ≤ (N : ℝ)^thirdPrefixRho * (N : ℝ)^(77/384 : ℝ) :=
        mul_le_mul hpz hbz (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ)^(thirdPrefixRho + 77/384) :=
        (Real.rpow_add (zero_lt_one.trans hN') _ _).symm
      _ ≤ _ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN'.le
          (show thirdPrefixRho + 77/384 ≤ (1 : ℝ) by norm_num [thirdPrefixRho])
  obtain ⟨_,_,a,q,hbEq,ha,_,hq,_⟩ := attachedPrime_active hb'
  refine ⟨mem_Icc.mpr ⟨by rw [heq]; exact Nat.mul_pos hp0 hb0, by rw [heq]; exact_mod_cast hBound⟩,
    a,p*q,by rw [heq,hbEq]; ac_rfl,actualSmallRosserSupport_squarefree _ _ _ ha,?_⟩
  intro l hl hdiv
  rcases hl.dvd_mul.mp hdiv with hdp | hdq
  · have heq : l = p := (Nat.prime_dvd_prime_iff_eq hl (admitted_prime hpM)).mp hdp
    exact heq.symm ▸ mem_roughPrimeUniverse_lower (admitted_spec hpM).1
  · have heq : l = q := (Nat.prime_dvd_prime_iff_eq hl (admitted_prime hq)).mp hdq
    exact heq.symm ▸ mem_roughPrimeUniverse_lower (admitted_spec hq).1

private theorem rankTwo_medium_modes
    (K : ℕ) (hK : 2 ≤ K) {v b trim width kap : ℝ}
    (hv : 0 < v) (hvmax : v ≤ 1/1000) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    {e h epsilon : ℝ} (he₀ : 0 ≤ e) (hε : 0 < epsilon) (heps : epsilon ≤ 1/384)
    (mesh : ℕ) (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∀ A : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ N0 : ℕ, ∀
    (s : Row K b trim width v), N0 ≤ s.N →
    (1 : ℝ) < ((2 ^ s.k : ℕ) : ℝ) →
    (∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod ≤ s.N ∧ p₁.prod ≤ s.N) →
    let Q := rankTwoModuli e h epsilon mesh s.N cap
    let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap s.N
    ‖finiteProductSignedError (widenedCarrier width s.N) Q s.N (fun q => (ρ q : ℂ))
      (modeBlockMass K s.N s.j s.order s.pair s.xi)‖ ≤
        ‖s.modeScalar‖ * (D * s.N / Real.log s.N ^ A) := by
  intro A
  obtain ⟨Nw, hSW, hAdm⟩ := rankTwo_family K hK hv hvmax (b := b)
    hwidth hkap hsmall hreserve e epsilon heps mesh cap
  have hsave := f041RestrictedMedium_of_classical_spectral_inputs _ 11 1 J₀ hJ
    (by positivity : 0 < v/2000) (by linarith : v/2000 < 1/100)
    (c₀ := 1 / (2048 * Real.exp width)) hkap.le (by linarith) (by positivity)
    hAdm hSW t khol RM RH lambda RE hClassical
  obtain ⟨B, hB, x0, hx0, hbound⟩ := hsave ((A + 2 : ℕ) : ℝ) (by positivity)
  let C₀ : ℝ := 4096 * Real.exp width + 1
  obtain ⟨Ne, hCollision⟩ := eventually_atTop.mp
    (eventually_squarefree_sub_medium_log_saving (A + 2) 11
      (ω := epsilon^2) (C := C₀) (sq_pos_of_pos hε) (by dsimp [C₀]; positivity))
  have hgap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  obtain ⟨Nm, hmove⟩ := Filter.eventually_atTop.mp
    (eventually_actual_medium_moving_residue K (b := b) hwidth hkap hgap)
  let N0 := max 2 (max Nw (max (max Nm Ne) (max ⌈x0 ^ (1 + kap)⌉₊ ⌈Real.exp 1⌉₊)))
  let C : ℝ := 2048 * Real.exp width
  let c : ℝ := 1 / Real.log 2 + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let B' : ℝ := B * C * (1 + kap) ^ ((A + 2 : ℕ) : ℝ)
  have hB' : 0 < B' := by dsimp [B', C]; positivity
  refine ⟨13 * c^2 * (B' + 1), by positivity, N0, ?_⟩
  intro s hs hU hCaps Q ρ
  let I := indices ((s.N : ℝ)^thirdPrefixRho)
  let J := indices ((s.N : ℝ)^(77/384 : ℝ))
  have hwN : Nw ≤ s.N := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hmNe : max Nm Ne ≤ s.N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hmN : Nm ≤ s.N := (le_max_left _ _).trans hmNe
  have heN : Ne ≤ s.N := (le_max_right _ _).trans hmNe
  have hN2 : 2 ≤ s.N := (le_max_left _ _).trans hs
  have hN : 1 < (s.N : ℝ) := by exact_mod_cast (show 1 < s.N by omega)
  have hceil : ⌈x0 ^ (1 + kap)⌉₊ ≤ s.N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hs)))
  have hlogN : 1 ≤ Real.log s.N := by
    have hceil' : ⌈Real.exp 1⌉₊ ≤ s.N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hs)))
    have hexp := (Nat.le_ceil (Real.exp 1)).trans (Nat.cast_le.mpr hceil')
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hone (owner : Block) (ho : owner ∈ s.ownerBank) (i j : ℕ) :
      ‖squarefreeSignedError (factored (s.ownerAtom owner) e epsilon mesh s.N cap i j)‖ ≤
        (B' + 1) * s.N / Real.log s.N ^ (A + 2) := by
    obtain ⟨vrow, hNv, hvrow⟩ := s.ownerAtom_in_family ho
    let d := factored vrow.atom e epsilon mesh vrow.N cap i j
    have heq : factored (s.ownerAtom owner) e epsilon mesh s.N cap i j = d := by
      dsimp only [d]
      rw [hNv, hvrow]
    rw [heq]
    by_cases hpActive : ∃ q, piece (primeWeight e epsilon mesh vrow.N cap) i q ≠ 0
    · by_cases hbActive : ∃ q, piece (attachedWeight e epsilon mesh vrow.N cap) j q ≠ 0
      · let row : RankTwoRow K v b trim width e epsilon mesh cap := ⟨vrow, i, j, hpActive, hbActive⟩
        have hmoving := hmove vrow.N (hNv.symm ▸ hmN) vrow.j vrow.order vrow.pair vrow.witness vrow.occupied
          vrow.i vrow.owner vrow.ps vrow.owns vrow.owner_owns
        dsimp only at hmoving
        rw [← vrow.atom_scale] at hmoving
        have hscaleN : (s.N : ℝ) ≤ d.scale ^ (1 + kap) := by
          change (s.N : ℝ) ≤ vrow.atom.scale ^ (1 + kap)
          rw [← hNv]
          exact hmoving.2.2
        have hx1 : 1 < d.scale :=
          (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hmoving.1
        have hx₀ : x0 ≤ d.scale := by
          apply (Real.rpow_le_rpow_iff (zero_lt_one.trans hx0).le (zero_lt_one.trans hx1).le (by positivity : 0 < 1 + kap)).mp
          exact ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)).trans hscaleN
        have hd := hbound ⟨row, hNv.symm ▸ hwN⟩ hx₀
        have hupper := occupied_medium_owner_scale_bounds K vrow.N (hNv.symm ▸ hN2) hwidth
          vrow.j vrow.order vrow.pair vrow.witness vrow.occupied vrow.i vrow.owner vrow.ps vrow.owns vrow.owner_owns
        have hscaleUpper : d.scale ≤ C * s.N := by
          change vrow.atom.scale ≤ _
          rw [vrow.atom_scale, ← hNv]
          exact hupper.2.2.2.1
        have hlogx : 0 < Real.log d.scale := Real.log_pos hx1
        have hlogs : Real.log s.N ≤ (1 + kap) * Real.log d.scale := by
          have hl := Real.log_le_log (zero_lt_one.trans hN) hscaleN
          rwa [Real.log_rpow (zero_lt_one.trans hx1)] at hl
        have hpows := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log s.N) hlogs
          (by positivity : 0 ≤ ((A + 2 : ℕ) : ℝ))
        rw [Real.mul_rpow (by positivity : 0 ≤ 1 + kap) hlogx.le] at hpows
        have hdPay : ‖d.signedError‖ ≤ B' * s.N / Real.log s.N ^ (A + 2) := by
          rw [← Real.rpow_natCast]
          calc
            _ ≤ B * d.scale / Real.log d.scale ^ ((A + 2 : ℕ) : ℝ) := hd
            _ ≤ B * (C * s.N) / Real.log d.scale ^ ((A + 2 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscaleUpper hB.le) (by positivity)
            _ = B' * s.N / ((1 + kap) ^ ((A + 2 : ℕ) : ℝ) * Real.log d.scale ^ ((A + 2 : ℕ) : ℝ)) := by
              dsimp [B']
              rw [← mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by positivity : 0 < 1 + kap) _).ne']
              ring
            _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos (by linarith : 0 < Real.log s.N) _) hpows
        let Y := Nat.ceil (4096 * (Real.exp width * (s.N : ℝ)))
        have hY : (Y : ℝ) ≤ C₀ * s.N := by
          have hc := Nat.ceil_lt_add_one
            (show 0 ≤ 4096 * (Real.exp width * (s.N : ℝ)) by positivity)
          change (Y : ℝ) < _ at hc
          dsimp only [C₀]
          nlinarith only [hc, hN]
        have hRes : d.residue = (s.N : ℤ) := by
          change vrow.atom.residue = (s.N : ℤ)
          rw [vrow.atom_residue, hNv]
        have hAdmRow := hAdm ⟨row, hNv.symm ▸ hwN⟩
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hα,_,hβ,hγ₁,hγ₂,hγ₃⟩ := hAdmRow
        have hS (n : ℕ) (hn : n ∈ d.alphaCarrier) (m : ℕ) (hm : m ∈ d.betaCarrier)
            (hprod : d.alpha n * d.beta m ≠ 0) : n*m ∈ Icc 1 Y := by
          rw [← heq] at hn hm hprod
          exact Row.atom_product_mem_widened s hN2 hwidth owner n m hn hm hprod
        have hmod (a b c : ℕ) (hprod : d.gamma1 a * d.gamma2 b * d.gamma3 c ≠ 0) :
            a*b*c ∈ Icc 1 s.N ∧ ∃ f r : ℕ, a*b*c = f*r ∧ Squarefree f ∧
              ∀ p : ℕ, p.Prime → p ∣ r → (s.N : ℝ)^(epsilon^2) ≤ (p : ℝ) := by
          rw [← heq] at hprod
          exact factored_modulus_support _ e epsilon mesh s.N cap i j
            (by omega : 1 < s.N) heps a b c hprod
        have hSq := hCollision s.N heN d Y hRes hY hα hβ
          (fun q hq => (hγ₁ q hq).1) (fun q hq => (hγ₂ q hq).1)
          (fun q hq => (hγ₃ q hq).1) hS (fun a _ b _ c _ habc => hmod a b c habc)
        calc
          _ ≤ ‖d.signedError‖ + ‖d.signedError - squarefreeSignedError d‖ := by
            simpa only [sub_sub_cancel] using norm_sub_le d.signedError (d.signedError - squarefreeSignedError d)
          _ ≤ B' * (s.N : ℝ) / Real.log s.N ^ (A + 2) +
              (s.N : ℝ) / Real.log s.N ^ (A + 2) := add_le_add hdPay hSq
          _ = _ := by ring
      · rw [factored_squarefree_sum]
        push Not at hbActive
        simp only [hbActive, Complex.ofReal_zero, mul_zero, zero_mul, sum_const_zero, norm_zero]
        positivity
    · rw [factored_squarefree_sum]
      push Not at hpActive
      simp only [hpActive, Complex.ofReal_zero, zero_mul, sum_const_zero, norm_zero]
      positivity
  have hCard {t : ℝ} (ht₁ : t ≤ 1) :
      ((indices ((s.N : ℝ)^t)).card : ℝ) ≤ c * Real.log s.N :=
    card_indices_le hN hlogN zero_le_one (Real.rpow_le_rpow_of_exponent_le hN.le ht₁)
  have hOwner (owner : Block) (ho : owner ∈ s.ownerBank) :
      ‖∑ j ∈ J, ∑ i ∈ I, squarefreeSignedError (factored (s.ownerAtom owner) e epsilon mesh s.N cap i j)‖ ≤
        c^2 * ((B' + 1)*s.N / Real.log s.N ^ A) := by
    let Berr := (B' + 1)*(s.N : ℝ) / Real.log s.N ^ (A + 2)
    have hI := hCard (t := thirdPrefixRho) (by norm_num [thirdPrefixRho])
    have hJ := hCard (t := 77/384) (by norm_num)
    have hLog : 0 < Real.log s.N := by linarith
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ J, ∑ _i ∈ I, Berr :=
        sum_le_sum fun j _ => (norm_sum_le _ _).trans (sum_le_sum fun i _ => hone owner ho i j)
      _ = ((J.card : ℝ) * I.card) * Berr := by simp [mul_assoc]
      _ ≤ (c * Real.log s.N)^2 * Berr :=
        mul_le_mul_of_nonneg_right (by rw [pow_two]; exact mul_le_mul hJ hI (Nat.cast_nonneg _) (by positivity))
          (by dsimp [Berr]; positivity)
      _ = _ := by dsimp only [Berr]; rw [pow_add, mul_pow]; field_simp
  have hsum : ‖∑ owner ∈ s.ownerBank,
      ∑ j ∈ J, ∑ i ∈ I, squarefreeSignedError (factored (s.ownerAtom owner) e epsilon mesh s.N cap i j)‖ ≤
      13 * c^2 * ((B' + 1)*s.N / Real.log s.N ^ A) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _owner ∈ s.ownerBank, c^2 * ((B' + 1)*s.N / Real.log s.N ^ A) :=
        sum_le_sum fun owner ho => hOwner owner ho
      _ = (s.ownerBank.card : ℝ) * (c^2 * ((B' + 1)*s.N / Real.log s.N ^ A)) := by simp
      _ ≤ 13 * (c^2 * ((B' + 1)*s.N / Real.log s.N ^ A)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
      _ = _ := by ring
  rw [s.mode_error_eq_sum_medium_discrepancies hN2 hwidth hU hCaps Q]
  have hreindex (owner : Block) :
      (∑ q ∈ Q, (ρ q : ℂ) * (s.ownerAtom owner).discrepancy q) =
        (1 / 2 : ℂ) * ∑ j ∈ J, ∑ i ∈ I,
          squarefreeSignedError (factored (s.ownerAtom owner) e epsilon mesh s.N cap i j) :=
    owner_rankTwo_eq_dyadic (s.ownerAtom owner) he₀ (show 1 < s.N by omega) heps cap
  simp_rw [hreindex]
  rw [← mul_sum, norm_mul, norm_mul]
  norm_num [Complex.norm_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2 : ℝ) ≤ 1)).trans (by
    simpa only [mul_div_assoc, mul_assoc] using hsum)


open P4B
open ImbalancedChen.P5Z.ActualComputedWLocalScale (modeScalar_norm_le_log_sq)
open private signedError_filter_active from ImbalancedChen.P3BAll16ComputedWFourier
open P3BActualSmoothBlockOrders P3BActualMediumSlot P3BActualNoMediumRetainedModes
open P3BActualSmoothChartPartition P3BActualSmoothProjectedCharts P3BActualSmoothReciprocalLogJets
open ActualHBMediumBranchPartition
open private blockPairMass_eq_zero_of_unoccupied from ImbalancedChen.P3BActualRetainedModeChartBudget
open private eventually_paired_block_of_retained_modes projected_order_of_paired_blocks
  eventually_paired_smooth_of_projected_orders from ImbalancedChen.P3BAll16ActualPairedSmoothPP

/-- The rough-rank-two physical moduli of the actual compact upper coefficient pay
the occupied retained modes in both Heath--Brown branches. -/
theorem eventually_compact_rankTwo_occupied_retained_modes
    (P K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1/384) (hε : 0 < epsilon) (hepsilon : epsilon ≤ e)
    (mesh : ℕ) (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := rankTwoModuli e h epsilon mesh N cap
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap N
      ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block),
        pair ∈ blockPairBank N order →
        (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b trim width N j order pair t ≠ 0) →
        ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * N / Real.log N ^ P := by
  obtain ⟨D, hD, Nv, hmode⟩ := rankTwo_medium_modes K hK hv hvmax (b := b) (h := h)
    hwidth hkap hsmall hreserve he₀ hε (hepsilon.trans he) mesh cap J₀ hJ t khol RM RH lambda RE
    hClassical (P + 2)
  have hscaleGap : 1 / (1 + kap) < 1 - trim - width := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + kap))).mp hreserve
    apply (div_lt_iff₀ (by positivity : 0 < 1 + kap)).2
    nlinarith only [hmul, hkap]
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  refine ⟨36 * D + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop Nv, eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,
    eventually_occupied_medium_mode_error_eq_atom_sum K hb hwidth hv hshort hgapExponent hgap,
    eventually_owned_group_products_le_target K hb hwidth ha hgapA,
    eventually_actual_medium_owner_local_window K hK (b := b) hwidth hkap hv hscaleGap,
    eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
      K P hb hwidth hv hshort hgapExponent hgap (by linarith)] with
    N hNv hN hlog hRows hCaps hWin hLong
  intro Q ρ j order pair hbank hocc xi hxi
  obtain ⟨witness, hw⟩ := hocc
  cases hbranch : firstMedium (originalLower (completeChartScale j) v)
      (originalUpper (completeChartScale j) v) (pair.1 ++ pair.2) with
  | none =>
    let S := Q.filter (fun q => ρ q ≠ 0)
    have hArt (q : ℕ) (hq : q ∈ S) := by
      obtain ⟨hqQ, hne⟩ := mem_filter.mp hq
      exact activeModuli_geometry e h epsilon mesh N cap hN he₀ he hepsilon
        (mem_filter.mpr ⟨rankTwoModuli_subset e h epsilon mesh N cap hqQ,hne⟩)
    have hQ : S ⊆ Ioc 0 ⌊(N : ℝ) ^ (3/5 : ℝ)⌋₊ := by
      intro q hq
      exact mem_Ioc.mpr ⟨(hArt q hq).1, Nat.le_floor ((hArt q hq).2.2.2.2.trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [thirdPrefixTheta])))⟩
    have hbound := hLong S (fun q => (ρ q : ℂ)) hQ
      (fun q hq => (hArt q hq).2.2.1.symm) (fun q hq => (hArt q hq).2.2.2.1)
      j order pair hbank ⟨witness, hw⟩ hbranch xi hxi
    rw [show S = Q.filter (fun q => ρ q ≠ 0) from rfl, signedError_filter_active] at hbound
    apply hbound.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 36 * D + 1 by linarith only [hD]) (Nat.cast_nonneg N)
  | some pos =>
    let seed : MediumAtom :=
      ⟨1, 1, 1, 1, 1, N, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    obtain ⟨s, hsn, hsj, hso, hsp, hsxi, _, _, _, _⟩ :=
      hRows j order pair witness hbank hw pos hbranch xi hxi seed
    have hsN : 2 ≤ s.N := hsn.symm ▸ hN
    rw [← hsn] at hWin hCaps
    have hMed := (firstMedium_some s.first).choose_spec.1
    have hLocal := hWin s.j s.order s.pair s.witness s.occupied s.i s.owner s.ps
      s.owns s.owner_owns hMed s.xi s.retained
    dsimp only at hLocal
    rw [s.dyadic] at hLocal
    have hBound := hmode s (hsn.symm ▸ hNv) hLocal.1
      (hCaps s.j s.order s.pair s.witness s.occupied)
    have hslog : 1 ≤ Real.log s.N := hsn.symm ▸ hlog
    have hScalar := modeScalar_norm_le_log_sq s hsN hslog
    dsimp only at hBound
    rw [hsn, hsj, hso, hsp, hsxi] at hBound
    rw [hsn] at hScalar
    calc
      _ ≤ ‖s.modeScalar‖ * (D * (N : ℝ) / Real.log N ^ (P + 2)) := hBound
      _ ≤ (36 * Real.log N ^ 2) * (D * (N : ℝ) / Real.log N ^ (P + 2)) :=
        mul_le_mul_of_nonneg_right hScalar (by positivity)
      _ = 36 * D * (N : ℝ) / Real.log N ^ P := by rw [pow_add]; field_simp
      _ ≤ _ := by gcongr; linarith

/-- The original smooth paired PP restricted to the rough-rank-two part
of the compact upper coefficient. Both HB branches use the same restriction
and preserve the actual coefficient on it. -/
theorem eventually_compact_rankTwo_smooth_signedPP
    (K : ℕ) (hK : 2 ≤ K)
    {v b trim width kap alpha a : ℝ} (hv : 0 < v) (hvmax : v ≤ 1/1000)
    (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ (v/2000)/200)
    (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * v < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    {e h epsilon : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1/384) (hε : 0 < epsilon) (hepsilon : epsilon ≤ e)
    (mesh : ℕ) (cap : ℕ → ℕ) (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) ((((v/2000) / 280) / 8) / (44 * (kap + 120))))) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let Q := rankTwoModuli e h epsilon mesh N cap
      let ρ := attachedUpperCoefficient 1 thirdPrefixRho epsilon
        (fun M => actualExtendedThirdCompactUpperPolicy e h mesh M false) cap N
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
        D * N / Real.log N ^ A := by
  intro A _hA
  let P := ⌈A⌉₊
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  obtain ⟨D, hD, hModes⟩ := eventually_compact_rankTwo_occupied_retained_modes (P + 14) K hK (h := h)
    hv hvmax hb hwidth hkap hsmall hreserve hshort hgapExponent hgap he₀ he hε hepsilon
    mesh cap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨E, hE, hFourier⟩ := eventually_paired_block_of_retained_modes
    (P + 14) K b trim width hwidth (θ := 3 / 5) (by norm_num) (by norm_num) hD.le
  have hC : 0 ≤ (1 / Real.log 2 + 2) ^ 12 * E := by positivity
  obtain ⟨C, hCpos, hReturn⟩ := eventually_paired_smooth_of_projected_orders P K
    hb ha hwidth hgapA (K := 1) (theta := 3 / 5) zero_lt_one (by norm_num) (by norm_num) hC
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hReturn, hModes, hFourier, eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ),
    eventually_active_chart_logScale_ge_two hb ha hwidth hgapA] with
    N hReturnN hModeN hFourierN hlog hN hPlateau
  intro Q ρ
  let S := Q.filter (fun q => ρ q ≠ 0)
  have hArt (q : ℕ) (hq : q ∈ S) := by
    obtain ⟨hqQ, hne⟩ := mem_filter.mp hq
    exact activeModuli_geometry e h epsilon mesh N cap hN he₀ he hepsilon
      (mem_filter.mpr ⟨rankTwoModuli_subset e h epsilon mesh N cap hqQ,hne⟩)
  have hCap (q : ℕ) (hq : q ∈ S) : (q : ℝ) ≤ (N : ℝ)^(3/5 : ℝ) :=
    (hArt q hq).2.2.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [thirdPrefixTheta]))
  have hQ : S ⊆ Ioc 0 ⌊(N : ℝ)^(3/5 : ℝ)⌋₊ :=
    fun q hq => mem_Ioc.mpr ⟨(hArt q hq).1, Nat.le_floor (hCap q hq)⟩
  calc
    _ ≤ C * (N : ℝ) / Real.log N ^ P := by
      apply hReturnN Q ρ
      · intro q hq hne
        have hqS : q ∈ S := mem_filter.mpr ⟨hq,hne⟩
        exact ⟨(hArt q hqS).1, by simpa only [one_mul] using hCap q hqS⟩
      · intro q hq hne
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          (hArt q (mem_filter.mpr ⟨hq,hne⟩)).2.2.2.1
      · dsimp only
        intro j _ order
        apply projected_order_of_paired_blocks (P + 2) K b trim width N j order _ Q (fun q => (ρ q : ℂ)) hE hlog
        intro pair hpair
        by_cases hOcc : ∃ p, blockPairWeight K b trim width N j order pair p ≠ 0
        · obtain ⟨p, hp⟩ := hOcc
          have hchart : chartWeight b trim width N j p ≠ 0 := by
            intro hz
            apply hp
            simp only [blockPairWeight, hz, Complex.ofReal_zero, zero_mul]
          have hh := hFourierN j (hPlateau j p hchart).2 order pair S (fun q => (ρ q : ℂ)) hQ
            (fun q hq => (hArt q hq).2.2.2.1) (by
              intro xi hxi
              rw [show S = Q.filter (fun q => ρ q ≠ 0) from rfl, signedError_filter_active]
              exact hModeN j order pair hpair ⟨p,hp⟩ xi hxi)
          rw [show S = Q.filter (fun q => ρ q ≠ 0) from rfl, signedError_filter_active] at hh
          exact hh
        · rw [blockPairMass_eq_zero_of_unoccupied K b trim width N j order pair hOcc]
          simp only [finiteProductSignedError, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, norm_zero]
          positivity
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog (Nat.le_ceil A)

