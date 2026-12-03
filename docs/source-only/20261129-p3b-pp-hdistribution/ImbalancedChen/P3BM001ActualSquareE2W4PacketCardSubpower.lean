import ImbalancedChen.P3BM001ActualSquareE2W4PacketMass
import ImbalancedChen.P3BM001ResidueSubpower
import Mathlib.Data.Nat.Factorization.Root

/-! F041: pay the actual cardinal of the coprime packet index set in
the full-cusp return. Split each prime exponent modulo one fixed r,
then count the root and the remainder divisor of |a|^r. The
already accepted ordinary divisor subpower estimate supplies the
uniform constant; no external analytic theorem is added. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

set_option maxHeartbeats 900000 in
theorem f041ActualCoprimePacketIndices_subpower
    {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
        (H : ℝ) (p : F041W4Block) (Y Z : ℝ) (negative : Bool),
        1 ≤ a.scale → a.residue ≠ 0 →
        (a.residue.natAbs:ℝ) ≤ a.scale^M → 2*Y ≤ a.scale^M →
        ((f041CoprimePacketIndices a
          (f041SignedDyadicBetaCarrier a k S i y H p Y Z negative)).card:ℝ) ≤
          K*a.scale^ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2*M/ε)
  have hrp : 0 < (r:ℝ) := (div_pos (by linarith) hε).trans hr
  have hrn : 0 < r := by exact_mod_cast hrp
  let δ := ε/(2*M*(r:ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨K,hK,hdivisor⟩ := divisor_pow_subpower 1 hδ
  refine ⟨K,hK,?_⟩
  intro a k S i y H p Y Z negative hx ha hAc hYc
  let x := a.scale
  let A := a.residue.natAbs
  let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative
  let E := f041CoprimePacketIndices a T
  have hA : A ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let V := x^(M/(r:ℝ))
  let g (n : ℕ) := (Nat.floorRoot r n, n/(Nat.floorRoot r n)^r)
  have hinfo (n : ℕ) (hn : n ∈ E) :
      0<n ∧ (n:ℝ) ≤ x^M ∧ n.primeFactors ⊆ A.primeFactors := by
    obtain ⟨hcarrier,hsmooth⟩ := mem_filter.mp hn
    obtain ⟨q,hq,hd⟩ := mem_biUnion.mp hcarrier
    have hqInfo := (mem_filter.mp hq).2
    have hn0 := Nat.pos_of_mem_divisors hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hq0 := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hqInfo.1)
    have hle : (n:ℝ) ≤ (q.1.natAbs:ℝ) := by
      exact_mod_cast Nat.le_of_dvd hq0 hdiv
    exact ⟨hn0,hle.trans (hqInfo.2.2.2.1.le.trans hYc),hsmooth⟩
  have hroot (n : ℕ) (_hn : n ∈ E) :
      (Nat.floorRoot r n)^r ∣ n := Nat.floorRoot_pow_dvd
  have hmap : Set.MapsTo g (↑E : Set ℕ)
      (↑(Ioc 0 ⌊V⌋₊ ×ˢ (A^r).divisors) : Set (ℕ×ℕ)) := by
    intro n hn
    have hn' : n ∈ E := hn
    obtain ⟨hn0,hncap,hsmooth⟩ := hinfo n hn'
    let u := Nat.floorRoot r n
    let v := n/u^r
    have hu0 : u ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hrn.ne',hn0.ne'⟩
    have hudvd : u^r ∣ n := hroot n hn'
    have hpow : u^r ≤ n := Nat.le_of_dvd hn0 hudvd
    have hv0 : v ≠ 0 := (Nat.div_pos hpow (pow_pos (Nat.pos_of_ne_zero hu0) _)).ne'
    have hu : (u:ℝ) ≤ V := by
      have hpow' : (u:ℝ)^r ≤ x^M := (by exact_mod_cast hpow : (u:ℝ)^r ≤ (n:ℝ)).trans hncap
      have hrootbound : (u:ℝ) ≤ (x^M)^((r:ℝ)⁻¹) := by
        apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _) hrp).mpr
        simpa only [Real.rpow_natCast] using hpow'
      rw [← Real.rpow_mul hx0.le, ← div_eq_mul_inv] at hrootbound
      exact hrootbound
    have hvdvd : v ∣ A^r := by
      apply (Nat.factorization_le_iff_dvd hv0 (pow_ne_zero _ hA)).mp
      intro q
      have hfac : v.factorization q = n.factorization q % r := by
        change (n/u^r).factorization q = _
        rw [Nat.factorization_div hudvd,Nat.factorization_pow]
        change n.factorization q - (r * u.factorization q) = _
        have huq : u.factorization q = n.factorization q / r := by
          rw [show u = Nat.floorRoot r n from rfl,Nat.factorization_floorRoot]
          rfl
        rw [huq]
        have hh := Nat.mod_add_div (n.factorization q) r
        omega
      rw [hfac,Nat.factorization_pow]
      change n.factorization q % r ≤ r * A.factorization q
      by_cases hq : q ∈ n.primeFactors
      · have hqA : q ∈ A.primeFactors := hsmooth hq
        have hqpos : 0 < A.factorization q := by
          apply Nat.pos_of_ne_zero
          simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hqA
        exact (Nat.mod_lt _ hrn).le.trans (by
          simpa only [mul_one] using Nat.mul_le_mul_left r (show 1 ≤ A.factorization q from hqpos))
      · have hq0 : n.factorization q = 0 := by
          simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hq
        simp [hq0]
    exact mem_product.mpr
      ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hu0,Nat.le_floor hu⟩,
       Nat.mem_divisors.mpr ⟨hvdvd,pow_ne_zero _ hA⟩⟩
  have hinj : Set.InjOn g (↑E : Set ℕ) := by
    intro n hn m hm heq
    have hn' : n ∈ E := hn
    have hm' : m ∈ E := hm
    have h := congrArg (fun v : ℕ×ℕ => v.2*v.1^r) heq
    change n/(Nat.floorRoot r n)^r*(Nat.floorRoot r n)^r =
      m/(Nat.floorRoot r m)^r*(Nat.floorRoot r m)^r at h
    simpa only [Nat.div_mul_cancel (hroot n hn'),Nat.div_mul_cancel (hroot m hm')] using h
  have hcard := card_le_card_of_injOn g hmap hinj
  rw [card_product,Nat.card_Ioc,Nat.sub_zero] at hcard
  have hApos : 0 < A := Nat.pos_of_ne_zero hA
  have hV0 : 0 ≤ V := Real.rpow_nonneg hx0.le _
  have hdiv := hdivisor (A^r) (pow_pos hApos _)
  rw [pow_one,Nat.cast_pow] at hdiv
  have hAc' : (A:ℝ) ≤ x^M := hAc
  have hpay : ((A:ℝ)^r)^δ ≤ x^(ε/2) := by
    calc
      _ ≤ ((x^M)^r)^δ := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hAc' _) hδ.le
      _ = x^(ε/2) := by
        rw [← Real.rpow_natCast_mul (Real.rpow_nonneg hx0.le _),← Real.rpow_mul hx0.le]
        congr 1
        dsimp [δ]
        field_simp [(show 0 < M from zero_lt_one.trans_le hM).ne',hrp.ne']
  have hVexp : M/(r:ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hrp).mpr
    have h := (div_lt_iff₀ hε).mp hr
    linarith
  have hVpay : V ≤ x^(ε/2) :=
    Real.rpow_le_rpow_of_exponent_le hx hVexp
  have hdivpay : (((A^r).divisors.card : ℕ):ℝ) ≤ K*x^(ε/2) :=
    hdiv.trans (mul_le_mul_of_nonneg_left hpay hK.le)
  change (E.card:ℝ) ≤ K*x^ε
  calc
    _ ≤ (⌊V⌋₊:ℝ)*((A^r).divisors.card:ℝ) := by exact_mod_cast hcard
    _ ≤ x^(ε/2)*(K*x^(ε/2)) :=
      mul_le_mul ((Nat.floor_le hV0).trans hVpay) hdivpay (Nat.cast_nonneg _)
        (Real.rpow_nonneg hx0.le _)
    _ = _ := by
      rw [show x^(ε/2)*(K*x^(ε/2)) = K*(x^(ε/2)*x^(ε/2)) by ring,
        ← Real.rpow_add hx0]
      congr 2
      ring

end
end ImbalancedChen.Part3.M001
