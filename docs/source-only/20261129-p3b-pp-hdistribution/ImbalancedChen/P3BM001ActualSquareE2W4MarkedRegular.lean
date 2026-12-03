import ImbalancedChen.P3BM001ActualSquareE2W4SignedPacketNormalization
import ImbalancedChen.P3BM001ActualSquareE2W4RegularContinuousSubpower

/-! F041, ana:regular-norm and ana:spectral-polynomial.
Apply the cited ABL comparison and the cited regular large sieve to
the original signed, marked cusp-one row at a fixed actual level.
The measure is the common regular spectral measure of those two inputs
(Maass, holomorphic, continuous direct sum), not an assertion of an
arbitrary family being the complete spectrum. The classical inputs and
Bessel estimates remain explicit; no external theorem is proved here. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open RegularPositiveMeasureExhaustion20261102
open RegularCumulativeShellPayment20261102
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (norm_e)
open ActualPoissonNormalizedFSourceOnly (spectralScale)
open CommonIntervalFourier
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

set_option maxHeartbeats 1500000 in
theorem f041ActualMarkedRegular_fixed_level_of_ABL_LS
    {α : Type*} [MeasurableSpace α]
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z X : ℝ) (j ν z : ℕ)
    (negativeU negativeM : Bool) (l : D4 → ℤ)
    (ha : a.residue ≠ 0) (hY : 0 < Y) (hZ : 0 < Z) (hν : 0 < ν) (hz : 0 < z)
    (μ : Measure α) (height : α → ℝ) (hheight : Measurable height)
    (Rone : α → ℤ → ℂ) (Rinf : α → ℕ → ℂ) (Hspec : α → ℂ)
    (Ctest KABL KN KM δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4)
    (hCt : 0 ≤ Ctest) (hKABL : 0 ≤ KABL) (hKN : 0 ≤ KN) (hKM : 0 ≤ KM) :
    let A : ℝ := a.residue.natAbs
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let L := Y/(ν:ℝ)
    let Lc := (⌈L⌉₊:ℝ)-1/2
    let Pc := P-1/2
    let Y₀ := spectralScale A P Y Z C
    let M := a.residue.natAbs*ν
    let sgn : ℤ := (if negativeM then -1 else 1)*a.residue.sign*(if negativeU then -1 else 1)
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let Ez := (f041CoprimePacketFibre a T ν).filter (fun q => q.2=z)
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let mark (q : F041BetaKey) := if negativeM then -(a.residue*q.1) else a.residue*q.1
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let w (n : ℕ) := star (phase ((l 1:ℝ)/64*((n:ℝ)/P)))
    let Nrow (v : α) := ∑ q ∈ Ez,
      β q * phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z)) *
        phase (-(mark q:ℝ)/(q.2:ℝ)) * Rone v (mark q)
    let Mrow (v : α) := ∑ n ∈ I, w n * Rinf v n
    let mass := ∑ q ∈ Ez, ‖β q‖^2
    ν ∈ f041CoprimePacketIndices a T →
    AEStronglyMeasurable (fun v => Hspec v*Nrow v*conj (Mrow v)) μ →
    (∀ V : ℝ, 1 ≤ V → MemLp Nrow 2 (μ.restrict (spectralCut height V))) →
    (∀ V : ℝ, 1 ≤ V → MemLp Mrow 2 (μ.restrict (spectralCut height V))) →
    -- ABL, at the same positive direct-sum measure and the same height cut.
    (∀ V : ℝ, 1 ≤ V → ∀ J : Finset ℕ, ∀ b : ℕ → ℂ,
      M.Coprime z →
      (∀ n ∈ J, 0 < n ∧ n.Coprime M ∧ L ≤ (n:ℝ) ∧ (n:ℝ) < 2*L) →
      (∫ v in spectralCut height V, ‖∑ n ∈ J,
        b n * phase (-((sgn*(M:ℤ)*(n:ℤ):ℤ):ℝ)/(z:ℝ)) *
          Rone v (sgn*(M:ℤ)*(n:ℤ))‖^2 ∂μ) ≤
      KABL*(M:ℝ)^((7:ℝ)/32) *
        (∫ v in spectralCut height V, ‖∑ n ∈ J,
          b n * phase (-((sgn*(n:ℤ):ℤ):ℝ)/(z:ℝ)) *
            Rone v (sgn*(n:ℤ))‖^2 ∂μ)) →
    -- Drappeau Prop 4.7 / Pascadi Lemma H, with the literal endpoints.
    (∀ V : ℝ, 1 ≤ V → ∀ J : Finset ℕ, ∀ b : ℕ → ℂ,
      1/2 ≤ Lc → (∀ n ∈ J, (n:ℝ) ∈ Set.Ioc Lc (2*Lc)) →
      (∫ v in spectralCut height V, ‖∑ n ∈ J, b n*Rone v (sgn*(n:ℤ))‖^2 ∂μ) ≤
        ((z:ℝ)*Lc*V)^δ*((V^2+Lc/(z:ℝ))*(KN*∑ n ∈ J, ‖b n‖^2))) →
    (∀ V : ℝ, 1 ≤ V → ∀ J : Finset ℕ, ∀ b : ℕ → ℂ,
      1/2 ≤ Pc → (∀ n ∈ J, (n:ℝ) ∈ Set.Ioc Pc (2*Pc)) →
      (∫ v in spectralCut height V, ‖∑ n ∈ J, b n*Rinf v n‖^2 ∂μ) ≤
        ((z:ℝ)*Pc*V)^δ*((V^2+Pc/(z:ℝ))*(KM*∑ n ∈ J, ‖b n‖^2))) →
    (∀ v ∈ spectralCut height (regularBase Y₀),
      ‖Hspec v‖ ≤ Ctest*(1+|Real.log Y₀|)/(1+Y₀)) →
    (∀ v, regularBase Y₀ ≤ |height v| →
      ‖Hspec v‖ ≤ Ctest*(1/(|height v|^2*Real.sqrt |height v|)+Y₀/|height v|^3)) →
    Integrable (fun v => Hspec v*Nrow v*conj (Mrow v)) μ ∧
      (∫ v, ‖Hspec v*Nrow v*conj (Mrow v)‖ ∂μ) ≤
        1540*Ctest*(regularBase Y₀)^δ*(1+|Real.log Y₀|)/(1+Y₀)*
          Real.sqrt (((1+Y₀^2+L/(z:ℝ))*
            (((z:ℝ)*L)^δ*(4*KABL*KN)*(A*(ν:ℝ))^((7:ℝ)/32)*mass))*
            ((1+Y₀^2+P/(z:ℝ))*(((z:ℝ)*P)^δ*KM*P))) := by
  intro A D C P L Lc Pc Y₀ M sgn T Ez β mark I w Nrow Mrow mass hνmem hF hN hM hABL hLSN hLSM hlow hdecay
  have hz0 : 0 < (z:ℝ) := Nat.cast_pos.mpr hz
  have hν0 : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hL : 0 < L := div_pos hY hν0
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hY₀ : 0 < Y₀ := by
    have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
    dsimp [Y₀,spectralScale,C]
    positivity
  have hLc : (1:ℝ)/2 ≤ Lc := by
    have hc : (1:ℝ) ≤ (⌈L⌉₊:ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hL
    dsimp [Lc]
    linarith
  have hLc0 : 0 < Lc := by linarith
  have hPc : (1:ℝ)/2 ≤ Pc := by dsimp [Pc]; linarith
  have hPc0 : 0 < Pc := by linarith
  have hPcP : Pc ≤ P := by dsimp [Pc]; linarith
  have hmass0 : 0 ≤ mass := sum_nonneg (fun _ _ => sq_nonneg _)
  have hMpow : (M:ℝ)^((7:ℝ)/32) = (A*(ν:ℝ))^((7:ℝ)/32) := by simp [M,A,Nat.cast_mul]
  let idx (q : F041BetaKey) := q.1.natAbs/ν
  let amp (q : F041BetaKey) := β q *
    phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z))
  let J := Ez.image idx
  let b (n : ℕ) := ∑ q ∈ Ez.filter (fun q => idx q=n), amp q
  let bred (n : ℕ) := b n * phase (-((sgn*(n:ℤ):ℤ):ℝ)/(z:ℝ))
  have hmember (q : F041BetaKey) (hq : q ∈ Ez) : q ∈ f041CoprimePacketFibre a T ν :=
    (mem_filter.mp hq).1
  have hlev (q : F041BetaKey) (hq : q ∈ Ez) : q.2=z := (mem_filter.mp hq).2
  have hinfo (q : F041BetaKey) (hq : q ∈ Ez) :
      0 < idx q ∧ mark q = sgn*(M:ℤ)*(idx q:ℤ) ∧
        (idx q).Coprime M ∧ M.Coprime z := by
    have he := hmember q hq
    have hdiv := (mem_filter.mp he).2.1
    have habs : (q.1/(ν:ℤ)).natAbs = idx q := by
      simpa only [idx,Int.natAbs_natCast] using
        Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hdiv)
    obtain ⟨_,hn,_,hs,hm,hc,hz',_⟩ :=
      f041ActualBeta_signedPacketNormalization a k S i y p₁ t₀ H p Y Z
        negativeU negativeM l ha ν q hνmem he
    dsimp only at hn hs hm hc hz'
    rw [habs] at hn hm hc
    rw [hlev q hq] at hz'
    exact ⟨hn,hm.trans (by rw [hs]),hc,hz'⟩
  have hAbs (q : F041BetaKey) (hq : q ∈ Ez) : q.1.natAbs = ν*idx q := by
    dsimp only [idx]
    rw [Nat.mul_comm,Nat.div_mul_cancel (mem_filter.mp (hmember q hq)).2.1]
  have hsupport (q : F041BetaKey) (hq : q ∈ Ez) :
      L ≤ (idx q:ℝ) ∧ (idx q:ℝ) < 2*L := by
    have hq' := (mem_filter.mp (mem_filter.mp (hmember q hq)).1).2
    have hlo := hq'.2.2.1
    have hhi := hq'.2.2.2.1
    rw [hAbs q hq,Nat.cast_mul] at hlo hhi
    dsimp only [L]
    constructor
    · exact (div_le_iff₀ hν0).mpr (by linarith)
    · rw [show 2*(Y/(ν:ℝ)) = (2*Y)/(ν:ℝ) by ring]
      exact (lt_div_iff₀ hν0).mpr (by linarith)
  have hinj : Set.InjOn idx (↑Ez : Set F041BetaKey) := by
    intro q hq r hr hqr
    have hq' : q ∈ Ez := hq
    have hr' : r ∈ Ez := hr
    have habs : q.1.natAbs = r.1.natAbs := by rw [hAbs q hq',hAbs r hr',hqr]
    have hs (q : F041BetaKey) (hq : q ∈ Ez) :
        q.1.sign = if negativeU then -1 else 1 := by
      have hsg := (mem_filter.mp (mem_filter.mp (hmember q hq)).1).2.2.1
      cases negativeU with
      | false => exact Int.sign_eq_one_of_pos (by simpa using hsg)
      | true => exact Int.sign_eq_neg_one_of_neg (by simpa using hsg)
    apply Prod.ext
    · calc
        q.1 = q.1.sign*(q.1.natAbs:ℤ) := (Int.sign_mul_natAbs q.1).symm
        _ = r.1.sign*(r.1.natAbs:ℤ) := by rw [hs q hq',hs r hr',habs]
        _ = r.1 := Int.sign_mul_natAbs r.1
    · exact (hlev q hq').trans (hlev r hr').symm
  have hb (q : F041BetaKey) (hq : q ∈ Ez) : b (idx q)=amp q := by
    dsimp only [b]
    have hqf : q ∈ Ez.filter (fun r => idx r=idx q) := mem_filter.mpr ⟨hq,rfl⟩
    apply sum_eq_single_of_mem q hqf
    intro r hr hne
    exact False.elim (hne (hinj (mem_filter.mp hr).1 hq (mem_filter.mp hr).2))
  have hmass : (∑ n ∈ J, ‖bred n‖^2) = mass := by
    dsimp only [J,mass]
    rw [sum_image hinj]
    apply sum_congr rfl
    intro q hq
    rw [show bred (idx q)=amp q*phase (-((sgn*(idx q:ℤ):ℤ):ℝ)/(z:ℝ)) by
      dsimp only [bred]; rw [hb q hq]]
    simp only [amp,norm_mul,norm_e,mul_one]
  have hrow (v : α) :
      Nrow v = ∑ n ∈ J, b n*phase (-((sgn*(M:ℤ)*(n:ℤ):ℤ):ℝ)/(z:ℝ))*
        Rone v (sgn*(M:ℤ)*(n:ℤ)) := by
    dsimp only [J,Nrow]
    rw [sum_image hinj]
    apply sum_congr rfl
    intro q hq
    rw [hb q hq,← (hinfo q hq).2.1,← hlev q hq]
  have hN' (V : ℝ) (hV : 1 ≤ V) :
      (∫ v in spectralCut height V, ‖Nrow v‖^2 ∂μ) ≤
        V^δ*((V^2+L/(z:ℝ))*(((z:ℝ)*L)^δ*(4*KABL*KN)*(A*(ν:ℝ))^((7:ℝ)/32)*mass)) := by
    by_cases hEmpty : Ez.Nonempty
    · obtain ⟨q,hq⟩ := hEmpty
      have hcop := (hinfo q hq).2.2.2
      have hnSupp (n : ℕ) (hn : n ∈ J) :
          0<n ∧ n.Coprime M ∧ L ≤ (n:ℝ) ∧ (n:ℝ)<2*L := by
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
        exact ⟨(hinfo r hr).1,(hinfo r hr).2.2.1,hsupport r hr⟩
      have hHalf : (1:ℝ)/2 ≤ L := by
        have h := hsupport q hq
        have hn : (1:ℝ) ≤ (idx q:ℝ) := by exact_mod_cast (hinfo q hq).1
        linarith only [h.2,hn]
      have hLcCap : Lc ≤ 2*L := by
        have h := Nat.ceil_lt_add_one hL.le
        dsimp only [Lc]
        linarith
      have hClassical (n : ℕ) (hn : n ∈ J) : (n:ℝ) ∈ Set.Ioc Lc (2*Lc) := by
        have hh := hnSupp n hn
        have hceil : ⌈L⌉₊ ≤ n := Nat.ceil_le.mpr hh.2.2.1
        have hlo : (⌈L⌉₊:ℝ) ≤ (n:ℝ) := by exact_mod_cast hceil
        have hupper : (n:ℝ) < 2*(⌈L⌉₊:ℝ) :=
          hh.2.2.2.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil L) (by norm_num))
        have hupperN : n < 2*⌈L⌉₊ := by exact_mod_cast hupper
        have hupperR : (n:ℝ)+1 ≤ 2*(⌈L⌉₊:ℝ) := by
          exact_mod_cast (show n+1 ≤ 2*⌈L⌉₊ by omega)
        dsimp only [Lc]
        exact ⟨by linarith,by linarith⟩
      have hRed := hLSN V hV J bred hLc hClassical
      rw [hmass] at hRed
      have hAbl := hABL V hV J b hcop hnSupp
      simp_rw [← hrow] at hAbl
      change _ ≤ KABL*(M:ℝ)^((7:ℝ)/32) *
        (∫ v in spectralCut height V, ‖∑ n ∈ J, bred n*Rone v (sgn*(n:ℤ))‖^2 ∂μ) at hAbl
      have hV0 : 0 ≤ V := zero_le_one.trans hV
      have hbase : ((z:ℝ)*Lc*V)^δ ≤ 2*((z:ℝ)*L*V)^δ := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLcCap hz0.le) hV0
        have hbnd : (z:ℝ)*Lc*V ≤ 2*((z:ℝ)*L*V) := by linarith only [hh]
        calc
          _ ≤ (2*((z:ℝ)*L*V))^δ := Real.rpow_le_rpow (by positivity) hbnd hδ
          _ = (2:ℝ)^δ*((z:ℝ)*L*V)^δ := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) (hδ'.trans (by norm_num)))
            (Real.rpow_nonneg (by positivity) _)
      have hshape : V^2+Lc/(z:ℝ) ≤ 2*(V^2+L/(z:ℝ)) := by
        have hh := div_le_div_of_nonneg_right hLcCap hz0.le
        rw [mul_div_assoc] at hh
        linarith [sq_nonneg V]
      calc
        _ ≤ KABL*(M:ℝ)^((7:ℝ)/32) *
          (∫ v in spectralCut height V, ‖∑ n ∈ J,bred n*Rone v (sgn*(n:ℤ))‖^2 ∂μ) := hAbl
        _ ≤ KABL*(M:ℝ)^((7:ℝ)/32) *
          (((z:ℝ)*Lc*V)^δ*((V^2+Lc/(z:ℝ))*(KN*mass))) :=
          mul_le_mul_of_nonneg_left hRed (mul_nonneg hKABL (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ ≤ KABL*(M:ℝ)^((7:ℝ)/32) *
          ((2*((z:ℝ)*L*V)^δ)*((2*(V^2+L/(z:ℝ)))*(KN*mass))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hbase (mul_le_mul_of_nonneg_right hshape (mul_nonneg hKN hmass0))
              (mul_nonneg (by positivity) (mul_nonneg hKN hmass0)) (by positivity))
            (mul_nonneg hKABL (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = _ := by
          rw [hMpow,Real.mul_rpow (mul_nonneg hz0.le hL.le) hV0]
          ring
    · have hzempty : Ez = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
      have hzrow : ∀ v, Nrow v = 0 := fun v => by simp only [Nrow,hzempty,sum_empty]
      simp_rw [hzrow,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
      have hzMass : mass = 0 := by simp only [mass,hzempty,sum_empty]
      rw [hzMass]
      simp
  have hIsupp (n : ℕ) (hn : n ∈ I) : (n:ℝ) ∈ Set.Ioc Pc (2*Pc) := by
    have hn' : n ∈ Ico (2^j) (min (2^(j+1)) (f041CommonPoissonCutoff D C X+1)) := hn
    have hlo : (2^j:ℕ) ≤ n := (mem_Ico.mp hn').1
    have hhi : n < (2^(j+1):ℕ) := ((mem_Ico.mp hn').2.trans_le (min_le_left _ _))
    have hloR : P ≤ (n:ℝ) := by
      dsimp only [P]
      exact_mod_cast hlo
    have hhiR : (n:ℝ)+1 ≤ 2*P := by
      have hh : n+1 ≤ 2*(2^j:ℕ) := by rw [pow_succ,mul_comm] at hhi; omega
      dsimp only [P]
      exact_mod_cast hh
    dsimp only [Pc]
    exact ⟨by linarith,by linarith⟩
  have hmM : (∑ n ∈ I, ‖w n‖^2) ≤ P := by
    have hc : I.card ≤ 2^j := by
      dsimp only [I]
      unfold commonBlock
      rw [Nat.card_Ico]
      have hh : min (2^(j+1)) (f041CommonPoissonCutoff D C X+1) ≤ 2^(j+1) := min_le_left _ _
      rw [pow_succ] at hh
      omega
    calc
      _ = (I.card:ℝ) := by simp [w,norm_e]
      _ ≤ P := by change (I.card:ℝ) ≤ (2:ℝ)^j; exact_mod_cast hc
  have hM' (V : ℝ) (hV : 1 ≤ V) :
      (∫ v in spectralCut height V, ‖Mrow v‖^2 ∂μ) ≤
        V^δ*((V^2+P/(z:ℝ))*(((z:ℝ)*P)^δ*KM*P)) := by
    have hV0 : 0 ≤ V := zero_le_one.trans hV
    calc
      _ ≤ ((z:ℝ)*Pc*V)^δ*((V^2+Pc/(z:ℝ))*(KM*∑ n ∈ I, ‖w n‖^2)) :=
        hLSM V hV I w hPc hIsupp
      _ ≤ ((z:ℝ)*P*V)^δ*((V^2+P/(z:ℝ))*(KM*P)) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPcP hz0.le) hV0) hδ)
          (mul_le_mul (add_le_add_right (div_le_div_of_nonneg_right hPcP hz0.le) _)
            (mul_le_mul_of_nonneg_left hmM hKM) (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow (mul_nonneg hz0.le hP.le) hV0]; ring
  exact regular_R1_integrable_subpower μ height Hspec Nrow Mrow hheight hF hδ hδ' hCt hY₀
    (div_nonneg hL.le hz0.le) (div_nonneg hP.le hz0.le)
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hz0.le hL.le) _)
      (mul_nonneg (mul_nonneg (by norm_num) hKABL) hKN))
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) hmass0)
    (by positivity) hN hM hN' hM' hlow hdecay

end
end ImbalancedChen.Part3.M001
