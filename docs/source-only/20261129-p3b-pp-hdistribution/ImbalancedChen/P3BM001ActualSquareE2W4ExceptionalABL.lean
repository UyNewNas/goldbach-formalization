import ImbalancedChen.P3BM001ActualSquareE2W4ExceptionalReturn
import ImbalancedChen.P3BM001ActualSquareE2W4SignedPacketNormalization

/-! F041: discharge the fixed-level premise of the exceptional return
from the two separate classical inputs. The ABL comparison is specialized
to Q=z,s=1, K_d=1 and a single coprime packet, with spectral weights
unchanged. The reduced Pascadi estimate is at its original positive
threshold. Both are external inputs on a compatible full spectral family;
this module proves their arithmetic applicability and manuscript assembly.
-/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open ExceptionalWeightGeometry ExceptionalWeightExtension
open CommonIntervalFourier ActualIntervalGeometricSumSourceOnly SpectralReturn25
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (norm_e)
open scoped BigOperators ComplexConjugate
local notation "θ" => ((7 : ℝ)/32)
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

set_option maxHeartbeats 1000000 in
theorem f041ActualExceptional_packet_return_of_ABL_A
    {ι : Type*} [Fintype ι]
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z X : ℝ) (j ν : ℕ)
    (negativeU negativeM : Bool) (l : D4 → ℤ)
    (ha : a.residue ≠ 0) (hY : 0 < Y) (hZ : 1 ≤ Z) (hν : 0 < ν)
    (level : ι → ℕ) (lambda : ι → ℝ)
    (hlevel : ∀ v, (level v:ℝ) ∈ Set.Icc Z (2*Z))
    (hlam : ∀ v, (975:ℝ)/4096 ≤ lambda v ∧ lambda v < 1/4)
    (Rone : ι → ℤ → ℂ) (Rinf : ι → ℕ → ℂ) (Hspec : ι → ℂ)
    (Ctest KABL KA KM : ℝ) (hCt : 0 ≤ Ctest)
    (hKABL : 0 ≤ KABL) (hKA : 0 ≤ KA) (hKM : 0 ≤ KM) :
    let A : ℝ := a.residue.natAbs
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let L := Y/(ν:ℝ)
    let Lc := (⌈L⌉₊ : ℝ)-1/2
    let Y₀ := spectralScale A P Y Z C
    let T₀ := A*P*Y/C^2
    let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
    let X₀ := 1+Z/L
    let M := a.residue.natAbs*ν
    let sgn : ℤ := (if negativeM then -1 else 1)*a.residue.sign*(if negativeU then -1 else 1)
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let E := f041CoprimePacketFibre a T ν
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let mark (q : F041BetaKey) := if negativeM then -(a.residue*q.1) else a.residue*q.1
    let J := f041CommonPoissonCutoff D C X
    let ω := -(l 1:ℝ)/(64*P)
    let Nrow (v : ι) := ∑ q ∈ E.filter (fun q => q.2=level v),
      β q * phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z)) *
        phase (-(mark q:ℝ)/(q.2:ℝ)) * Rone v (mark q)
    let Mrow (v : ι) := ∑ m ∈ commonBlock J j, phaseAt ω m * Rinf v m
    let Bsq := ∑ q ∈ E, ‖β q‖^2
    let testFee := Ctest*(1+|Real.log Y₀|)/(1+Y₀)
    ν ∈ f041CoprimePacketIndices a T →
    (∀ v, ‖Hspec v‖ ≤ testFee*(1+1/Y₀)^(tau (lambda v))) →
    -- ABL Lemmas 3.1, 3.2 and (3.3), specialized to a single packet
    -- on the compatible full level family, with the exceptional weights.
    (∀ z ∈ (univ : Finset ι).image level, ∀ I : Finset ℕ, ∀ b : ℕ → ℂ,
      M.Coprime z →
      (∀ n ∈ I, 0 < n ∧ n.Coprime M ∧ L ≤ (n:ℝ) ∧ (n:ℝ) < 2*L) →
      (∑ v ∈ univ.filter (fun v => level v=z), X₀^(tau (lambda v)) *
        ‖∑ n ∈ I, b n * phase (-((sgn*(M:ℤ)*(n:ℤ):ℤ):ℝ)/(z:ℝ)) *
          Rone v (sgn*(M:ℤ)*(n:ℤ))‖^2) ≤
      KABL*(M:ℝ)^θ *
        (∑ v ∈ univ.filter (fun v => level v=z), X₀^(tau (lambda v)) *
          ‖∑ n ∈ I, b n * phase (-((sgn*(n:ℤ):ℤ):ℝ)/(z:ℝ)) *
            Rone v (sgn*(n:ℤ))‖^2)) →
    -- Pascadi Theorem A, endpoint-corrected classical interval, with
    -- the threshold max(1,z/Lc); its subpower constant is explicit.
    (∀ z ∈ (univ : Finset ι).image level, ∀ I : Finset ℕ, ∀ b : ℕ → ℂ,
      1/2 ≤ Lc →
      (∀ n ∈ I, (n:ℝ) ∈ Set.Ioc Lc (2*Lc)) →
      (∑ v ∈ univ.filter (fun v => level v=z),
        (max 1 ((z:ℝ)/Lc))^(tau (lambda v)) *
          ‖∑ n ∈ I, b n * Rone v (sgn*(n:ℤ))‖^2) ≤
        KA*(1+Lc/(z:ℝ))*(∑ n ∈ I, ‖b n‖^2)) →
    (∀ (lower : Bool) (ρ : ℝ),
      levelEnergy (fullBlock j) ρ (threshold (classicalMScale j) (classicalLevelScale Z lower))
        (fun v => tau (lambda v)) Rinf level (classicalLevelScale Z lower) ≤ KM*P*(P+Z)) →
    ‖((C*Real.sqrt Z:ℝ):ℂ)*(∑ v, Hspec v*Nrow v*conj (Mrow v))‖^2 ≤
      256*Ctest^2*(6*KABL*KA)*KM*(1+|Real.log Y₀|)^2*(2+Real.log (period j))^2*
        P₀*(ordinary24 A Y P Z T₀ θ ν+
          (C^2*Z)^θ*(Y+Z)^(1-θ)*(P+Z)^(1-2*θ))*Bsq := by
  intro A D C P L Lc Y₀ T₀ P₀ X₀ M sgn T E β mark J ω Nrow Mrow Bsq testFee hνmem hH hABL hA hFull
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hνp : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hL : 0 < L := div_pos hY hνp
  have hLc : (1:ℝ)/2 ≤ Lc := by
    have hc : (1:ℝ) ≤ (⌈L⌉₊:ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hL
    dsimp [Lc]
    linarith
  have hLcp : 0 < Lc := by linarith
  have hM : (M:ℝ)^θ = (A*(ν:ℝ))^θ := by simp [M,A,Nat.cast_mul]
  have hFixed (z : ℕ) (hz : z ∈ (univ : Finset ι).image level) :
      (∑ v ∈ univ.filter (fun v => level v=z), X₀^(tau (lambda v))*‖Nrow v‖^2) ≤
        (6*KABL*KA)*(A*(ν:ℝ))^θ*(1+L/Z)*
          (∑ q ∈ E.filter (fun q => q.2=z), ‖β q‖^2) := by
    let Ez := E.filter (fun q => q.2=z)
    let idx (q : F041BetaKey) := q.1.natAbs / ν
    let amp (q : F041BetaKey) := β q *
      phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z))
    let I := Ez.image idx
    let b (n : ℕ) := ∑ q ∈ Ez.filter (fun q => idx q=n), amp q
    let bred (n : ℕ) := b n * phase (-((sgn*(n:ℤ):ℤ):ℝ)/(z:ℝ))
    have hzZ : Z ≤ (z:ℝ) := by
      obtain ⟨v,_,hv⟩ := mem_image.mp hz
      rw [← hv]
      exact (hlevel v).1
    have hz0 : 0 < (z:ℝ) := hZp.trans_le hzZ
    have hmember (q : F041BetaKey) (hq : q ∈ Ez) : q ∈ E := (mem_filter.mp hq).1
    have hlev (q : F041BetaKey) (hq : q ∈ Ez) : q.2=z := (mem_filter.mp hq).2
    have hinfo (q : F041BetaKey) (hq : q ∈ Ez) :
        0 < idx q ∧ mark q = sgn*(M:ℤ)*(idx q:ℤ) ∧
          (idx q).Coprime M ∧ M.Coprime z := by
      have he := hmember q hq
      have hdiv := (mem_filter.mp he).2.1
      have habs : (q.1/(ν:ℤ)).natAbs = idx q := by
        simpa only [idx, Int.natAbs_natCast] using
          Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hdiv)
      obtain ⟨_, hn, _, hs, hm, hc, hz' ,_⟩ :=
        f041ActualBeta_signedPacketNormalization a k S i y p₁ t₀ H p Y Z
          negativeU negativeM l ha ν q hνmem he
      dsimp only at hn hs hm hc hz'
      rw [habs] at hn hm hc
      rw [hlev q hq] at hz'
      refine ⟨hn, ?_,hc,hz'⟩
      exact hm.trans (by rw [hs])
    have hAbs (q : F041BetaKey) (hq : q ∈ Ez) :
        q.1.natAbs = ν*idx q := by
      dsimp only [idx]
      rw [Nat.mul_comm, Nat.div_mul_cancel (mem_filter.mp (hmember q hq)).2.1]
    have hsupport (q : F041BetaKey) (hq : q ∈ Ez) :
        L ≤ (idx q:ℝ) ∧ (idx q:ℝ) < 2*L := by
      have hq' := (mem_filter.mp (mem_filter.mp (hmember q hq)).1).2
      have hlo := hq'.2.2.1
      have hhi := hq'.2.2.2.1
      rw [hAbs q hq,Nat.cast_mul] at hlo hhi
      dsimp only [L]
      constructor
      · exact (div_le_iff₀ hνp).mpr (by linarith)
      · rw [show 2*(Y/(ν:ℝ)) = (2*Y)/(ν:ℝ) by ring]
        exact (lt_div_iff₀ hνp).mpr (by linarith)
    have hinj : Set.InjOn idx (↑Ez : Set F041BetaKey) := by
      intro q hq r hr hqr
      have hq' : q ∈ Ez := hq
      have hr' : r ∈ Ez := hr
      have habs : q.1.natAbs = r.1.natAbs := by rw [hAbs q hq', hAbs r hr',hqr]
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
      have hqf : q ∈ Ez.filter (fun r => idx r = idx q) := mem_filter.mpr ⟨hq,rfl⟩
      apply sum_eq_single_of_mem q hqf
      intro r hr hne
      exact False.elim (hne (hinj (mem_filter.mp hr).1 hq (mem_filter.mp hr).2))
    have hmass : (∑ n ∈ I, ‖bred n‖^2) = ∑ q ∈ Ez, ‖β q‖^2 := by
      dsimp only [I]
      rw [sum_image hinj]
      apply sum_congr rfl
      intro q hq
      rw [show bred (idx q)=amp q*phase (-((sgn*(idx q:ℤ):ℤ):ℝ)/(z:ℝ)) by
        dsimp only [bred]; rw [hb q hq]]
      simp only [amp,norm_mul,norm_e,mul_one]
    have hrow (v : ι) (hv : level v=z) :
        Nrow v = ∑ n ∈ I, b n*phase (-((sgn*(M:ℤ)*(n:ℤ):ℤ):ℝ)/(z:ℝ))*
          Rone v (sgn*(M:ℤ)*(n:ℤ)) := by
      dsimp only [I,Nrow]
      rw [hv,sum_image hinj]
      apply sum_congr rfl
      intro q hq
      rw [hb q hq, ← (hinfo q hq).2.1, ← hlev q hq]
    by_cases hEmpty : Ez.Nonempty
    · obtain ⟨q,hq⟩ := hEmpty
      have hcop := (hinfo q hq).2.2.2
      have hnSupp (n : ℕ) (hn : n ∈ I) :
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
      have hClassical (n : ℕ) (hn : n ∈ I) : (n:ℝ) ∈ Set.Ioc Lc (2*Lc) := by
        have hh := hnSupp n hn
        have hceil : ⌈L⌉₊ ≤ n := Nat.ceil_le.mpr hh.2.2.1
        have hlo : (⌈L⌉₊:ℝ) ≤ (n:ℝ) := by exact_mod_cast hceil
        have hupper : (n:ℝ) < 2*(⌈L⌉₊:ℝ) :=
          hh.2.2.2.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil L) (by norm_num))
        have hupperN : n < 2*⌈L⌉₊ := by exact_mod_cast hupper
        have hupperR : (n:ℝ)+1 ≤ 2*(⌈L⌉₊:ℝ) := by
          exact_mod_cast (show n+1 ≤ 2*⌈L⌉₊ by omega)
        dsimp only [Lc]
        exact ⟨by linarith, by linarith⟩
      let Wc := max 1 ((z:ℝ)/Lc)
      have hWc : 1 ≤ Wc := le_max_left _ _
      have hWc0 : 0 ≤ Wc := zero_le_one.trans hWc
      have hXcmp : X₀ ≤ 3*Wc := by
        have hratio : Z/L ≤ 2*((z:ℝ)/Lc) := by
          have h := mul_le_mul hLcCap hzZ hZp.le (by positivity : 0 ≤ 2*L)
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ hL hLcp).mpr
          linarith only [h]
        dsimp only [X₀]
        have h := le_max_right (1:ℝ) ((z:ℝ)/Lc)
        change (z:ℝ)/Lc ≤ Wc at h
        linarith
      have hWeight (v : ι) : X₀^(tau (lambda v)) ≤ 3*Wc^(tau (lambda v)) := by
        have ht := tau_nonneg (lambda v)
        have ht1 : tau (lambda v) ≤ 1 := (tau_le_seven_thirtyseconds (hlam v).1).trans (by norm_num)
        calc
          _ ≤ (3*Wc)^(tau (lambda v)) := Real.rpow_le_rpow (by dsimp [X₀]; positivity) hXcmp ht
          _ = (3:ℝ)^(tau (lambda v))*Wc^(tau (lambda v)) := Real.mul_rpow (by norm_num) hWc0
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) ht1) (Real.rpow_nonneg hWc0 _)
      have hA' := hA z hz I bred hLc hClassical
      have hratio : 1+Lc/(z:ℝ) ≤ 2*(1+L/Z) := by
        have h1 := div_le_div_of_nonneg_right hLcCap hz0.le
        have h2 := div_le_div_of_nonneg_left hL.le hZp hzZ
        rw [mul_div_assoc] at h1
        linarith
      have hReduced :
          (∑ v ∈ univ.filter (fun v => level v=z),
            X₀^(tau (lambda v))*‖∑ n ∈ I, bred n*Rone v (sgn*(n:ℤ))‖^2) ≤
            6*KA*(1+L/Z)*(∑ q ∈ Ez, ‖β q‖^2) := by
        calc
          _ ≤ ∑ v ∈ univ.filter (fun v => level v=z),
              (3*Wc^(tau (lambda v)))*‖∑ n ∈ I, bred n*Rone v (sgn*(n:ℤ))‖^2 :=
            sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hWeight v) (sq_nonneg _))
          _ = 3*(∑ v ∈ univ.filter (fun v => level v=z),
              Wc^(tau (lambda v))*‖∑ n ∈ I, bred n*Rone v (sgn*(n:ℤ))‖^2) := by
            rw [mul_sum]; apply sum_congr rfl; intro v _; ring
          _ ≤ 3*(KA*(1+Lc/(z:ℝ))*(∑ n ∈ I, ‖bred n‖^2)) :=
            mul_le_mul_of_nonneg_left hA' (by norm_num)
          _ ≤ _ := by
            rw [hmass]
            have hm : 0 ≤ ∑ q ∈ Ez, ‖β q‖^2 := sum_nonneg fun _ _ => sq_nonneg _
            calc
              _ ≤ 3*(KA*(2*(1+L/Z))*(∑ q ∈ Ez, ‖β q‖^2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hratio hKA) hm) (by norm_num)
              _ = _ := by ring
      calc
        _ = ∑ v ∈ univ.filter (fun v => level v=z), X₀^(tau (lambda v)) *
          ‖∑ n ∈ I, b n*phase (-((sgn*(M:ℤ)*(n:ℤ):ℤ):ℝ)/(z:ℝ))*
            Rone v (sgn*(M:ℤ)*(n:ℤ))‖^2 := by
          apply sum_congr rfl
          intro v hv
          rw [hrow v (mem_filter.mp hv).2]
        _ ≤ KABL*(M:ℝ)^θ*(∑ v ∈ univ.filter (fun v => level v=z),
            X₀^(tau (lambda v))*‖∑ n ∈ I, bred n*Rone v (sgn*(n:ℤ))‖^2) :=
          hABL z hz I b hcop hnSupp
        _ ≤ KABL*(M:ℝ)^θ*(6*KA*(1+L/Z)*(∑ q ∈ Ez, ‖β q‖^2)) :=
          mul_le_mul_of_nonneg_left hReduced (mul_nonneg hKABL (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = _ := by rw [hM]; ring
    · have hzempty : Ez = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
      have hzero (v : ι) (hv : v ∈ univ.filter (fun v => level v=z)) : Nrow v = 0 := by
        dsimp only [Nrow]
        rw [(mem_filter.mp hv).2,show E.filter (fun q => q.2=z) = ∅ from hzempty]
        simp
      have hsum : (∑ v ∈ univ.filter (fun v => level v=z), X₀^(tau (lambda v))*‖Nrow v‖^2)=0 := by
        apply sum_eq_zero
        intro v hv
        rw [hzero v hv]
        simp
      rw [hsum]
      change 0 ≤ (6*KABL*KA)*(A*(ν:ℝ))^θ*(1+L/Z)*(∑ q ∈ Ez, ‖β q‖^2)
      rw [hzempty]
      simp
  exact f041ActualExceptional_packet_return a k S i y p₁ t₀ H p Y Z X j ν
    negativeU negativeM l ha hY hZ hν level lambda hlevel hlam Rone Rinf Hspec
    Ctest (6*KABL*KA) KM hCt (by positivity) hKM hH hFixed hFull

end
end ImbalancedChen.Part3.M001
