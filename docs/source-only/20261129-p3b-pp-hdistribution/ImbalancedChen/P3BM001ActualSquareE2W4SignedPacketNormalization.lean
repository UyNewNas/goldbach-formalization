import ImbalancedChen.P3BM001ActualSquareE2W4PacketMass
import ImbalancedChen.Part3ActualPoissonNormalizedFScalar
import ImbalancedChen.Part3NativePeriod64Reconstruction
import Batteries.Tactic.OpenPrivate

/-! The signed ABL arithmetic for the actual F041 coprime fibres. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Finset
open ActualPoissonNormalizedFSourceOnly (signed_cusp_phase_cancel)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (e_add)
open private f041PacketKey_reconstruct from ImbalancedChen.P3BM001ActualSquareE2W4PacketMass

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem packet_phase_eq_native (x : ℝ) :
    Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) = phase x := by
  unfold P3Period64NativeReconstructionSourceOnly.e
  congr 1
  push_cast
  ring

/-- For the literal signed beta fibre, the coprime ABL argument is positive
and coprime to both the quotient index and the level. Multiplying the B15
row coefficient by the ABL phase gives the B6 coefficient at the period-64
scales, with unit correction `e((1 - η) n / z)` for the signed index. -/
theorem f041ActualBeta_signedPacketNormalization
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU negativeM : Bool)
    (l : D4 → ℤ) (ha : a.residue ≠ 0) (ν : ℕ) (q : F041BetaKey) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let r : F041BetaKey := (q.1 / (ν : ℤ), q.2)
    let n := r.1.natAbs
    let M := a.residue.natAbs * ν
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let η := h.sign
    let θ := (l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
      (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    ν ∈ f041CoprimePacketIndices a T → q ∈ f041CoprimePacketFibre a T ν →
      0 < M ∧ 0 < n ∧ (η = 1 ∨ η = -1) ∧
      η = (if negativeM then -1 else 1) * a.residue.sign * (if negativeU then -1 else 1) ∧
      h = η * (M : ℤ) * (n : ℤ) ∧
      n.Coprime M ∧ M.Coprime q.2 ∧
      (β q * phase θ * phase (-(h : ℝ) / (q.2 : ℝ))) *
          phase ((η : ℝ) * (n : ℝ) * ((M : ℝ) - 1) / (q.2 : ℝ)) =
        phase ((1 - (η : ℝ)) * (n : ℝ) / (q.2 : ℝ)) *
          f041ActualCoprimePacketBeta a k S i y p₁ t₀ H p T ν
            (16 * Y) (16 * Z) (l 2) (l 3) r := by
  intro T r n M h η θ β hν hq
  obtain ⟨hqT, hνdiv, hqcop⟩ := mem_filter.mp hq
  obtain ⟨_, hq0, hqSign, _, hYhi, _, hZhi, hAz⟩ := mem_filter.mp hqT
  have hνne : ν ≠ 0 := by
    intro hzero
    exact Int.natAbs_ne_zero.mpr hq0 (by simpa [hzero] using hνdiv)
  have hν0 := Nat.pos_of_ne_zero hνne
  have hAne := Int.natAbs_ne_zero.mpr ha
  have hνpow : ν ∣ a.residue.natAbs ^ ν :=
    (Nat.dvd_pow_self_iff hνne hAne).mpr (mem_filter.mp hν).2
  have hr : ((ν : ℤ) * r.1, r.2) = q := f041PacketKey_reconstruct hq
  have hnA : n.Coprime a.residue.natAbs := by
    change (q.1 / (ν : ℤ)).natAbs.Coprime a.residue.natAbs
    rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr hνdiv)]
    simpa only [Int.natAbs_natCast] using hqcop
  have hnu : q.1.natAbs = ν * n := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, n] using
      congrArg (fun w : F041BetaKey => w.1.natAbs) hr.symm
  have hn0 : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    exact Int.natAbs_ne_zero.mpr hq0 (by simp [hnu, hn])
  have hM0 : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero hAne) hν0
  have hnM : n.Coprime M :=
    hnA.mul_right (Nat.Coprime.of_dvd_right hνpow (hnA.pow_right ν))
  have hMz : M.Coprime q.2 :=
    hAz.mul_left (Nat.Coprime.of_dvd_left hνpow (hAz.pow_left ν))
  have hAbs : h.natAbs = M * n := by
    have hAbsU : h.natAbs = a.residue.natAbs * q.1.natAbs := by
      cases negativeM <;> simp [h, Int.natAbs_mul]
    rw [hAbsU, hnu]
    exact (Nat.mul_assoc a.residue.natAbs ν n).symm
  have hsigned : h = η * (M : ℤ) * (n : ℤ) := by
    calc
      h = η * (h.natAbs : ℤ) := (Int.sign_mul_natAbs h).symm
      _ = η * (M : ℤ) * (n : ℤ) := by rw [hAbs, Nat.cast_mul, mul_assoc]
  have hh0 : h ≠ 0 := by
    apply Int.natAbs_pos.mp
    rw [hAbs]
    exact Nat.mul_pos hM0 hn0
  have hη : η = 1 ∨ η = -1 := by
    rcases lt_or_gt_of_ne hh0 with hn | hp
    · exact Or.inr (Int.sign_eq_neg_one_of_neg hn)
    · exact Or.inl (Int.sign_eq_one_of_pos hp)
  have huSign : q.1.sign = (if negativeU then -1 else 1) := by
    cases negativeU with
    | false => exact Int.sign_eq_one_of_pos (by simpa using hqSign)
    | true => exact Int.sign_eq_neg_one_of_neg (by simpa using hqSign)
  have hRowSign :
      η = (if negativeM then -1 else 1) * a.residue.sign * (if negativeU then -1 else 1) := by
    cases negativeM <;> cases negativeU <;> simp [η, h, huSign]
  refine ⟨hM0, hn0, hη, hRowSign, hsigned, hnM, hMz, ?_⟩
  have hhReal : (h : ℝ) = (η : ℝ) * (M : ℝ) * (n : ℝ) := by
    exact_mod_cast hsigned
  have hphase : -(h : ℝ) / (q.2 : ℝ) +
      (η : ℝ) * (n : ℝ) * ((M : ℝ) - 1) / (q.2 : ℝ) =
        -(η : ℝ) * (n : ℝ) / (q.2 : ℝ) := by
    rw [hhReal]
    simpa only [one_mul, mul_one, neg_mul] using
      signed_cusp_phase_cancel (η : ℝ) (M : ℝ) 1 (n : ℝ) (q.2 : ℝ)
  have hsplit : phase ((1 - (η : ℝ)) * (n : ℝ) / (q.2 : ℝ)) *
      phase (-(n : ℝ) / (q.2 : ℝ)) = phase (-(η : ℝ) * (n : ℝ) / (q.2 : ℝ)) := by
    rw [← e_add]
    congr 1
    ring
  have hY : Y ≠ 0 := ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) q.1.natAbs])
  have hZ : Z ≠ 0 := ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) q.2])
  have hθ : (l 2 : ℝ) * (ν : ℝ) * (n : ℝ) / (4 * (16 * Y)) +
      (l 3 : ℝ) * (q.2 : ℝ) / (4 * (16 * Z)) = θ := by
    change _ = (l 2 : ℝ) / 64 * ((q.1.natAbs : ℝ) / Y) +
      (l 3 : ℝ) / 64 * ((q.2 : ℝ) / Z)
    rw [hnu, Nat.cast_mul]
    field_simp [hY, hZ] <;> ring
  have hgate : ((ν : ℤ) * r.1, r.2) ∈ T ∧ r.1.natAbs.Coprime a.residue.natAbs :=
    ⟨by simpa only [hr] using hqT, hnA⟩
  have hpacket : f041ActualCoprimePacketBeta a k S i y p₁ t₀ H p T ν
      (16 * Y) (16 * Z) (l 2) (l 3) r = β q * phase θ * phase (-(n : ℝ) / (q.2 : ℝ)) := by
    unfold f041ActualCoprimePacketBeta
    rw [if_pos hgate, packet_phase_eq_native, packet_phase_eq_native, hr]
    change β q * phase _ * phase (-(n : ℝ) / (q.2 : ℝ)) = _
    rw [hθ]
  rw [mul_assoc (β q * phase θ), ← e_add, hphase, hpacket, ← hsplit]
  ring

end
end ImbalancedChen.Part3.M001
