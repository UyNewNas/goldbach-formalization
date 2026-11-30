import ImbalancedChen.P1OriginalFifthCorrelatedRawBoxGates

namespace ImbalancedChen.P5HistoricalZeroGateIntegerBridge
open P1OriginalPrefixRowDecodeSoundness P1OriginalFifthCorrelatedRawBoxGates
open scoped BigOperators

private def gateConstantUnits (g : Gate) : ℤ :=
  match g with
  | .half => 32
  | _ => 0

private def gateCoefficientUnits (I : Finset (Fin 5)) (g : Gate) (i : Fin 5) : ℤ :=
  match g with
  | .half => 0
  | .full j => (if i < j then 64 else 0) + (if i = j then 128 else 0)
  | .selected j => (if i ∈ I then 64 else 0) +
      (if i < j ∧ i ∉ I then 64 else 0) + (if i = j then 128 else 0)

private def gapConstantUnits (p : Bool × Gate) : ℤ :=
  (if p.1 then 57 else 32) - gateConstantUnits p.2

private def gapCoefficientUnits (I : Finset (Fin 5)) (p : Bool × Gate) (i : Fin 5) : ℤ :=
  (if i ∈ I then (if p.1 then -96 else 32) else 0) - gateCoefficientUnits I p.2 i

private theorem gap_constant_units (I : Finset (Fin 5)) (p : Bool × Gate) :
    ((tentPlane I p.1).sub (gateAffine I p.2)).constant =
      (gapConstantUnits p : ℚ) / 64 := by
  obtain ⟨side, g⟩ := p
  cases side <;> cases g <;>
    norm_num [gapConstantUnits, gateConstantUnits, tentPlane, gateAffine, halfGate,
      fullGate, selectedGate, constantAffine, indicatorAffine, Affine5.add, Affine5.sub]

private theorem gap_coefficient_units (I : Finset (Fin 5)) (p : Bool × Gate) (i : Fin 5) :
    ((tentPlane I p.1).sub (gateAffine I p.2)).coefficient i =
      (gapCoefficientUnits I p i : ℚ) / 64 := by
  obtain ⟨side, g⟩ := p
  cases side <;> cases g <;>
    simp [gapCoefficientUnits, gateCoefficientUnits, tentPlane, gateAffine, halfGate,
      fullGate, selectedGate, constantAffine, indicatorAffine, Affine5.add, Affine5.sub] <;>
    (try split_ifs) <;> norm_num

private def gapTermUnits (raw : FifthWireRow) (p : Bool × Gate) (i : Fin 5) : ℤ :=
  let c := gapCoefficientUnits (maskSlots 5 raw.mask.toNat) p i
  c * (if 0 ≤ c then raw.lo i else raw.lo i + 1)

private def gapUnits (raw : FifthWireRow) (p : Bool × Gate) : ℤ :=
  gapConstantUnits p * raw.grid + ∑ i : Fin 5, gapTermUnits raw p i

/-- Positive grid clears the exact denominator of the original correlated gap. -/
private theorem gapValue_eq_units (raw : FifthWireRow) (hg : 0 < raw.grid) (p : Bool × Gate) :
    gapValue raw p = (gapUnits raw p : ℚ) / (64 * (raw.grid : ℚ)) := by
  let I := maskSlots 5 raw.mask.toNat
  let a := (tentPlane I p.1).sub (gateAffine I p.2)
  have hgQ : (0 : ℚ) < (raw.grid : ℚ) := by exact_mod_cast hg
  have hconstant : a.constant = (gapConstantUnits p : ℚ) / 64 := gap_constant_units I p
  have hterm (i : Fin 5) :
      (if 0 ≤ a.coefficient i then a.coefficient i * raw.lower i else a.coefficient i * raw.upper i) =
        (gapTermUnits raw p i : ℚ) / (64 * (raw.grid : ℚ)) := by
    let c := gapCoefficientUnits I p i
    have hc : a.coefficient i = (c : ℚ) / 64 := gap_coefficient_units I p i
    have hscale : 0 ≤ a.coefficient i ↔ 0 ≤ c := by
      rw [hc, le_div_iff₀ (by norm_num : (0 : ℚ) < 64), zero_mul]
      exact_mod_cast Iff.rfl
    change (if 0 ≤ a.coefficient i then a.coefficient i * raw.lower i else a.coefficient i * raw.upper i) =
      ((c * (if 0 ≤ c then raw.lo i else raw.lo i + 1) : ℤ) : ℚ) / (64 * (raw.grid : ℚ))
    by_cases hs : 0 ≤ c
    · rw [if_pos (hscale.mpr hs), if_pos hs, hc]
      simp only [FifthWireRow.lower, Int.cast_mul]
      field_simp [ne_of_gt hgQ]
    · rw [if_neg (fun h => hs (hscale.mp h)), if_neg hs, hc]
      simp only [FifthWireRow.upper, Int.cast_mul, Int.cast_add, Int.cast_one]
      field_simp [ne_of_gt hgQ]
  change a.lower raw.lower raw.upper = _
  calc
    a.lower raw.lower raw.upper = (gapConstantUnits p : ℚ) / 64 +
        ((∑ i : Fin 5, gapTermUnits raw p i : ℤ) : ℚ) / (64 * (raw.grid : ℚ)) := by
      rw [Affine5.lower, hconstant]
      congr 1
      simp_rw [hterm]
      simp only [div_eq_mul_inv, Int.cast_sum, Finset.sum_mul]
    _ = (gapUnits raw p : ℚ) / (64 * (raw.grid : ℚ)) := by
      simp only [gapUnits, Int.cast_add, Int.cast_mul]
      field_simp [ne_of_gt hgQ]

def integerZeroGateRows (raw : FifthWireRow) : Prop :=
  0 < raw.grid ∧ 0 ≤ raw.mask ∧
    ∀ p ∈ gateRows (maskSlots 5 raw.mask.toNat), 0 < gapUnits raw p

instance (raw : FifthWireRow) : Decidable (integerZeroGateRows raw) := by
  unfold integerZeroGateRows
  infer_instance

theorem integerZeroGateRows_iff (raw : FifthWireRow) :
    integerZeroGateRows raw ↔ correlatedRawBoxGateCheck 0 raw = true := by
  letI : Decidable (correlatedRawBoxRows 0 raw) := by
    unfold correlatedRawBoxRows
    infer_instance
  rw [correlatedRawBoxGateCheck, decide_eq_true_eq]
  unfold integerZeroGateRows correlatedRawBoxRows
  simp only [mul_zero]
  apply and_congr_right
  intro hg
  apply and_congr_right
  intro _
  have hgQ : (0 : ℚ) < (raw.grid : ℚ) := by exact_mod_cast hg
  have hd : (0 : ℚ) < 64 * (raw.grid : ℚ) := by positivity
  suffices ∀ p : Bool × Gate, (0 < gapUnits raw p) ↔ (0 : ℚ) < gapValue raw p by
    exact forall_congr' (fun p => imp_congr_right (fun _ => this p))
  intro p
  rw [gapValue_eq_units raw hg p, lt_div_iff₀ hd, zero_mul]
  exact_mod_cast Iff.rfl

end ImbalancedChen.P5HistoricalZeroGateIntegerBridge
