import ImbalancedChen.P1HistoricalFifthFiniteFallbackCoverage
import ImbalancedChen.P4AActualOwnCubeCapPayment
import ImbalancedChen.P4AAll22OriginalKLedger

/-! The original finite-bank approximation error, combined with the
already accepted actual arithmetic own-cube residual payment.
Only the actual compact cap-rounding component is charged here. -/
namespace ImbalancedChen.P4AFallbackJointFiniteCover
noncomputable section
open scoped Classical BigOperators Topology
open Set Filter VariableEnvelope
open P4AFallbackCanonicalBanks P4AFallbackCompactEndpointCover
open P4AFallbackOriginalCompactTrims

open P5OriginalAboveMuThirdLowerPhysicalCoefficient (secondMask thirdMask)
open P4AOriginalFiniteFallbackBank (read read_some_iff)

theorem closed_coordinate_bounds {k : ℕ} (m : ℕ) (j : Label k m) (t : Point k)
    (ht : t∈closedBox m j) (i : Fin k) :
    (lo m j i : ℝ)≤ t i ∧ t i≤(hi m j i : ℝ) ∧
      (hi m j i : ℝ)-(lo m j i : ℝ)=logPrimeMeshStep 0 (19/96) m := by
  refine ⟨ht.1 i,ht.2 i,?_⟩
  unfold lo hi
  have h1 := congrFun (cast_qLogPrimeMeshLo 0 (19/96) m j) i
  have h2 := congrFun (cast_qLogPrimeMeshHi 0 (19/96) m j) i
  norm_num only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at h1 h2
  rw [h1,h2]
  rw [logPrimeMeshHi_eq_lo_add_step]
  ring

theorem second_closed_error (m : ℕ) (j : Label 2 m) (t : Point 2) (ht : t∈closedBox m j) :
    0<v (t 1)-(level2 m j : ℝ) ∧
      v (t 1)-(level2 m j : ℝ)≤3*logPrimeMeshStep 0 (19/96) m+width m := by
  obtain ⟨hl,hu,hw⟩ := closed_coordinate_bounds m j t ht 1
  have he := rationalInterval_v_error hl hu
  rw [hw] at he
  have hup := qVLo_le_v hl hu
  have hb : (0 : ℝ)<buffer m := by exact_mod_cast buffer_pos m
  have hstep : 0≤logPrimeMeshStep 0 (19/96) m := (logPrimeMeshStep_pos (by norm_num) m).le
  unfold level2 P4AOriginalBufferedFallbackCaps.table2
  push_cast
  have hbcast : (buffer m : ℝ) = width m := rfl
  change v (t 1)-(qVLo (lo m j 1) (hi m j 1) : ℝ)≤_ at he
  change (qVLo (lo m j 1) (hi m j 1) : ℝ)≤v (t 1) at hup
  change 0<v (t 1)-((qVLo (lo m j 1) (hi m j 1) : ℝ)-(buffer m : ℝ)) ∧
    v (t 1)-((qVLo (lo m j 1) (hi m j 1) : ℝ)-(buffer m : ℝ))≤_
  constructor <;> linarith

theorem third_closed_error (m : ℕ) (j : Label 3 m) (t : Point 3) (ht : t∈closedBox m j) :
    0<v (t 1+t 2)-(level3 m j : ℝ) ∧
      v (t 1+t 2)-(level3 m j : ℝ)≤3*logPrimeMeshStep 0 (19/96) m+width m := by
  obtain ⟨hl1,hu1,hw1⟩ := closed_coordinate_bounds m j t ht 1
  obtain ⟨hl2,hu2,hw2⟩ := closed_coordinate_bounds m j t ht 2
  have hl : ((lo m j 1+lo m j 2 : ℚ) : ℝ) ≤ t 1+t 2 := by
    push_cast
    exact add_le_add hl1 hl2
  have hu : t 1+t 2 ≤ ((hi m j 1+hi m j 2 : ℚ) : ℝ) := by
    push_cast
    exact add_le_add hu1 hu2
  have he := rationalInterval_v_error hl hu
  push_cast at he
  have hup := qVLo_le_v hl hu
  have hb : (0 : ℝ)<buffer m := by exact_mod_cast buffer_pos m
  have hbcast : (buffer m : ℝ) = width m := rfl
  unfold level3 P4AOriginalBufferedFallbackCaps.table3
  push_cast
  change 0<v (t 1+t 2)-((qVLo (lo m j 1+lo m j 2) (hi m j 1+hi m j 2) : ℝ)-(buffer m : ℝ)) ∧
    v (t 1+t 2)-((qVLo (lo m j 1+lo m j 2) (hi m j 1+hi m j 2) : ℝ)-(buffer m : ℝ))≤_
  constructor <;> linarith

theorem exists_endpoint_accuracy (eta : ℝ) (heta : 0<eta) :
    ∃ m0 : ℕ,∀ m : ℕ,m0 ≤ m → 3*logPrimeMeshStep 0 (19/96) m+width m<eta := by
  have h : Tendsto (fun m : ℕ => 3*logPrimeMeshStep 0 (19/96) m+width m) atTop (𝓝 0) := by
    simpa using ((tendsto_logPrimeMeshStep 0 (19/96)).const_mul (3 : ℝ)).add width_tendsto
  exact eventually_atTop.mp (h.eventually (gt_mem_nhds heta))


end
end ImbalancedChen.P4AFallbackJointFiniteCover

namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackPayment
noncomputable section
open scoped Classical BigOperators Topology
open Set Filter VariableEnvelope
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
open P4AFallbackCanonicalBanks
open P4AFallbackCompactEndpointCover (width)
open P4AFallbackOriginalCompactTrims
open P4AFallbackJointFiniteCover
open P1HistoricalFifthFiniteFallbackPolicy
open P4AActualOwnCubeCapPayment
open P4AOriginalFiniteFallbackBank (read_on_cell)

private theorem second_in_box (t : Point 2)
    (ht : SecondRegion (t 0) (t 1)) :
    t ∈ logPrimeBox (fun _ => 0) (fun _ => (19/96:ℝ)) := by
  have hx := ht.1
  have htop := ht.2.1
  have hlo := ht.2.2.1
  have hy := ht.2.2.2
  rw [v_eq_C hx.le] at hlo
  dsimp only [mu,rho,C] at hx htop hlo
  apply mem_logPrimeBox.mpr
  intro i
  fin_cases i
  · change 0 ≤ t 0 ∧ t 0 < (19/96:ℝ)
    constructor <;> linarith
  · change 0 ≤ t 1 ∧ t 1 < (19/96:ℝ)
    constructor <;> linarith

private theorem third_in_box (t : Point 3)
    (ht : ThirdRegion (t 0) (t 1) (t 2)) :
    t ∈ logPrimeBox (fun _ => 0) (fun _ => (19/96:ℝ)) := by
  obtain ⟨hx,htop,hz,hzy,_,hsum,_,_,_,_⟩ := ht
  dsimp only [mu,rho] at hx htop
  apply mem_logPrimeBox.mpr
  intro i
  fin_cases i
  · change 0 ≤ t 0 ∧ t 0 < (19/96:ℝ)
    constructor <;> linarith
  · change 0 ≤ t 1 ∧ t 1 < (19/96:ℝ)
    constructor <;> linarith
  · change 0 ≤ t 2 ∧ t 2 < (19/96:ℝ)
    constructor <;> linarith

/-- One mesh simultaneously realizes the actual original finite table
values on both compact regions, with an arbitrarily small level loss.
No owner and no cap approximation is supplied by the caller. -/
theorem exists_actual_joint_read_accuracy
    (K2 : Set (Point 2)) (K3 : Set (Point 3))
    (hK2 : IsCompact K2) (hK3 : IsCompact K3)
    (h2 : ∀ t ∈ K2, SecondRegion (t 0) (t 1))
    (h3 : ∀ t ∈ K3, ThirdRegion (t 0) (t 1) (t 2) ∧
      5*(t 1+t 2)<18*t 2)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ m : ℕ, 2 ≤ m ∧
      (∀ N : ℝ, ∀ pre : List ℕ, point N 2 pre ∈ K2 →
        ∃ c : ℚ, secondRead m N pre = some c ∧
          (1/2:ℝ)<c ∧ (c:ℝ)<299/500 ∧
          0 < v (point N 2 pre 1)-(c:ℝ) ∧
          v (point N 2 pre 1)-(c:ℝ)<eta) ∧
      (∀ N : ℝ, ∀ pre : List ℕ, point N 3 pre ∈ K3 →
        ∃ c : ℚ, thirdRead m N pre = some c ∧
          (1/2:ℝ)<c ∧ (c:ℝ)<299/500 ∧
          0 < v (point N 3 pre 1+point N 3 pre 2)-(c:ℝ) ∧
          v (point N 3 pre 1+point N 3 pre 2)-(c:ℝ)<eta) := by
  obtain ⟨m0,hm0,hcov⟩ := exists_joint_strict_compact_cover K2 K3 hK2 hK3 h2 h3
  obtain ⟨m1,hm1⟩ := exists_endpoint_accuracy eta heta
  let m := max m0 m1
  have hc := hcov m (le_max_left _ _)
  have he := hm1 m (le_max_right _ _)
  refine ⟨m,hm0.trans (le_max_left _ _),?_,?_⟩
  · intro N pre hp
    let t := point N 2 pre
    obtain ⟨j,hj⟩ := exists_logPrimeMeshCell 0 (19/96) m (second_in_box t (h2 t hp))
    have hr : secondRead m N pre = some (level2 m j) :=
      (read_on_cell hj).trans (hc.1 t hp j hj)
    have hl := secondRead_license hr
    have herror := second_closed_error m j t (meshCell_subset_closedBox m j hj)
    exact ⟨level2 m j,hr,hl.2.1,hl.2.2.1,herror.1,herror.2.trans_lt he⟩
  · intro N pre hp
    let t := point N 3 pre
    obtain ⟨j,hj⟩ := exists_logPrimeMeshCell 0 (19/96) m (third_in_box t (h3 t hp).1)
    have hr : thirdRead m N pre = some (level3 m j) :=
      (read_on_cell hj).trans (hc.2 t hp j hj)
    have hl := thirdRead_license hr
    have herror := third_closed_error m j t (meshCell_subset_closedBox m j hj)
    exact ⟨level3 m j,hr,hl.2.1,hl.2.2.1,herror.1,herror.2.trans_lt he⟩

def history (p : Fin 3 → ℕ) : List ℕ := [p 2,p 1,p 0]

/-- Charge the original actual target-deleted prime tuples, never the
cardinality or volume of a surrogate mesh bank. -/
def secondTuples (K : Set (Point 2)) (a : ℝ) (N : ℕ) :=
  (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => (19/96:ℝ))).filter
    (fun p => point (N:ℝ) 2 (history p) ∈ K)

def thirdTuples (K : Set (Point 3)) (a : ℝ) (N : ℕ) :=
  (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => (19/96:ℝ))).filter
    (fun p => point (N:ℝ) 3 (history p) ∈ K)

def secondDefect (K : Set (Point 2)) (a : ℝ) (m N cap : ℕ) :=
  capDefect 2 N cap (secondTuples K a N)
    (fun p => ((secondRead m (N:ℝ) (history p)).getD 0 : ℚ))
    (fun p => v (point (N:ℝ) 2 (history p) 1))

def thirdDefect (K : Set (Point 3)) (a : ℝ) (m N cap : ℕ) :=
  capDefect 2 N cap (thirdTuples K a N)
    (fun p => ((thirdRead m (N:ℝ) (history p)).getD 0 : ℚ))
    (fun p => v (point (N:ℝ) 3 (history p) 1+point (N:ℝ) 3 (history p) 2))

/-- The SAME canonical finite bank pays both actual weighted normalized
rank-three residual cap defects on the two strict compact regions.
The mesh is fixed before the target, and every read in these sums is
proved to be present. The missing-region and full-policy comparison
are separate obligations, not hidden in this compact payment. -/
theorem exists_joint_actual_compact_cap_payment
    (K2 : Set (Point 2)) (K3 : Set (Point 3))
    (hK2 : IsCompact K2) (hK3 : IsCompact K3)
    (h2 : ∀ t ∈ K2, SecondRegion (t 0) (t 1))
    (h3 : ∀ t ∈ K3, ThirdRegion (t 0) (t 1) (t 2) ∧
      5*(t 1+t 2)<18*t 2)
    (a eta : ℝ) (ha : 0 < a) (harho : a < 19/96) (heta : 0 < eta) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → Even N → ∀ cap : ℕ,
        (N:ℝ)^(19/96:ℝ) ≤ (cap:ℝ) →
        secondDefect K2 a m N cap + thirdDefect K3 a m N cap < eta := by
  obtain ⟨delta,hd,N0,hN0,hpay⟩ := exists_weighted_cap_payment
    2 a (19/96) 0 (299/500) (eta/2) ha harho (by norm_num) (half_pos heta)
  obtain ⟨m,hm,hread2,hread3⟩ := exists_actual_joint_read_accuracy K2 K3
    hK2 hK3 h2 h3 delta hd
  refine ⟨m,N0,hm,hN0,?_⟩
  intro N hN hEven cap hcap
  have hsecond : secondDefect K2 a m N cap < eta/2 := by
    unfold secondDefect
    apply hpay N hN hEven cap hcap (secondTuples K2 a N)
      (Finset.filter_subset _ _)
    intro p hp
    have hK := (Finset.mem_filter.mp hp).2
    obtain ⟨c,hr,hl,hu,hpos,hgap⟩ := hread2 (N:ℝ) (history p) hK
    simp only [hr,Option.getD_some]
    have hv := (v_le_cap (point (N:ℝ) 2 (history p) 1)).trans
      (by norm_num [VariableEnvelope.cap] : VariableEnvelope.cap ≤ (299/500:ℝ))
    refine ⟨⟨by linarith,hu.le⟩,⟨by linarith,hv⟩,?_⟩
    rw [abs_of_nonpos (by linarith : (c:ℝ)-v (point (N:ℝ) 2 (history p) 1) ≤ 0)]
    linarith
  have hthird : thirdDefect K3 a m N cap < eta/2 := by
    unfold thirdDefect
    apply hpay N hN hEven cap hcap (thirdTuples K3 a N)
      (Finset.filter_subset _ _)
    intro p hp
    have hK := (Finset.mem_filter.mp hp).2
    obtain ⟨c,hr,hl,hu,hpos,hgap⟩ := hread3 (N:ℝ) (history p) hK
    simp only [hr,Option.getD_some]
    have hv := (v_le_cap (point (N:ℝ) 3 (history p) 1+point (N:ℝ) 3 (history p) 2)).trans
      (by norm_num [VariableEnvelope.cap] : VariableEnvelope.cap ≤ (299/500:ℝ))
    refine ⟨⟨by linarith,hu.le⟩,⟨by linarith,hv⟩,?_⟩
    rw [abs_of_nonpos (by linarith : (c:ℝ)-
      v (point (N:ℝ) 3 (history p) 1+point (N:ℝ) 3 (history p) 2) ≤ 0)]
    linarith
  linarith

/-- This is the named original independent compact cap allocation,
not the compiler reserve and not the final K bound. -/
theorem exists_joint_actual_compact_cap_payment_eighth
    (K2 : Set (Point 2)) (K3 : Set (Point 3))
    (hK2 : IsCompact K2) (hK3 : IsCompact K3)
    (h2 : ∀ t ∈ K2, SecondRegion (t 0) (t 1))
    (h3 : ∀ t ∈ K3, ThirdRegion (t 0) (t 1) (t 2) ∧
      5*(t 1+t 2)<18*t 2)
    (a : ℝ) (ha : 0 < a) (harho : a < 19/96) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → Even N → ∀ cap : ℕ,
        (N:ℝ)^(19/96:ℝ) ≤ (cap:ℝ) →
        secondDefect K2 a m N cap + thirdDefect K3 a m N cap <
          P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8 := by
  exact exists_joint_actual_compact_cap_payment K2 K3 hK2 hK3 h2 h3 a _ ha harho
    (div_pos P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve_pos (by norm_num))

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackPayment
