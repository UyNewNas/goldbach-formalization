import ImbalancedChen.P2EnhancedSingletonSignedFactor
import ImbalancedChen.P2EnhancedNativeLowerAtomSupport
import ImbalancedChen.FinitePrimeGeometryCore

/-!
The exact log-coordinate gates of the original long singleton summand.
The inserted prime and the rough residual factor use the same Q, marked
prefix, real cutoff, and native lower Rosser coefficient as the signed sum.
-/

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P5Z.OriginalOrdinaryBetaRegroup P2EnhancedNativeLowerResidualFactor
open P2EnhancedNativeLowerAtomSupport Part3.ActualCompactAllRankSupport
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open scoped Classical

abbrev Slot (k r : ℕ) := Fin (k + 1 + r)

def oldSlot {k r : ℕ} (i : Fin k) : Slot k r := i.castSucc.castAdd r
def insertedSlot (k r : ℕ) : Slot k r := (Fin.last k).castAdd r
def roughSlot (k : ℕ) {r : ℕ} (i : Fin r) : Slot k r := i.natAdd (k + 1)

def primeSlots {k r : ℕ} (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ) : Slot k r → ℕ :=
  Fin.addCases (Fin.lastCases p b) q

@[simp] theorem primeSlots_old {k r : ℕ} (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ) (i : Fin k) :
    primeSlots b p q (oldSlot (r := r) i) = b i := by simp [primeSlots, oldSlot]

@[simp] theorem primeSlots_inserted {k r : ℕ} (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ) :
    primeSlots b p q (insertedSlot k r) = p := by simp [primeSlots, insertedSlot]

@[simp] theorem primeSlots_rough {k r : ℕ} (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ) (i : Fin r) :
    primeSlots b p q (roughSlot k i) = q i := by simp [primeSlots, roughSlot]

theorem primeSlots_pos {k r : ℕ} (b : Fin k → ℕ) (p : ℕ) (q : Fin r → ℕ)
    (hb : ∀ i, 0 < b i) (hp : 0 < p) (hq : ∀ i, 0 < q i) (i : Slot k r) :
    0 < primeSlots b p q i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.lastCases (by
      change 0 < primeSlots b p q (insertedSlot k r)
      simpa only [primeSlots_inserted] using hp)
      (fun i => by
        change 0 < primeSlots b p q (oldSlot (r := r) i)
        simpa only [primeSlots_old] using hb i) j
  · change 0 < primeSlots b p q (roughSlot k j)
    simpa only [primeSlots_rough] using hq j

def oldMass {k r : ℕ} (v : Slot k r → ℝ) : ℝ := ∑ i : Fin k, v (oldSlot (r := r) i)
def inserted {k r : ℕ} (v : Slot k r → ℝ) : ℝ := v (insertedSlot k r)
def rough {k r : ℕ} (v : Slot k r → ℝ) (i : Fin r) : ℝ := v (roughSlot k i)
def roughMass {k r : ℕ} (v : Slot k r → ℝ) : ℝ := ∑ i : Fin r, rough (k := k) v i

def roughCube {k r : ℕ} (v : Slot k r → ℝ) (i : Fin r) : ℝ :=
  (∑ j : Fin r with j.val < i.val, rough (k := k) v j) + 3 * rough (k := k) v i

/-- The two lower endpoints are closed. The upper endpoints, total level,
native cubes and descending order are strict. -/
def region {k r : ℕ} (ρ ell s₀ t : ℝ) (v : Slot k r → ℝ) : Prop :=
  (ell - oldMass (k := k) (r := r) v) / s₀ ≤ inserted (k := k) (r := r) v ∧
  inserted (k := k) (r := r) v < (ell - oldMass (k := k) (r := r) v) / t ∧
  (∀ i : Fin r, ρ ≤ rough (k := k) v i ∧
    rough (k := k) v i < (ell - oldMass (k := k) (r := r) v) / s₀) ∧
  oldMass (k := k) (r := r) v + inserted (k := k) (r := r) v + roughMass (k := k) (r := r) v < ell ∧
  (∀ i : Fin r, i.val % 2 = 1 →
    oldMass (k := k) (r := r) v + inserted (k := k) (r := r) v + roughCube (k := k) v i < ell) ∧
  StrictAnti (rough (k := k) v)

private theorem lower_indexed_iff {r : ℕ} (L : ℝ) (q : Fin r → ℕ) (hanti : StrictAnti q) :
    LowerAdmissibleSet L (List.ofFn q).toFinset ↔
      ∀ i : Fin r, i.val % 2 = 1 →
        (∏ j : Fin r with j.val < i.val, (q j : ℝ)) * (q i : ℝ) ^ 3 < L := by
  have hs : (List.ofFn q).Pairwise (· > ·) := List.pairwise_ofFn.mpr hanti
  constructor
  · intro h i hi
    have hc := lower_set_indexed_cubes (List.ofFn q) hs h i.val
      (by simpa only [List.length_ofFn] using i.isLt) hi
    simpa only [List.prod_take_ofFn, List.getElem_ofFn, actualNatList_cast_prod,
      Nat.cast_prod, List.length_ofFn] using hc
  · intro h a ha heven
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    have hi : i.val < (List.ofFn q).length := by simpa only [List.length_ofFn] using i.isLt
    have hf := decreasing_filter_eq_take (List.ofFn q) hs i.val hi
    simp only [List.getElem_ofFn] at hf
    have hnd := hs.nodup.sublist (List.take_sublist (i.val + 1) (List.ofFn q))
    have hprod : ((List.ofFn q).take (i.val + 1)).toFinset.prod id =
        ((List.ofFn q).take (i.val + 1)).prod := by
      simpa only [List.map_id] using List.prod_toFinset id hnd
    have hcard : (((List.ofFn q).toFinset).filter (fun a => q i ≤ a)).card = i.val + 1 := by
      rw [hf, List.toFinset_card_of_nodup hnd, List.length_take,
        Nat.min_eq_left (by omega)]
    rw [hcard, Nat.even_iff] at heven
    rw [hf, hprod, List.take_succ_eq_append_getElem hi]
    simpa only [List.prod_append, List.prod_singleton, List.prod_take_ofFn, List.getElem_ofFn, Fin.eta,
      Nat.cast_mul, Nat.cast_prod, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h i (by omega)

private theorem ordered_product {r : ℕ} (q : Fin r → ℕ) (hs : StrictAnti q) :
    (List.ofFn q).toFinset.prod id = ∏ i, q i := by
  have hsort : (List.ofFn q).Pairwise (· > ·) := List.pairwise_ofFn.mpr hs
  rw [List.prod_toFinset id hsort.nodup, List.map_id, List.prod_ofFn]

private theorem ordered_primeFactors {r : ℕ} (q : Fin r → ℕ) (hp : ∀ i, (q i).Prime)
    (hs : StrictAnti q) : (∏ i, q i : ℕ).primeFactors = (List.ofFn q).toFinset := by
  rw [← ordered_product q hs]
  simpa only [id_eq] using Nat.primeFactors_prod (fun _ ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    exact hp i)

private theorem roughWeight_active_slots {r M cap : ℕ} {w z L : ℝ}
    (q : Fin r → ℕ) (hp : ∀ i, (q i).Prime) (hs : StrictAnti q) :
    lowerRoughWeight M cap w z L (∏ i, q i) ≠ 0 ↔
      (∀ i, q i ∈ roughPrimeFinset M cap w z) ∧
      ((∏ i, q i : ℕ) : ℝ) < L ∧
      ∀ i : Fin r, i.val % 2 = 1 → (∏ j : Fin r with j.val < i.val, (q j : ℝ)) * (q i : ℝ) ^ 3 < L := by
  have hsf := ordered_primeFactors q hp hs
  have hnonzero : roughProduct M cap w z ≠ 0 := (roughProduct_squarefree M cap w z).ne_zero
  have hcover : (∏ i, q i) ∈ (roughProduct M cap w z).divisors ↔ ∀ i, q i ∈ roughPrimeFinset M cap w z := by
    rw [Nat.mem_divisors]
    constructor
    · rintro ⟨hdiv, _⟩ i
      have hmem := Nat.primeFactors_mono hdiv hnonzero
      have heq : (roughProduct M cap w z).primeFactors = roughPrimeFinset M cap w z := by
        simpa only [roughProduct, id_eq] using Nat.primeFactors_prod
          (fun p hp => (mem_roughPrimeFinset.mp hp).2.1)
      rw [hsf, heq] at hmem
      exact hmem (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro h
      refine ⟨?_, hnonzero⟩
      rw [← ordered_product q hs]
      exact prod_dvd_prod_of_subset _ _ id (fun _ ht => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ht)
        exact h i)
  constructor
  · intro ha
    obtain ⟨hsupp, hlt, hadm⟩ := lowerWeight_active ha
    rw [hsf] at hadm
    exact ⟨hcover.mp hsupp, hlt, (lower_indexed_iff L q hs).mp hadm⟩
  · rintro ⟨hsupp, hlt, hc⟩
    have hadm : LowerAdmissibleSet L (∏ i, q i : ℕ).primeFactors := by
      rw [hsf]
      exact (lower_indexed_iff L q hs).mpr hc
    unfold lowerRoughWeight
    rw [lowerWeight_apply, if_pos ⟨hcover.mpr hsupp, hlt, hadm⟩]
    exact pow_ne_zero _ (by norm_num)

private theorem pow_cutoff {N d : ℕ} (hN : 1 < N) (hd : 0 < d) (ell s : ℝ) :
    cutoff ((N : ℝ) ^ ell) d s = (N : ℝ) ^ ((ell - Real.log d / Real.log N) / s) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  have hd' : (N : ℝ) ^ (Real.log d / Real.log N) = d :=
    actualPrimeTupleLog_rpow hN (fun _ : Fin 1 => d) (fun _ => hd) 0
  unfold cutoff
  calc
    _ = ((N : ℝ) ^ ell / (N : ℝ) ^ (Real.log d / Real.log N)) ^ (1 / s) := by rw [hd']
    _ = _ := by
      rw [← Real.rpow_sub hn, ← Real.rpow_mul hn.le]
      simp only [div_eq_mul_inv, one_mul]

/-- Exact arithmetic source admission for a literal parent, inserted
prime and ordered rough word. Prime masks and the enumeration cap are
retained alongside the affine rows. -/
theorem arithmetic_iff_region {k r N cap : ℕ} (hN : 1 < N)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (p : ℕ) (q : Fin r → ℕ)
    (hp : p.Prime) (hq : ∀ i, (q i).Prime) (ρ ell s₀ t : ℝ) :
    let B := ∏ i, b i
    let Q := (N : ℝ) ^ ell
    let z := cutoff Q B s₀
    let v := actualPrimeTupleLog N (primeSlots b p q)
    (p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q ∧
      lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p : ℕ) : ℝ))
        (∏ i, q i) ≠ 0) ↔
      p.Coprime (B * N) ∧ (∀ i, q i < cap ∧ ¬q i ∣ (B * p) * N) ∧
        region (k := k) (r := r) ρ ell s₀ t v := by
  dsimp only
  let B := ∏ i, b i
  let v := actualPrimeTupleLog N (primeSlots b p q)
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn₀ := zero_lt_one.trans hn
  have hB : 0 < B := prod_pos (fun i _ => hb i)
  have hslots := primeSlots_pos b p q hb hp.pos (fun i => (hq i).pos)
  have hcast (i : Slot k r) : (N : ℝ) ^ v i = primeSlots b p q i :=
    actualPrimeTupleLog_rpow hN _ hslots i
  have hold : (N : ℝ) ^ oldMass (k := k) (r := r) v = B := by
    rw [oldMass, Real.rpow_sum_of_pos hn₀, Nat.cast_prod]
    exact prod_congr rfl (fun i _ => by simpa only [primeSlots_old] using hcast (oldSlot (r := r) i))
  have hpt : (N : ℝ) ^ inserted (k := k) (r := r) v = p := by
    simpa only [primeSlots_inserted, inserted] using hcast (insertedSlot k r)
  have hqt (i : Fin r) : (N : ℝ) ^ rough (k := k) v i = q i := by
    simpa only [primeSlots_rough, rough] using hcast (roughSlot k i)
  have hcut (s : ℝ) : cutoff ((N : ℝ) ^ ell) B s =
      (N : ℝ) ^ ((ell - oldMass (k := k) (r := r) v) / s) := by
    have hlog : Real.log B / Real.log N = oldMass (k := k) (r := r) v := by
      rw [← hold, Real.log_rpow hn₀, mul_div_cancel_right₀ _ (Real.log_pos hn).ne']
    rw [pow_cutoff hN hB, hlog]
  have hR : (N : ℝ) ^ ell / ((B * p : ℕ) : ℝ) =
      (N : ℝ) ^ (ell - (oldMass (k := k) (r := r) v + inserted (k := k) (r := r) v)) := by
    rw [Real.rpow_sub hn₀, Real.rpow_add hn₀, hold, hpt, Nat.cast_mul]
  have hmass : (N : ℝ) ^ roughMass (k := k) (r := r) v = ((∏ i, q i : ℕ) : ℝ) := by
    rw [roughMass, Real.rpow_sum_of_pos hn₀, Nat.cast_prod]
    exact prod_congr rfl (fun i _ => hqt i)
  have hcube (i : Fin r) : (N : ℝ) ^ roughCube (k := k) v i =
      (∏ j : Fin r with j.val < i.val, (q j : ℝ)) * (q i : ℝ) ^ 3 := by
    rw [roughCube, Real.rpow_add hn₀, Real.rpow_sum_of_pos hn₀]
    have h3 : (N : ℝ) ^ (3 * rough (k := k) v i) = (q i : ℝ) ^ 3 := by
      rw [mul_comm (3 : ℝ), Real.rpow_mul hn₀.le, hqt, Real.rpow_ofNat]
    rw [h3]
    exact congrArg (fun t : ℝ => t * (q i : ℝ) ^ 3) (prod_congr rfl (fun j _ => hqt j))
  have hins : p ∈ primeWindow (B * N) (cutoff ((N : ℝ) ^ ell) B s₀) (cutoff ((N : ℝ) ^ ell) B t) ↔
      p.Coprime (B * N) ∧ (ell - oldMass (k := k) (r := r) v) / s₀ ≤ inserted (k := k) (r := r) v ∧
      inserted (k := k) (r := r) v < (ell - oldMass (k := k) (r := r) v) / t := by
    rw [mem_primeWindow, hcut, hcut, ← hpt, Real.rpow_le_rpow_left_iff hn, Real.rpow_lt_rpow_left_iff hn]
    exact ⟨And.right, fun h => ⟨hp, h⟩⟩
  have htail (i : Fin r) : q i ∈ roughPrimeFinset ((B * p) * N) cap ((N : ℝ) ^ ρ)
      (cutoff ((N : ℝ) ^ ell) B s₀) ↔
      (q i < cap ∧ ¬q i ∣ (B * p) * N) ∧
        (ρ ≤ rough (k := k) v i ∧ rough (k := k) v i < (ell - oldMass (k := k) (r := r) v) / s₀) := by
    rw [mem_roughPrimeFinset, hcut, ← hqt i, Real.rpow_le_rpow_left_iff hn, Real.rpow_lt_rpow_left_iff hn]
    exact ⟨fun ⟨hc, _, hm, hl, hu⟩ => ⟨⟨hc, hm⟩, hl, hu⟩,
      fun ⟨⟨hc, hm⟩, hl, hu⟩ => ⟨hc, hq i, hm, hl, hu⟩⟩
  have horder : StrictAnti q ↔ StrictAnti (rough (k := k) v) := by
    constructor <;> intro h i j hij
    · apply (Real.rpow_lt_rpow_left_iff hn).mp
      rw [hqt, hqt]
      exact_mod_cast h hij
    · have hh := (Real.rpow_lt_rpow_left_iff hn).mpr (h hij)
      rw [hqt, hqt] at hh
      exact_mod_cast hh
  have htest (hs : StrictAnti q) :
      lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) (cutoff ((N : ℝ) ^ ell) B s₀)
        ((N : ℝ) ^ ell / ((B * p : ℕ) : ℝ)) (∏ i, q i) ≠ 0 ↔
      (∀ i, (q i < cap ∧ ¬q i ∣ (B * p) * N) ∧
        ρ ≤ rough (k := k) v i ∧ rough (k := k) v i < (ell - oldMass (k := k) (r := r) v) / s₀) ∧
        roughMass (k := k) (r := r) v < ell - (oldMass (k := k) (r := r) v + inserted (k := k) (r := r) v) ∧
        (∀ i : Fin r, i.val % 2 = 1 →
          roughCube (k := k) v i < ell - (oldMass (k := k) (r := r) v + inserted (k := k) (r := r) v)) := by
    rw [roughWeight_active_slots q hq hs, ← hmass, hR, Real.rpow_lt_rpow_left_iff hn]
    simp_rw [htail, ← hcube, Real.rpow_lt_rpow_left_iff hn]
  constructor
  · rintro ⟨hwin, hs, hr⟩
    obtain ⟨hpc, hlow, hup⟩ := hins.mp hwin
    obtain ⟨hh, htotal, hc⟩ := (htest hs).mp hr
    exact ⟨hpc, fun i => (hh i).1, hlow, hup, fun i => (hh i).2,
      by linarith, fun i hi => by linarith [hc i hi], horder.mp hs⟩
  · rintro ⟨hpc, hm, hlow, hup, hh, htotal, hc, hanti⟩
    have hs := horder.mpr hanti
    exact ⟨hins.mpr ⟨hpc, hlow, hup⟩, hs,
      (htest hs).mpr ⟨fun i => ⟨hm i, hh i⟩, by linarith, fun i hi => by linarith [hc i hi]⟩⟩

/-- On the affine region, the old target masks reduce to the fine prime
alphabet and the complete squarefree restriction. The original sign is
the parity of the residual word, including its empty word. -/
theorem arithmetic_coefficient_eq_sign {k r N cap : ℕ} (hN : 1 < N)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (hsB : Squarefree (∏ i, b i))
    (p : ℕ) (q : Fin r → ℕ) (hp : p.Prime) (hq : ∀ i, (q i).Prime) (ρ ell s₀ t : ℝ) :
    let B := ∏ i, b i
    let d := ∏ i, q i
    let Q := (N : ℝ) ^ ell
    let z := cutoff Q B s₀
    let v := actualPrimeTupleLog N (primeSlots b p q)
    (if p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q then
      lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p : ℕ) : ℝ)) d else 0) =
      if Squarefree ((B * p) * d) ∧ ¬p ∣ N ∧ (∀ i, q i < cap ∧ ¬q i ∣ N) ∧
        region (k := k) (r := r) ρ ell s₀ t v then (-1 : ℝ) ^ r else 0 := by
  dsimp only
  let B := ∏ i, b i
  let d := ∏ i, q i
  let Q := (N : ℝ) ^ ell
  let z := cutoff Q B s₀
  let w := (N : ℝ) ^ ρ
  let L := Q / ((B * p : ℕ) : ℝ)
  let v := actualPrimeTupleLog N (primeSlots b p q)
  let Win := p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q
  let Good := Squarefree ((B * p) * d) ∧ ¬p ∣ N ∧ (∀ i, q i < cap ∧ ¬q i ∣ N) ∧
    region (k := k) (r := r) ρ ell s₀ t v
  let c := lowerRoughWeight ((B * p) * N) cap w z L d
  change (if Win then c else 0) = if Good then (-1 : ℝ) ^ r else 0
  have hdvd (i : Fin r) : q i ∣ d := dvd_prod_of_mem q (mem_univ i)
  have hiff : Win ∧ c ≠ 0 ↔ Good := by
    constructor
    · rintro ⟨⟨hwin, hsort⟩, hc⟩
      obtain ⟨hpc, hqc, hregion⟩ := (arithmetic_iff_region hN b hb p q hp hq ρ ell s₀ t).mp
        ⟨hwin, hsort, hc⟩
      have hBpc := (hpc.of_dvd_right (dvd_mul_right B N)).symm
      have hBpsf := (Nat.squarefree_mul hBpc).mpr ⟨hsB, hp.squarefree⟩
      have hdsf := lowerWeight_squarefree (roughProduct_squarefree ((B * p) * N) cap w z) hc
      have hdpc : d.Coprime ((B * p) * N) := Nat.coprime_prod_left_iff.mpr
        (fun i _ => (hq i).coprime_iff_not_dvd.mpr (hqc i).2)
      refine ⟨(Nat.squarefree_mul (hdpc.of_dvd_right (dvd_mul_right (B * p) N)).symm).mpr
        ⟨hBpsf, hdsf⟩, hp.coprime_iff_not_dvd.mp (hpc.of_dvd_right (dvd_mul_left N B)), ?_, hregion⟩
      exact fun i => ⟨(hqc i).1, fun h => (hqc i).2 (h.trans (dvd_mul_left N _))⟩
    · rintro ⟨hsf, hpN, hqN, hregion⟩
      have hpc : p.Coprime (B * N) := Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.coprime_of_squarefree_mul hsf.of_mul_left).symm, hp.coprime_iff_not_dvd.mpr hpN⟩
      have hqc (i : Fin r) : q i < cap ∧ ¬q i ∣ (B * p) * N := by
        have hqbp := (Nat.coprime_of_squarefree_mul hsf).symm.of_dvd_left (hdvd i)
        have hqcop := Nat.coprime_mul_iff_right.mpr ⟨hqbp, (hq i).coprime_iff_not_dvd.mpr (hqN i).2⟩
        exact ⟨(hqN i).1, (hq i).coprime_iff_not_dvd.mp hqcop⟩
      obtain ⟨hwin, hsort, hc⟩ := (arithmetic_iff_region hN b hb p q hp hq ρ ell s₀ t).mpr
        ⟨hpc, hqc, hregion⟩
      exact ⟨⟨hwin, hsort⟩, hc⟩
  by_cases h : Good
  · obtain ⟨hwin, hc⟩ := hiff.mpr h
    rw [if_pos h, if_pos hwin]
    have hcard : d.primeFactors.card = r := by
      have hsort : (List.ofFn q).Pairwise (· > ·) := List.pairwise_ofFn.mpr hwin.2
      rw [ordered_primeFactors q hq hwin.2, List.toFinset_card_of_nodup hsort.nodup, List.length_ofFn]
    obtain ⟨hdiv, hlt, hadm⟩ := lowerWeight_active hc
    dsimp only [c, lowerRoughWeight]
    rw [lowerWeight_apply, if_pos ⟨hdiv, hlt, hadm⟩, hcard]
  · rw [if_neg h]
    split_ifs with hwin
    · by_contra hc
      exact h (hiff.mp ⟨hwin, hc⟩)
    · rfl

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
