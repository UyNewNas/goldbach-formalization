import Mathlib.Tactic
import ImbalancedChen.F079V4WeakCutoff

/-! F079.4/F079.5: exact least active prime partition and normalization
algebra. Analytic passage from prime sums to integrals remains separate. -/
namespace ImbalancedChen.F079V4BuchstabTransfer
open F079V4WeakCutoff (sifted sifted_mono band_iff)
open scoped BigOperators Classical
noncomputable section

def activePrimes (M n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun q => Nat.Prime q ∧ q ∣ n ∧ ¬ q ∣ M

theorem active_mem {M n q : ℕ} (hn : 0 < n) :
    q ∈ activePrimes M n ↔ Nat.Prime q ∧ q ∣ n ∧ ¬ q ∣ M := by
  unfold activePrimes
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h.2.1), h⟩

/-- Removing q and appending it to the excluded target preserves the
least-active-prime test at q itself. Repeated q is allowed by this identity;
the manuscript's separate repeated-slot cost is not removed here. -/
theorem child_at_prime_iff {M n q : ℕ} (hq : Nat.Prime q)
    (hd : q ∣ n) :
    sifted (M*q) (n/q) q ↔ sifted M n q := by
  have hnq : n/q*q=n := Nat.div_mul_cancel hd
  constructor
  · intro h p hp hpn hpm
    by_cases hpq : p=q
    · subst p
      exact le_rfl
    · have hpdq : ¬ p ∣ q := by
        intro hh
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hh)
      have hpn' : p ∣ n/q := by
        rw [← hnq] at hpn
        exact (hp.dvd_mul.mp hpn).resolve_right hpdq
      exact h p hp hpn' (fun hh => (hp.dvd_mul.mp hh).elim hpm hpdq)
  · intro h p hp hpd hpm
    apply h p hp
    · rw [← hnq]
      exact dvd_mul_of_dvd_left hpd q
    · exact fun hh => hpm (dvd_mul_of_dvd_left hh q)

theorem least_unique {M n p q : ℕ} (hp : p ∈ activePrimes M n)
    (hq : q ∈ activePrimes M n) (hn : 0 < n)
    (hsp : sifted M n p) (hsq : sifted M n q) : p=q := by
  obtain ⟨hp1,hp2,hp3⟩ := (active_mem hn).mp hp
  obtain ⟨hq1,hq2,hq3⟩ := (active_mem hn).mp hq
  have h1 := hsp q hq1 hq2 hq3
  have h2 := hsq p hp1 hp2 hp3
  exact_mod_cast le_antisymm h1 h2

/-- The exact child indicator reads the actual quotient, with half-open
prime band [z,y) and no new label selection or multiplicity division. -/
def childIndicator (M n : ℕ) (z y : ℝ) (q : ℕ) : ℝ :=
  if z ≤ (q : ℝ) ∧ (q : ℝ) < y ∧ sifted (M*q) (n/q) q then 1 else 0

theorem child_mass_ratio {m L u q : ℝ} (hL : 0<L)
    (hu : u<1) (hq : 2<q) :
    m*L/((q-2)*(L*(1-u))) = m/((q-2)*(1-u)) := by
  have hr : 1-u ≠ 0 := by linarith
  have hq' : q-2 ≠ 0 := by linarith
  field_simp [hL.ne',hr,hq']

theorem pair_mass_ratio {m L u v p q : ℝ} (hL : 0<L)
    (huv : u+v<1) (hp : 2<p) (hq : 2<q) :
    m*L/((p-2)*(q-2)*(L*(1-u-v))) =
      m/((p-2)*(q-2)*(1-u-v)) := by
  have hr : 1-u-v ≠ 0 := by linarith
  have hp' : p-2 ≠ 0 := by linarith
  have hq' : q-2 ≠ 0 := by linarith
  field_simp [hL.ne',hr,hp',hq']

theorem buchstab_jacobian {u : ℝ} (hu : 0<u) (hu1 : u<1) :
    (1/u^2)/(1/u-1)=1/(u*(1-u)) := by
  have hr : 1-u ≠ 0 := by linarith
  have hw : 1/u-1 ≠ 0 := by
    intro h
    have hh : 1/u = 1 := by linarith
    have := (div_eq_iff hu.ne').mp hh
    linarith
  field_simp [hu.ne',hr,hw]

/-- If the parent is anchor minus child, the child lower estimate supplies
the parent upper defect, and vice versa. Errors remain absolute. -/
theorem subtract_transfer {parent anchor child au al cu cl H h ea ec : ℝ}
    (hid : parent=anchor-child)
    (haU : anchor≤au+ea) (haL : al-ea≤anchor)
    (hcL : cl+h-ec≤child) (hcU : child≤cu-H+ec) :
    al-cu+H-(ea+ec)≤parent ∧ parent≤au-cl-h+(ea+ec) := by
  constructor <;> linarith

/-- Pointwise exact Buchstab partition at half-open prime endpoints.
The index is the actual least active prime, not an abstract child count. -/
theorem buchstab_pointwise {M n : ℕ} (hn : 0<n) {z y : ℝ}
    (hzy : z≤y) :
    (if sifted M n z then (1:ℝ) else 0) =
      (if sifted M n y then 1 else 0) +
        ∑ q ∈ activePrimes M n, childIndicator M n z y q := by
  classical
  by_cases hz : sifted M n z
  · by_cases hy : sifted M n y
    · have hs : (∑ q ∈ activePrimes M n, childIndicator M n z y q)=0 := by
        apply Finset.sum_eq_zero
        intro q hq
        unfold childIndicator
        apply if_neg
        intro h
        obtain ⟨hp,hd,hm⟩ := (active_mem hn).mp hq
        exact (not_lt_of_ge (hy q hp hd hm)) h.2.1
      rw [if_pos hz, if_pos hy, hs, add_zero]
    · let P : Finset ℕ := (activePrimes M n).filter fun (q : ℕ) => (q : ℝ) < y
      have hne : P.Nonempty := by
        obtain ⟨_,p,hp,hd,hm,_,hpy⟩ := (band_iff M n z y).mp ⟨hz,hy⟩
        exact ⟨p,Finset.mem_filter.mpr ⟨(active_mem hn).mpr ⟨hp,hd,hm⟩,hpy⟩⟩
      let q := P.min' hne
      obtain ⟨hq,hqy⟩ := Finset.mem_filter.mp (P.min'_mem hne)
      obtain ⟨hqp,hqd,hqm⟩ := (active_mem hn).mp hq
      have hsq : sifted M n q := by
        intro p hp hd hm
        by_contra! hlt
        have hpP : p ∈ P := Finset.mem_filter.mpr
          ⟨(active_mem hn).mpr ⟨hp,hd,hm⟩,hlt.trans hqy⟩
        have hle : q≤p := Finset.min'_le P p hpP
        exact (not_lt_of_ge (by exact_mod_cast hle : (q:ℝ)≤p)) hlt
      have hsum : (∑ p ∈ activePrimes M n,childIndicator M n z y p)=1 := by
        rw [Finset.sum_eq_single q]
        · exact if_pos ⟨hz q hqp hqd hqm,hqy,(child_at_prime_iff hqp hqd).mpr hsq⟩
        · intro p hp hpq
          unfold childIndicator
          apply if_neg
          intro hc
          obtain ⟨hpp,hpd,_⟩ := (active_mem hn).mp hp
          exact hpq (least_unique hp hq hn ((child_at_prime_iff hpp hpd).mp hc.2.2) hsq)
        · intro hnot
          exact False.elim (hnot hq)
      rw [if_pos hz,if_neg hy,hsum,zero_add]
  · have hy : ¬ sifted M n y := fun h => hz (sifted_mono hzy h)
    have hs : (∑ q ∈ activePrimes M n,childIndicator M n z y q)=0 := by
      apply Finset.sum_eq_zero
      intro q hq
      unfold childIndicator
      apply if_neg
      intro hc
      obtain ⟨hp,hd,_⟩ := (active_mem hn).mp hq
      exact hz (sifted_mono hc.1 ((child_at_prime_iff hp hd).mp hc.2.2))
    rw [if_neg hz,if_neg hy,hs,add_zero]

/-- Sum over the actual labels, preserving multiplicities. -/
theorem buchstab_marked {I : Type} (labels : Finset I)
    (M n : I → ℕ) (z y weight : I → ℝ)
    (hn : ∀ i ∈ labels, 0<n i) (hzy : ∀ i ∈ labels, z i≤y i) :
    (∑ i ∈ labels,weight i*(if sifted (M i) (n i) (z i) then 1 else 0)) =
      (∑ i ∈ labels,weight i*(if sifted (M i) (n i) (y i) then 1 else 0)) +
      ∑ i ∈ labels,weight i*(∑ q ∈ activePrimes (M i) (n i),
        childIndicator (M i) (n i) (z i) (y i) q) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [buchstab_pointwise (hn i hi) (hzy i hi),mul_add]

#print axioms buchstab_pointwise
#print axioms buchstab_marked

#print axioms child_at_prime_iff
#print axioms least_unique
#print axioms child_mass_ratio
#print axioms pair_mass_ratio
#print axioms buchstab_jacobian
#print axioms subtract_transfer
end
end ImbalancedChen.F079V4BuchstabTransfer
