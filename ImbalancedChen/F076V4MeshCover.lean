import ImbalancedChen.F076V4UniformMesh
import Mathlib.Tactic

/-! F076.mass.domain: construct one finite enclosing grid for every
closed interval in a fixed positive compact exponent range. The
threshold quantifies over all moving fibres simultaneously. -/
namespace ImbalancedChen.F076V4MeshCover
open Filter Topology MathlibNt.SieveTheory.MertensTheorem
open F076V4UniformMesh
open scoped BigOperators
noncomputable section

def leftEnd (a h : ℝ) (i : ℕ) : ℝ := a-h+h*(i:ℝ)
def rightEnd (a h : ℝ) (j : ℕ) : ℝ := a+h*((j:ℝ)+1)

def MeshIndex (a h : ℝ) (n : ℕ) :=
  {ij : Fin n × Fin n // leftEnd a h ij.1.val < rightEnd a h ij.2.val}

def lo {a h : ℝ} {n : ℕ} (j : MeshIndex a h n) : ℝ :=
  leftEnd a h j.val.1.val

def hi {a h : ℝ} {n : ℕ} (j : MeshIndex a h n) : ℝ :=
  rightEnd a h j.val.2.val

noncomputable instance meshIndexFintype (a h : ℝ) (n : ℕ) :
    Fintype (MeshIndex a h n) :=
  Fintype.ofInjective (fun j : MeshIndex a h n => j.val) (by
    intro x y hxy
    exact Subtype.ext hxy)

theorem lo_ge {a h : ℝ} {n : ℕ} (hh : 0<h) (j : MeshIndex a h n) :
    a-h ≤ lo j := by
  unfold lo leftEnd
  linarith [mul_nonneg hh.le (Nat.cast_nonneg j.val.1.val)]

theorem lo_lt_hi {a h : ℝ} {n : ℕ} (j : MeshIndex a h n) :
    lo j < hi j := j.property

/-- Strictly round the lower edge down even when x is a grid point.
The upper edge is also strictly outside the closed source interval. -/
theorem enclosing_mesh {a b h : ℝ} (hh : 0<h) :
    ∃ n : ℕ, ∀ x y : ℝ, a≤x → x≤y → y≤b →
      ∃ j : MeshIndex a h n,
        lo j < x ∧ y < hi j ∧ hi j-lo j ≤ y-x+3*h := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/h)
  refine ⟨n, ?_⟩
  intro x y hax hxy hyb
  let i := Nat.floor ((x-a)/h)
  let k := Nat.floor ((y-a)/h)
  have hxi : (i:ℝ)≤(x-a)/h := Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) hh.le)
  have hyk : (k:ℝ)≤(y-a)/h :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr (hax.trans hxy)) hh.le)
  have hx' : (x-a)/h < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hy' : (y-a)/h < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hxN : (x-a)/h < (n:ℝ) :=
    (div_le_div_of_nonneg_right (sub_le_sub_right (hxy.trans hyb) a) hh.le).trans_lt hn
  have hyN : (y-a)/h < (n:ℝ) :=
    (div_le_div_of_nonneg_right (sub_le_sub_right hyb a) hh.le).trans_lt hn
  have hin : i<n := by exact_mod_cast hxi.trans_lt hxN
  have hkn : k<n := by exact_mod_cast hyk.trans_lt hyN
  have h1 := (le_div_iff₀ hh).mp hxi
  have h2 := (div_lt_iff₀ hh).mp hx'
  have h3 := (le_div_iff₀ hh).mp hyk
  have h4 := (div_lt_iff₀ hh).mp hy'
  have hl : leftEnd a h i < x := by
    unfold leftEnd
    nlinarith only [h1,hh]
  have hr : y < rightEnd a h k := by
    unfold rightEnd
    nlinarith only [h4]
  have hw : rightEnd a h k-leftEnd a h i ≤ y-x+3*h := by
    unfold leftEnd rightEnd
    nlinarith only [h2,h3]
  let j : MeshIndex a h n :=
    ⟨(⟨i,hin⟩,⟨k,hkn⟩),hl.trans (hxy.trans_lt hr)⟩
  exact ⟨j,hl,hr,hw⟩

/-- A single threshold works for every subset of every covering interval;
no moving subset is chosen before the threshold. -/
theorem all_subsets_uniform {J : Type*} [Fintype J] (l r : J → ℝ)
    (a eps : ℝ) (ha : 0<a) (he : 0<eps)
    (hl : ∀ j,a≤l j) (hr : ∀ j,l j<r j) :
    ∀ᶠ N in atTop, ∀ j (P : Finset ℕ),
      P ⊆ primeInterval N (l j) (r j) →
      (∑ p ∈ P,1/(p:ℝ)) ≤ (r j-l j)/a+eps := by
  have hm := fixed_mesh_uniform l r (fun j => ha.trans_le (hl j)) hr eps he
  filter_upwards [hm] with N hN
  intro j P hP
  have hs : (∑ p ∈ P,1/(p:ℝ)) ≤ mass N (l j) (r j) := by
    unfold mass
    exact Finset.sum_le_sum_of_subset_of_nonneg hP (by intros; positivity)
  exact hs.trans ((hN j).trans (by
    have hp := log_price ha (hl j) (hr j).le (le_refl (r j-l j))
    linarith))

/-- Real closed prime-power intervals, including endpoint primes.
All interval endpoints and all finite prime subsets are quantified
AFTER the common large-N threshold. -/
theorem closed_intervals_uniform {a b h eps : ℝ}
    (hh : 0<h) (ha : 0<a-h) (he : 0<eps) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ, a≤x → x≤y → y≤b →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ (N:ℝ)^x ≤ (p:ℝ) ∧ (p:ℝ) ≤ (N:ℝ)^y) →
        (∑ p ∈ P,1/(p:ℝ)) ≤ (y-x+3*h)/(a-h)+eps := by
  classical
  obtain ⟨n,hn⟩ := enclosing_mesh (a:=a) (b:=b) hh
  let J := MeshIndex a h n
  have hm := all_subsets_uniform (J:=J) lo hi (a-h) eps ha he
    (lo_ge hh) lo_lt_hi
  have hN1 : ∀ᶠ N : ℕ in atTop, 1<N := eventually_gt_atTop 1
  filter_upwards [hm,hN1] with N hM hN
  intro x y hax hxy hyb P hP
  obtain ⟨j,hL,hR,hW⟩ := hn x y hax hxy hyb
  have hNr : 1 < (N:ℝ) := by exact_mod_cast hN
  have hsub : P ⊆ primeInterval N (lo j) (hi j) := by
    intro p hp
    obtain ⟨hprime,hpl,hpr⟩ := hP p hp
    apply Finset.mem_filter.mpr
    refine ⟨mem_Ioc_rpowFloor_iff.mpr ⟨?_,?_⟩,hprime⟩
    · exact (Real.rpow_lt_rpow_of_exponent_lt hNr hL).trans_le hpl
    · exact hpr.trans (Real.rpow_le_rpow_of_exponent_le hNr.le hR.le)
  exact (hM j P hsub).trans
    (add_le_add_left (div_le_div_of_nonneg_right hW ha.le) eps)

#print axioms enclosing_mesh
#print axioms all_subsets_uniform
#print axioms closed_intervals_uniform
end
end ImbalancedChen.F076V4MeshCover
