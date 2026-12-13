import Mathlib.Tactic

/-! F076.mass.domain: the actual finite affine-wall fibre reduction.
A nonzero coefficient selects one free prime slot. The uniform interval
price is a separate consequence of the pinned Mertens theorem on a
fixed finite positive mesh; it is not a new external input. -/
namespace ImbalancedChen.F076V4AffineWall

open scoped BigOperators
noncomputable section

def fibreCenter (c b : ℝ) : ℝ := -b/c

theorem affine_fibre_iff {c b x eta : ℝ} (hc : c ≠ 0) :
    |c*x+b| ≤ eta ↔ |x-fibreCenter c b| ≤ eta/|c| := by
  have he : c*(x-fibreCenter c b)=c*x+b := by
    unfold fibreCenter
    field_simp [hc]; ring
  have hp : 0 < |c| := abs_pos.mpr hc
  rw [← he,abs_mul,le_div_iff₀ hp]
  rw [mul_comm (abs c)]

theorem fibre_in_interval {c b x eta : ℝ} (hc : c ≠ 0)
    (h : |c*x+b|≤eta) :
    fibreCenter c b-eta/|c|≤x ∧ x≤fibreCenter c b+eta/|c| := by
  have hh := (affine_fibre_iff hc).mp h
  rw [abs_le] at hh
  constructor
  · have h := add_le_add_right hh.1 (fibreCenter c b)
    simpa [sub_eq_add_neg, add_comm] using h
  · have h := add_le_add_right hh.2 (fibreCenter c b)
    simpa [sub_add_cancel, add_comm] using h

theorem interval_width (c b eta : ℝ) :
    (fibreCenter c b+eta/|c|)-(fibreCenter c b-eta/|c|)=2*eta/|c| := by
  ring

/-- Mesh boxes meeting a true wall lie in the enlarged thin strip.
No bound of this kind discards a wall whose coefficient vector vanishes. -/
theorem wall_oscillation {I : Type*} [Fintype I]
    (a x y : I → ℝ) (b h eta : ℝ) (_hh : 0≤h)
    (hxy : ∀ i, |x i-y i|≤h)
    (hx : |b+∑ i,a i*x i|≤eta) :
    |b+∑ i,a i*y i|≤eta+h*∑ i,|a i| := by
  have hd : ∀ i, |a i*(y i-x i)|≤h*|a i| := by
    intro i
    rw [abs_mul,abs_sub_comm (y i) (x i),mul_comm h]
    exact mul_le_mul_of_nonneg_left (hxy i) (abs_nonneg _)
  have hsum : |∑ i,a i*(y i-x i)|≤h*∑ i,|a i| := by
    calc
      _ ≤ ∑ i,|a i*(y i-x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i,h*|a i| := Finset.sum_le_sum fun i _ => hd i
      _ = _ := by rw [Finset.mul_sum]
  have he : b+∑ i,a i*y i=(b+∑ i,a i*x i)+∑ i,a i*(y i-x i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hx hsum)

/-- Finite positive fibre estimate, preserving the weight of each original
label. The actual inner sum is a filtered prime sum, with no deduplication
of the outer labels. -/
theorem fibre_sum_bound {I J : Type*} (outer : Finset I) (inner : I → Finset J)
    (W : I → ℝ) (w : I → J → ℝ) (x : I → J → ℝ)
    (c eta price : ℝ) (b : I → ℝ) (hc : c ≠ 0)
    (hW : ∀ i ∈ outer, 0≤W i) (hw : ∀ i ∈ outer, ∀ j ∈ inner i,0≤w i j)
    (hinterval : ∀ i ∈ outer,
      (∑ j ∈ (inner i).filter (fun j => fibreCenter c (b i)-eta/|c|≤x i j ∧
        x i j≤fibreCenter c (b i)+eta/|c|),w i j)≤price) :
    (∑ i ∈ outer, W i*(∑ j ∈ (inner i).filter
        (fun j => |c*x i j+b i|≤eta), w i j))≤price*(∑ i ∈ outer,W i) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hsub : (inner i).filter (fun j => |c*x i j+b i|≤eta) ⊆
      (inner i).filter (fun j => fibreCenter c (b i)-eta/|c|≤x i j ∧
        x i j≤fibreCenter c (b i)+eta/|c|) := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj1,fibre_in_interval hc hj2⟩
  have hs : (∑ j ∈ (inner i).filter (fun j => |c*x i j+b i|≤eta),w i j)≤
      ∑ j ∈ (inner i).filter (fun j => fibreCenter c (b i)-eta/|c|≤x i j ∧
        x i j≤fibreCenter c (b i)+eta/|c|),w i j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro j hj _
    exact hw i hi j (Finset.mem_filter.mp hj).1
  calc
    _ ≤ W i*price := mul_le_mul_of_nonneg_left (hs.trans (hinterval i hi)) (hW i hi)
    _ = price*W i := mul_comm _ _

/-- One fixed enclosing Mertens interval of length at most h has logarithmic
mass at most h/a on the compact positive exponent region. -/
theorem log_interval_price {a l r h : ℝ}
    (ha : 0<a) (hal : a≤l) (hlr : l≤r) (hwidth : r-l≤h) :
    Real.log (r/l)≤h/a := by
  have hl : 0<l := ha.trans_le hal
  have hr : 0<r := hl.trans_le hlr
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr hl)
  have he : r/l-1=(r-l)/l := by field_simp [hl.ne']
  rw [he] at hlog
  exact hlog.trans ((div_le_div_of_nonneg_left (sub_nonneg.mpr hlr) ha hal).trans
    (div_le_div_of_nonneg_right hwidth ha.le))

#print axioms affine_fibre_iff
#print axioms wall_oscillation
#print axioms fibre_sum_bound
#print axioms log_interval_price
end
end ImbalancedChen.F076V4AffineWall
