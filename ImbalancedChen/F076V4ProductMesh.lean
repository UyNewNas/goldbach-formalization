import ImbalancedChen.F076V4MeshSigns
import Mathlib.Tactic

/-! F076.mass.domain: disjoint half-open fixed product mesh.
The one-dimensional cells use the Mertens (l,r] convention.
The lower edge is shifted by h so the closed source lower endpoint
is covered without counting it twice. -/
namespace ImbalancedChen.F076V4ProductMesh
open F076V4MeshSigns
open scoped BigOperators
noncomputable section

def upper (a h : ℝ) (j : ℕ) : ℝ := a+h*(j:ℝ)
def lower (a h : ℝ) (j : ℕ) : ℝ := upper a h j-h
def inCell (a h : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  lower a h j < x ∧ x ≤ upper a h j

theorem cell_width (a h : ℝ) (j : ℕ) :
    upper a h j-lower a h j=h := by
  unfold lower
  ring

theorem cell_unique {a h x : ℝ} {i j : ℕ} (hh : 0<h)
    (hi : inCell a h i x) (hj : inCell a h j x) : i=j := by
  unfold inCell lower upper at hi hj
  rcases lt_trichotomy i j with hij | he | hji
  · have hhij : (i:ℝ)+1≤(j:ℝ) := by
      exact_mod_cast (show i + 1 ≤ j by omega)
    have hm := mul_le_mul_of_nonneg_left hhij hh.le
    exfalso
    nlinarith only [hi.2,hj.1,hm]
  · exact he
  · have hhji : (j:ℝ)+1≤(i:ℝ) := by
      exact_mod_cast (show j + 1 ≤ i by omega)
    have hm := mul_le_mul_of_nonneg_left hhji hh.le
    exfalso
    nlinarith only [hj.2,hi.1,hm]

/-- One finite grid covers the entire closed compact source interval.
No grid choice depends on the arithmetic target N. -/
theorem finite_cover {a b h : ℝ} (hh : 0<h) :
    ∃ n : ℕ, ∀ x : ℝ, a≤x → x≤b →
      ∃! j : Fin n, inCell a h j.val x := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/h+1)
  refine ⟨n,?_⟩
  intro x hax hxb
  let j := Nat.ceil ((x-a)/h)
  have hq : 0≤(x-a)/h := div_nonneg (sub_nonneg.mpr hax) hh.le
  have h1 : (x-a)/h≤(j:ℝ) := Nat.le_ceil _
  have h2 : (j:ℝ)<(x-a)/h+1 := Nat.ceil_lt_add_one hq
  have h3 : (x-a)/h≤(b-a)/h :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxb a) hh.le
  have hjn : j<n := by
    exact_mod_cast (show (j:ℝ)<(n:ℝ) by linarith)
  have hmul1 := (div_le_iff₀ hh).mp h1
  have hmul2 := mul_lt_mul_of_pos_right h2 hh
  have he : ((x-a)/h+1)*h=x-a+h := by
    field_simp [hh.ne']
  rw [he] at hmul2
  let J : Fin n := ⟨j,hjn⟩
  have hc : inCell a h J.val x := by
    change a+h*(j:ℝ)-h<x ∧ x≤a+h*(j:ℝ)
    constructor <;> nlinarith only [hmul1,hmul2]
  refine ⟨J,hc,?_⟩
  intro k hk
  exact Fin.ext (cell_unique hh hk hc)

def inBox {I : Type*} {n : ℕ} (a h : ℝ)
    (j : I → Fin n) (x : I → ℝ) : Prop :=
  ∀ i,inCell a h (j i).val (x i)

/-- The product mesh retains ordered coordinates and a unique cell
for every source point, even when several coordinates are equal. -/
theorem product_cover {I : Type*} (a b h : ℝ) (hh : 0<h) :
    ∃ n : ℕ, ∀ x : I → ℝ, (∀ i,a≤x i ∧ x i≤b) →
      ∃! j : I → Fin n,inBox a h j x := by
  classical
  obtain ⟨n,hn⟩ := finite_cover (a:=a) (b:=b) hh
  refine ⟨n,?_⟩
  intro x hx
  choose j hj using fun i => (hn (x i) (hx i).1 (hx i).2).exists
  refine ⟨j,hj,?_⟩
  intro k hk
  funext i
  exact Fin.ext (cell_unique hh (hk i) (hj i))

theorem box_center_distance {I : Type*} {n : ℕ}
    (a h : ℝ) (j : I → Fin n) (x : I → ℝ)
    (hx : inBox a h j x) :
    ∀ i,|upper a h (j i).val-x i|≤h := by
  intro i
  obtain ⟨hl,hr⟩ := hx i
  unfold lower at hl
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  linarith

/-- A wall that is constant is always resolved, including b=0. -/
def resolved {I : Type*} [Fintype I] (c : I → ℝ)
    (b h : ℝ) (x : I → ℝ) : Prop :=
  (∀ i,c i=0) ∨ radius c h<affineValue c b x ∨
    affineValue c b x< -radius c h

theorem resolved_sign {I : Type*} [Fintype I]
    (c x y : I → ℝ) (b h : ℝ) (hxy : ∀ i,|x i-y i|≤h)
    (hr : resolved c b h x) :
    (affineValue c b x<0 ↔ affineValue c b y<0) ∧
    (affineValue c b x=0 ↔ affineValue c b y=0) ∧
    (0<affineValue c b x ↔ 0<affineValue c b y) := by
  rcases hr with hc | hp | hn
  · simp only [constant_wall c x b hc,constant_wall c y b hc,iff_self,and_self]
  · have hy := stable_positive c x y b h hxy hp
    have hrad : 0≤radius c h := by
      have hd := affine_difference_le c x y b h hxy
      exact (abs_nonneg _).trans hd
    have hx : 0<affineValue c b x := hrad.trans_lt hp
    simp [hx,hy,not_lt_of_ge hx.le,not_lt_of_ge hy.le,hx.ne',hy.ne']
  · have hy := stable_negative c x y b h hxy hn
    have hrad : 0≤radius c h :=
      (abs_nonneg _).trans (affine_difference_le c x y b h hxy)
    have hx : affineValue c b x<0 := by linarith
    simp [hx,hy,hx.ne,hy.ne,not_lt_of_ge hx.le,not_lt_of_ge hy.le]

/-- All original wall signs are resolved simultaneously, or a
particular nonconstant wall pays the entire ambiguous cell. -/
theorem multiwall_box {I W : Type*} [Fintype I] {n : ℕ}
    (walls : Finset W) (c : W → I → ℝ) (b : W → ℝ)
    (a h : ℝ) (j : I → Fin n) :
    (∀ w ∈ walls,∀ x : I → ℝ,inBox a h j x →
      (affineValue (c w) (b w) (fun i => upper a h (j i).val)<0 ↔
        affineValue (c w) (b w) x<0) ∧
      (affineValue (c w) (b w) (fun i => upper a h (j i).val)=0 ↔
        affineValue (c w) (b w) x=0) ∧
      (0<affineValue (c w) (b w) (fun i => upper a h (j i).val) ↔
        0<affineValue (c w) (b w) x)) ∨
    (∃ w ∈ walls,(∃ i,c w i≠0) ∧
      ∀ x : I → ℝ,inBox a h j x →
        |affineValue (c w) (b w) x|≤2*radius (c w) h) := by
  classical
  let y : I → ℝ := fun i => upper a h (j i).val
  by_cases hr : ∀ w ∈ walls,resolved (c w) (b w) h y
  · left
    intro w hw x hx
    exact resolved_sign (c w) y x (b w) h
      (box_center_distance a h j x hx) (hr w hw)
  · right
    push Not at hr
    obtain ⟨w,hw,hn⟩ := hr
    rcases classify_box (c w) y (b w) h with hc | hp | hneg | hamb
    · exact (hn (Or.inl hc)).elim
    · exact (hn (Or.inr (Or.inl hp))).elim
    · exact (hn (Or.inr (Or.inr hneg))).elim
    · exact ⟨w,hw,hamb.1,fun x hx =>
        ambiguous_box_strip (c w) y x (b w) h
          (box_center_distance a h j x hx) hamb.2⟩

#print axioms finite_cover
#print axioms product_cover
#print axioms resolved_sign
#print axioms multiwall_box
end
end ImbalancedChen.F076V4ProductMesh
