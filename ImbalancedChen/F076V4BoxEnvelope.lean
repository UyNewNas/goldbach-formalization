import ImbalancedChen.F076V4ProductMesh
import ImbalancedChen.F076V4DomainKernel

/-! F076.mass.domain: fixed coefficient pieces encoded by the signs of
their finite original affine wall collection. The clipped residual
agrees with the actual residual on every admitted point. A branch
coefficient is zero outside its support. The actual manuscript wall
and coefficient binding is a separate obligation. -/
namespace ImbalancedChen.F076V4BoxEnvelope
open F076V4MeshSigns F076V4ProductMesh F076V4DomainKernel
open scoped BigOperators
noncomputable section

def signCode (x : ℝ) : ℤ := if x<0 then -1 else if x=0 then 0 else 1

theorem signCode_eq {x y : ℝ} (hn : x<0 ↔ y<0) (he : x=0 ↔ y=0) :
    signCode x=signCode y := by
  simp only [signCode,hn,he]

def signature {I W : Type*} [Fintype I] (c : W → I → ℝ)
    (b : W → ℝ) (x : I → ℝ) : W → ℤ :=
  fun w => signCode (affineValue (c w) (b w) x)

def clippedResidual {I : Type*} [Fintype I] (ell lam : ℝ)
    (x : I → ℝ) : ℝ := max ell (lam-∑ i,x i)

def kernel {I W : Type*} [Fintype I] (c : W → I → ℝ)
    (b : W → ℝ) (sigma : (W → ℤ) → ℝ) (ell lam : ℝ)
    (x : I → ℝ) : ℝ :=
  sigma (signature c b x)/clippedResidual ell lam x

theorem clip_eq {I : Type*} [Fintype I] (ell lam : ℝ) (x : I → ℝ)
    (hx : ell≤lam-∑ i,x i) :
    clippedResidual ell lam x=lam-∑ i,x i := max_eq_right hx

theorem max_difference_le {ell u v d : ℝ} (hd : |u-v|≤d) :
    |max ell u-max ell v|≤d := by
  have hd0 := (abs_nonneg _).trans hd
  have h := abs_le.mp hd
  apply abs_le.mpr
  constructor
  · have h1 : max ell v≤max ell u+d := by
      apply max_le
      · linarith [le_max_left ell u]
      · linarith [le_max_right ell u]
    linarith
  · have h1 : max ell u≤max ell v+d := by
      apply max_le
      · linarith [le_max_left ell v]
      · linarith [le_max_right ell v]
    linarith

theorem kernel_bounds {I W : Type*} [Fintype I] (c : W → I → ℝ)
    (b : W → ℝ) (sigma : (W → ℤ) → ℝ) (ell lam S : ℝ)
    (hell : 0<ell) (hs : ∀ s,0≤sigma s ∧ sigma s≤S) (x : I → ℝ) :
    0≤kernel c b sigma ell lam x ∧ kernel c b sigma ell lam x≤S/ell := by
  have hl : ell≤clippedResidual ell lam x := le_max_left _ _
  have hlp := hell.trans_le hl
  have h := hs (signature c b x)
  unfold kernel
  exact ⟨div_nonneg h.1 hlp.le,
    (div_le_div_of_nonneg_right h.2 hlp.le).trans
      (div_le_div_of_nonneg_left (h.1.trans h.2) hell hl)⟩

theorem kernel_same_signature {I W : Type*} [Fintype I]
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (ell lam S h : ℝ) (x y : I → ℝ)
    (hell : 0<ell) (hs : ∀ s,0≤sigma s ∧ sigma s≤S)
    (hxy : ∀ i,|x i-y i|≤h) (he : signature c b x=signature c b y) :
    |kernel c b sigma ell lam x-kernel c b sigma ell lam y|≤
      S*((Fintype.card I:ℝ)*h)/ell^2 := by
  have hd := residual_oscillation (Finset.univ : Finset I) x y lam h
    (fun i _ => hxy i)
  have hd' : |clippedResidual ell lam x-clippedResidual ell lam y|≤
      (Fintype.card I:ℝ)*h := by
    apply max_difference_le
    simpa using hd
  unfold kernel
  rw [he]
  exact kernel_oscillation hell (le_max_left _ _) (le_max_left _ _)
    (hs (signature c b y)).1 (hs (signature c b y)).2 hd'

/-- On a stable box use one coefficient signature and a common clipped
kernel error. Otherwise use the full positive bound. No coefficient
is averaged across a genuine sign discontinuity. -/
def good {I W : Type*} [Fintype I] (c : W → I → ℝ)
    (b : W → ℝ) (h : ℝ) (y : I → ℝ) : Prop :=
  ∀ w,resolved (c w) (b w) h y

noncomputable instance goodDecidable {I W : Type*} [Fintype I]
    (c : W → I → ℝ) (b : W → ℝ) (h : ℝ) (y : I → ℝ) :
    Decidable (good c b h y) := Classical.propDecidable _

def lowerWeight {I W : Type*} [Fintype I] (c : W → I → ℝ)
    (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (ell lam S h : ℝ) (y : I → ℝ) : ℝ :=
  if good c b h y then max 0 (kernel c b sigma ell lam y -
    S*((Fintype.card I:ℝ)*h)/ell^2) else 0

def upperWeight {I W : Type*} [Fintype I] (c : W → I → ℝ)
    (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (ell lam S h : ℝ) (y : I → ℝ) : ℝ :=
  if good c b h y then kernel c b sigma ell lam y +
    S*((Fintype.card I:ℝ)*h)/ell^2 else S/ell

theorem envelope_pointwise {I W : Type*} [Fintype I]
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (ell lam S h : ℝ) (x y : I → ℝ) (hell : 0<ell)
    (hs : ∀ s,0≤sigma s ∧ sigma s≤S)
    (hxy : ∀ i,|y i-x i|≤h) :
    0≤lowerWeight c b sigma ell lam S h y ∧
    lowerWeight c b sigma ell lam S h y≤kernel c b sigma ell lam x ∧
    kernel c b sigma ell lam x≤upperWeight c b sigma ell lam S h y := by
  classical
  have hb := kernel_bounds c b sigma ell lam S hell hs x
  by_cases hg : good c b h y
  · have he : signature c b y=signature c b x := by
      funext w
      have hr := resolved_sign (c w) y x (b w) h hxy (hg w)
      exact signCode_eq hr.1 hr.2.1
    have hd := abs_le.mp (kernel_same_signature c b sigma ell lam S h
      y x hell hs hxy he)
    simp only [lowerWeight,upperWeight,if_pos hg]
    exact ⟨le_max_left _ _,max_le hb.1 (by linarith [hd.2]),by linarith [hd.1]⟩
  · simp only [lowerWeight,upperWeight,if_neg hg]
    exact ⟨le_rfl,hb⟩

theorem envelope_gap {I W : Type*} [Fintype I]
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (ell lam S h : ℝ) (y : I → ℝ) :
    upperWeight c b sigma ell lam S h y-lowerWeight c b sigma ell lam S h y ≤
      if good c b h y then 2*(S*((Fintype.card I:ℝ)*h)/ell^2) else S/ell := by
  classical
  by_cases hg : good c b h y
  · simp only [lowerWeight,upperWeight,if_pos hg]
    linarith [le_max_right (0:ℝ) (kernel c b sigma ell lam y -
      S*((Fintype.card I:ℝ)*h)/ell^2)]
  · simp [lowerWeight,upperWeight,hg]

#print axioms kernel_same_signature
#print axioms envelope_pointwise
#print axioms envelope_gap
end
end ImbalancedChen.F076V4BoxEnvelope
