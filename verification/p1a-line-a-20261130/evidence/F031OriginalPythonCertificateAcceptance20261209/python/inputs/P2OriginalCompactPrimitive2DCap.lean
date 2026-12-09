import ImbalancedChen.P2OriginalCompactPrimitive2DPaired

/-! Certificate for the actual planes emitted by certify_compact_2d.py::pieces.
For a selected tent, check the affine difference against BOTH original
tent lines at the signed extreme corner. This checks the exact emitted
plane, including a chord across mu, without reimplementing hull optimization.
The cap and physical old/new arguments are the original manuscript ones. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DCap
open Set
noncomputable section

structure Rect where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ
  z0 : ℚ
  z1 : ℚ

structure Plane where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def value (p : Plane) (x y z : ℝ) : ℝ :=
  (p.a:ℝ)+(p.b:ℝ)*x+(p.c:ℝ)*y+(p.d:ℝ)*z

def difference (p q : Plane) : Plane :=
  ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩

def hiTerm (k l h : ℚ) : ℚ := k*(if 0≤k then h else l)
def loTerm (k l h : ℚ) : ℚ := k*(if 0≤k then l else h)

def upper (R : Rect) (p : Plane) : ℚ :=
  p.a+hiTerm p.b R.x0 R.x1+hiTerm p.c R.y0 R.y1+hiTerm p.d R.z0 R.z1

def capMin (R : Rect) (p : Plane) : ℚ :=
  p.a+loTerm p.b R.x0 R.x1+loTerm p.c R.y0 R.y1

def inRect (R : Rect) (x y z : ℝ) : Prop :=
  x∈Icc (R.x0:ℝ) (R.x1:ℝ) ∧ y∈Icc (R.y0:ℝ) (R.y1:ℝ) ∧
    z∈Icc (R.z0:ℝ) (R.z1:ℝ)

private theorem hiTerm_sound (k l h : ℚ) {x : ℝ}
    (hx : x∈Icc (l:ℝ) (h:ℝ)) : (k:ℝ)*x≤(hiTerm k l h:ℝ) := by
  by_cases hk : 0≤k
  · have hkR : 0≤(k:ℝ) := by exact_mod_cast hk
    simpa only [hiTerm,if_pos hk,Rat.cast_mul] using mul_le_mul_of_nonneg_left hx.2 hkR
  · have hkR : (k:ℝ)≤0 := by exact_mod_cast le_of_not_ge hk
    simpa only [hiTerm,if_neg hk,Rat.cast_mul] using mul_le_mul_of_nonpos_left hx.1 hkR

private theorem loTerm_sound (k l h : ℚ) {x : ℝ}
    (hx : x∈Icc (l:ℝ) (h:ℝ)) : (loTerm k l h:ℝ)≤(k:ℝ)*x := by
  by_cases hk : 0≤k
  · have hkR : 0≤(k:ℝ) := by exact_mod_cast hk
    simpa only [loTerm,if_pos hk,Rat.cast_mul] using mul_le_mul_of_nonneg_left hx.1 hkR
  · have hkR : (k:ℝ)≤0 := by exact_mod_cast le_of_not_ge hk
    simpa only [loTerm,if_neg hk,Rat.cast_mul] using mul_le_mul_of_nonpos_left hx.2 hkR

theorem upper_sound (R : Rect) (p : Plane) {x y z : ℝ}
    (h : inRect R x y z) : value p x y z≤(upper R p:ℝ) := by
  unfold value upper
  push_cast
  linarith only [hiTerm_sound p.b R.x0 R.x1 h.1,
    hiTerm_sound p.c R.y0 R.y1 h.2.1,hiTerm_sound p.d R.z0 R.z1 h.2.2]

theorem capMin_sound (R : Rect) (p : Plane) {x y z : ℝ}
    (h : inRect R x y z) : (capMin R p:ℝ)+(p.d:ℝ)*z≤value p x y z := by
  unfold value capMin
  push_cast
  linarith only [loTerm_sound p.b R.x0 R.x1 h.1,
    loTerm_sound p.c R.y0 R.y1 h.2.1]

private theorem difference_sound (R : Rect) (p q : Plane) {x y z : ℝ}
    (h : inRect R x y z) (hc : upper R (difference p q)≤0) :
    value p x y z≤value q x y z := by
  have hu := upper_sound R (difference p q) h
  have hcR : (upper R (difference p q):ℝ)≤0 := by exact_mod_cast hc
  have he : value (difference p q) x y z=value p x y z-value q x y z := by
    unfold value difference
    push_cast
    ring
  linarith only [hu,hcR,he]

inductive Tent where
  | x | y | xy | xz | yz | xyz
  deriving DecidableEq, Repr

def bits : Tent → ℚ × ℚ × ℚ
  | .x => (1,0,0)
  | .y => (0,1,0)
  | .xy => (1,1,0)
  | .xz => (1,0,1)
  | .yz => (0,1,1)
  | .xyz => (1,1,1)

def sum (s : Tent) (x y z : ℝ) : ℝ :=
  match s with
  | .x => x | .y => y | .xy => x+y
  | .xz => x+z | .yz => y+z | .xyz => x+y+z

def rise (s : Tent) : Plane :=
  ⟨1/2,(bits s).1/2,(bits s).2.1/2,(bits s).2.2/2⟩

def fall (s : Tent) : Plane :=
  ⟨57/64,-3/2*(bits s).1,-3/2*(bits s).2.1,-3/2*(bits s).2.2⟩

def basePlane : Plane := ⟨153/256,0,0,-3/8⟩

private theorem rise_value (s : Tent) (x y z : ℝ) :
    value (rise s) x y z=VariableEnvelope.A (sum s x y z) := by
  cases s <;> norm_num [value,rise,bits,sum,VariableEnvelope.A] <;> ring

private theorem fall_value (s : Tent) (x y z : ℝ) :
    value (fall s) x y z=VariableEnvelope.C (sum s x y z) := by
  cases s <;> norm_num [value,fall,bits,sum,VariableEnvelope.C] <;> ring

private theorem base_value (x y z : ℝ) :
    value basePlane x y z=VariableEnvelope.B z := by
  norm_num [value,basePlane,VariableEnvelope.B,VariableEnvelope.cap]
  ring

/-- The same six summands as the original producer; the redundant y term
is dominated by x on the ordered below-mu domain. -/
private theorem tent_le_six (s : Tent) {x y z : ℝ}
    (ho : VariableEnvelope.Ordered x y z) :
    VariableEnvelope.v (sum s x y z)≤VariableEnvelope.six x y z := by
  cases s with
  | x => exact VariableEnvelope.v_le_six x y z
  | y =>
      have hy := ho.2.2.1.trans ho.2.2.2
      have hh : VariableEnvelope.v y≤VariableEnvelope.v x := by
        rw [VariableEnvelope.v_eq_A hy,VariableEnvelope.v_eq_A ho.2.2.2]
        unfold VariableEnvelope.A
        linarith [ho.2.2.1]
      exact hh.trans (VariableEnvelope.v_le_six x y z)
  | xy => exact le_max_of_le_right (le_max_left _ _)
  | xyz => exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  | xz => exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  | yz => exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))

inductive Witness where
  | tent (s : Tent)
  | base
  | above
  deriving DecidableEq, Repr

/-- Exact rational check on the original selected plane. In the above-mu
case both the diagonal constant and the falling x line are tested against
the same falling x branch. No numerical integral bound is assumed. -/
def sourceGate (R : Rect) (p : Plane) : Witness → Prop
  | .tent s => R.x1≤25/128 ∧ upper R (difference p (rise s))≤0 ∧
      upper R (difference p (fall s))≤0
  | .base => R.x1≤25/128 ∧ upper R (difference p basePlane)≤0
  | .above => 25/128≤R.x0 ∧ upper R (difference p (fall .x))≤0

instance (R : Rect) (p : Plane) (w : Witness) : Decidable (sourceGate R p w) := by
  cases w <;> unfold sourceGate <;> infer_instance

def check (R : Rect) (p : Plane) (w : Witness) : Bool :=
  decide (p.b≤1 ∧ p.c≤1 ∧ upper R p≤299/500 ∧ sourceGate R p w)

/-- This directly validates the manuscript's cap on its actual ordered
domain, including x=mu (the original above-mu choice may start there). -/
theorem cap_sound (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) {x y z : ℝ} (hr : inRect R x y z)
    (hz : 0≤z) (hzy : z≤y) (hyx : y≤x) :
    value p x y z≤actualExtendedThirdBufferedCap 0 x y z := by
  have hg := of_decide_eq_true hw
  have htheta : (upper R p:ℝ)≤thirdPrefixTheta := by
    unfold thirdPrefixTheta
    have h : (upper R p:ℝ)≤((299/500:ℚ):ℝ) := by exact_mod_cast hg.2.2.1
    norm_num at h
    exact h
  have hroot := (upper_sound R p hr).trans htheta
  unfold actualExtendedThirdBufferedCap thirdPrefixBufferedCap
  simp only [mul_zero,sub_zero]
  apply le_min hroot
  cases w with
  | tent s =>
    have hs : R.x1≤25/128 ∧ upper R (difference p (rise s))≤0 ∧
        upper R (difference p (fall s))≤0 := hg.2.2.2
    have hxmu : x≤VariableEnvelope.mu := hr.1.2.trans (by
      unfold VariableEnvelope.mu
      have h : (R.x1:ℝ)≤((25/128:ℚ):ℝ) := by exact_mod_cast hs.1
      norm_num at h
      exact h)
    have ho : VariableEnvelope.Ordered x y z := ⟨hz,hzy,hyx,hxmu⟩
    rw [actualExtendedThirdEnvelope_eq_six ho]
    have hA := difference_sound R p (rise s) hr hs.2.1
    have hC := difference_sound R p (fall s) hr hs.2.2
    rw [rise_value] at hA
    rw [fall_value] at hC
    have hv : value p x y z≤VariableEnvelope.v (sum s x y z) := by
      rw [VariableEnvelope.v_eq_min]
      exact le_min hA hC
    exact hv.trans (tent_le_six s ho)
  | base =>
    have hs : R.x1≤25/128 ∧ upper R (difference p basePlane)≤0 := hg.2.2.2
    have hxmu : x≤VariableEnvelope.mu := hr.1.2.trans (by
      unfold VariableEnvelope.mu
      have h : (R.x1:ℝ)≤((25/128:ℚ):ℝ) := by exact_mod_cast hs.1
      norm_num at h
      exact h)
    have ho : VariableEnvelope.Ordered x y z := ⟨hz,hzy,hyx,hxmu⟩
    rw [actualExtendedThirdEnvelope_eq_six ho]
    have hb := difference_sound R p basePlane hr hs.2
    rw [base_value] at hb
    exact hb.trans (VariableEnvelope.B_le_six x y z)
  | above =>
    have hs : 25/128≤R.x0 ∧ upper R (difference p (fall .x))≤0 := hg.2.2.2
    have hxmu : VariableEnvelope.mu≤x := (show VariableEnvelope.mu≤(R.x0:ℝ) by
      unfold VariableEnvelope.mu
      have h : ((25/128:ℚ):ℝ)≤(R.x0:ℝ) := by exact_mod_cast hs.1
      norm_num at h
      exact h).trans hr.1.1
    have hf := difference_sound R p (fall .x) hr hs.2
    rw [fall_value] at hf
    change value p x y z≤VariableEnvelope.C x at hf
    rw [←VariableEnvelope.v_eq_C hxmu] at hf
    exact hf.trans (v_le_actualExtendedThirdEnvelope x y z)

/-- The exact original coefficients A0,C,B,D in box(). -/
def A0 (R : Rect) (p : Plane) : ℚ :=
  p.a+(p.b-1)*R.x1+(p.c-1)*R.y1
def C0 (p : Plane) : ℚ := p.d-1
def B0 (R : Rect) (p : Plane) : ℚ := 299/500-capMin R p
def D0 (p : Plane) : ℚ := -p.d

/-- Supplies the three actual argument inequalities needed by
pairedUpper_sound after r=1/z. All coefficients are the producer's, not
freely chosen upper-bound parameters. -/
theorem physical_arguments_sound (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) {x y z : ℝ} (hr : inRect R x y z)
    (hz : 0<z) (hzy : z≤y) (hyx : y≤x) :
    let s := (actualExtendedThirdBufferedCap 0 x y z-x-y-z)/z
    let t := (thirdPrefixTheta-x-y-z)/z
    (A0 R p:ℝ)*z⁻¹+(C0 p:ℝ)≤s ∧
      0≤(B0 R p:ℝ)*z⁻¹+(D0 p:ℝ) ∧
      t≤s+((B0 R p:ℝ)*z⁻¹+(D0 p:ℝ)) := by
  dsimp only
  have hg := of_decide_eq_true hw
  have hb : (p.b:ℝ)≤1 := by exact_mod_cast hg.1
  have hc : (p.c:ℝ)≤1 := by exact_mod_cast hg.2.1
  have hcap := cap_sound R p w hw hr hz.le hzy hyx
  have hmin := capMin_sound R p hr
  have ht : value p x y z≤thirdPrefixTheta := (upper_sound R p hr).trans (by
    unfold thirdPrefixTheta
    have h : (upper R p:ℝ)≤((299/500:ℚ):ℝ) := by exact_mod_cast hg.2.2.1
    norm_num at h
    exact h)
  have hbx := mul_le_mul_of_nonpos_left hr.1.2 (sub_nonpos.mpr hb)
  have hcy := mul_le_mul_of_nonpos_left hr.2.1.2 (sub_nonpos.mpr hc)
  have hold : (A0 R p:ℝ)+(C0 p:ℝ)*z≤actualExtendedThirdBufferedCap 0 x y z-x-y-z := by
    unfold A0 C0
    push_cast
    unfold value at hcap
    linarith only [hcap,hbx,hcy]
  have hgap : 0≤(B0 R p:ℝ)+(D0 p:ℝ)*z := by
    unfold B0 D0
    push_cast
    unfold thirdPrefixTheta at ht
    linarith only [hmin,ht]
  have hdiff : thirdPrefixTheta-actualExtendedThirdBufferedCap 0 x y z≤
      (B0 R p:ℝ)+(D0 p:ℝ)*z := by
    unfold B0 D0
    push_cast
    unfold thirdPrefixTheta
    linarith only [hmin,hcap]
  have he (a c : ℝ) : a*z⁻¹+c=(a+c*z)/z := by
    field_simp [hz.ne']
  simp only [he]
  refine ⟨div_le_div_of_nonneg_right hold hz.le,div_nonneg hgap hz.le,?_⟩
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ hz.le
  linarith only [hdiff]

end
end ImbalancedChen.P2OriginalCompactPrimitive2DCap

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCap.cap_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCap.physical_arguments_sound
