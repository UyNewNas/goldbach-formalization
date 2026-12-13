import Mathlib.Tactic

/-! F081.1: doubled scalar band-count inequality with complete Gamma5.
Actual labelled tuple multiplicity and exceptional estimates remain separate. -/
namespace ImbalancedChen.F081V4BandWeight

def pp (x : ℤ) : ℤ := max x 0

def rhs2 (a b c d : ℤ) : ℤ :=
  2*(4+(if a=0 then 1 else 0)-(a+b+c+d)-(a+b)-(a+b+c)) +
  (a+b)*(a+b-1) + 2*a*c + 2*pp (a-1) +
  2*(if 1≤a then b else 0) +
  2*(if a=0 then pp (b+c-2) else 0) +
  2*(if a=0 ∧ 2≤b then c+d else 0) +
  2*(if a=0 ∧ b=1 then pp (c-1) else 0) +
  2*(if 2≤a then d else 0) +
  2*(if a=1 ∧ 1≤b then c+d else 0) +
  2*(if a=1 ∧ b=0 then pp (c+d-1) else 0) +
  2*(if a=0 ∧ b=1 ∧ 1≤c then d else 0) +
  2*(if a=0 ∧ b=0 then pp (c-3) else 0) +
  2*(if a=0 ∧ b=0 ∧ 3≤c then d else 0) +
  2*(if a=0 ∧ b=0 ∧ c=2 then pp (d-1) else 0) +
  2*(if a=0 ∧ b=1 ∧ c=0 then pp (d-2) else 0) +
  2*(if a=0 ∧ b=0 ∧ c=1 then pp (d-3) else 0) +
  2*(if a=0 ∧ b=0 ∧ c=0 then pp (d-5) else 0)

private theorem consecutive_nonneg (x : ℤ) (hx : 0≤x) : 0≤x*(x-1) := by
  by_cases h : 1≤x
  · exact mul_nonneg hx (by omega)
  · have : x=0 := by omega
    simp [this]

theorem band_weight (a b c d : ℤ) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hd : 0≤d) :
    10*(if a=0 ∧ b=0 ∧ c=0 ∧ d=0 then 1 else 0) ≤ rhs2 a b c d := by
  rcases (show a=0 ∨ a=1 ∨ 2≤a by omega) with rfl | rfl | ha2
  · rcases (show b=0 ∨ b=1 ∨ 2≤b by omega) with rfl | rfl | hb2
    · rcases (show c=0 ∨ c=1 ∨ c=2 ∨ 3≤c by omega) with rfl | rfl | rfl | hc3
      · simp [rhs2,pp]; omega
      · simp [rhs2,pp]; omega
      · simp [rhs2,pp]; omega
      · have hc0 : c≠0 := by omega
        have hc1 : c≠1 := by omega
        have hc' : c≠2 := by omega
        simp [rhs2,pp,hc3,hc0,hc1,hc', max_eq_left (show 0≤c-2 by omega),max_eq_left (show 0≤c-3 by omega)]
        omega
    · rcases (show c=0 ∨ 1≤c by omega) with rfl | hc1
      · simp [rhs2,pp]; omega
      · have hc0 : c≠0 := by omega
        simp [rhs2,pp,hc0,hc1]
        omega
    · have hb0 : b≠0 := by omega
      have hb1 : b≠1 := by omega
      have hpos : 0≤b+c-2 := by omega
      have hp := consecutive_nonneg (b-2) (by omega)
      simp [rhs2,pp,hb0,hb1,hb2,max_eq_left hpos]
      nlinarith only [hp]
  · rcases (show b=0 ∨ 1≤b by omega) with rfl | hb1
    · simp [rhs2,pp]; omega
    · have hb0 : b≠0 := by omega
      have hp := consecutive_nonneg (b-1) (by omega)
      simp [rhs2,pp,hb0,hb1]
      nlinarith only [hp]
  · have ha0 : a≠0 := by omega
    have ha1 : a≠1 := by omega
    have haone : 1≤a := by omega
    have hp := consecutive_nonneg (a+b-2) (by omega)
    have hq : 0≤(a-2)*c := mul_nonneg (by omega) hc
    simp [rhs2,pp,ha0,ha1,ha2,haone,max_eq_left (show 0≤a-1 by omega)]
    nlinarith only [hp,hq]

theorem D5_partition {u v a0 a2 : ℝ}
    (h : a0<u ∧ u<v ∧ v<a2) :
    (a0<u ∧ u<v ∧ v<a2 ∧ v+2*u<1) ∨
    (a0<u ∧ u<v ∧ v<a2 ∧ 1≤v+2*u) := by
  rcases lt_or_ge (v+2*u) 1 with ht | ht
  · exact Or.inl ⟨h.1,h.2.1,h.2.2,ht⟩
  · exact Or.inr ⟨h.1,h.2.1,h.2.2,ht⟩

/-- Signed combination: bad D5 and unit surfaces enter only the paid base.
All errors here are in absolute count units. -/
theorem weighted_w2 {Phi lead neg good bad switched A L B U V C H h P theta
    eL eN eG eB eS eW : ℝ}
    (hw : 5*Phi ≤ lead-neg+good+bad+switched+eW)
    (hl : lead ≤ (L-H)*theta+eL)
    (hn : (B+h)*theta-eN ≤ neg)
    (hg : good ≤ (U-P)*theta+eG)
    (hb : bad ≤ V*theta+eB)
    (hs : switched ≤ C*theta+eS) :
    Phi ≤ (A-(5*A-L+B-U-V-C)/5-(H+h+P)/5)*theta+
      (eL+eN+eG+eB+eS+eW)/5 := by
  nlinarith only [hw,hl,hn,hg,hb,hs]

#print axioms band_weight
#print axioms D5_partition
#print axioms weighted_w2
end ImbalancedChen.F081V4BandWeight
