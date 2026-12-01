import ImbalancedChen.P3BWActualMediumAdmissible
import ImbalancedChen.Part3FactorFiberDivisor

/-! The manuscript's half-open modulus subdivision. The enclosing
factorCarrier is closed at its top endpoint, so the actual coefficient
must carry its unique half-open owner mask. Keep the SAME convolution,
residue and primitive mean in every box. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Only the modulus lengths and the three owner masks change. The
original source variables, interval, residue and alpha/beta stay fixed. -/
def MediumAtom.halfOpenModulusBox (d : MediumAtom) (i : ℕ × ℕ × ℕ) : MediumAtom :=
  { d with
    Q1 := ((2^i.1:ℕ):ℝ)
    Q2 := ((2^i.2.1:ℕ):ℝ)
    Q3 := ((2^i.2.2:ℕ):ℝ)
    gamma1 := fun q => if 0<q ∧ Nat.log2 q=i.1 then d.gamma1 q else 0
    gamma2 := fun q => if 0<q ∧ Nat.log2 q=i.2.1 then d.gamma2 q else 0
    gamma3 := fun q => if 0<q ∧ Nat.log2 q=i.2.2 then d.gamma3 q else 0 }

/-- F039 is exactly invariant, including the auxiliary-coprime mean.
The same family constants work for every new modulus box; there is no
new SW estimate indexed by the dyadic owner. -/
theorem uniformAuxiliarySW_halfOpenModulusBox
    {I J : Type*} (F : I → MediumAtom) (C0 : ℕ) (hF : UniformAuxiliarySW F C0)
    (r : J → I) (box : J → ℕ × ℕ × ℕ) (g1 g2 g3 : J → ℕ → ℂ) :
    UniformAuxiliarySW (fun j =>
      ({ F (r j) with gamma1 := g1 j, gamma2 := g2 j, gamma3 := g3 j }).halfOpenModulusBox (box j)) C0 := by
  intro A hA
  obtain ⟨C,hC,x0,hx0,hh⟩ := hF A hA
  exact ⟨C,hC,x0,hx0,fun j hj k q b hk hq hb => hh (r j) hj k q b hk hq hb⟩

private theorem owner_mem_factorCarrier {q k : ℕ} (hq : 0<q) (hk : Nat.log2 q=k) :
    q∈factorCarrier ((2^k:ℕ):ℝ) := by
  have h := (Nat.log2_eq_iff hq.ne').mp hk
  have htop : 2*((2^k:ℕ):ℝ)=((2^(k+1):ℕ):ℝ) := by
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  unfold factorCarrier
  rw [Nat.ceil_natCast,htop,Nat.floor_natCast]
  exact mem_Icc.mpr ⟨h.1,h.2.le⟩

/-- All exact ordered factor labels are preserved. A dyadic endpoint
2^(k+1) contributes to owner k+1, not to both adjacent closed carriers.
The source coefficients and all complex signs remain unmodified. -/
theorem MediumAtom.sum_halfOpenModulusBox_signedError (d : MediumAtom) (D : ℕ)
    (h1 : ∀ q, d.gamma1 q≠0 → 1≤q ∧ q≤D)
    (h2 : ∀ q, d.gamma2 q≠0 → 1≤q ∧ q≤D)
    (h3 : ∀ q, d.gamma3 q≠0 → 1≤q ∧ q≤D) :
    let J := range (Nat.log2 D+1)
    let I := Icc 1 D
    (∑ i∈J,∑ j∈J,∑ k∈J,(d.halfOpenModulusBox (i,j,k)).signedError) =
      ∑ a∈I,∑ b∈I,∑ c∈I,d.gamma1 a*d.gamma2 b*d.gamma3 c*d.discrepancy (a*b*c) := by
  intro J I
  let T := I ×ˢ (I ×ˢ I)
  let B := J ×ˢ (J ×ˢ J)
  let owner : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun t => (Nat.log2 t.1,Nat.log2 t.2.1,Nat.log2 t.2.2)
  let H : ℕ × ℕ × ℕ → ℂ :=
    fun t => d.complexFactorGamma t*d.discrepancy (complexFactorModulus t)
  have hidx {q : ℕ} (hq : q∈I) : Nat.log2 q∈J := by
    apply mem_range.mpr
    have hD : D≠0 := by have hh:=mem_Icc.mp hq; omega
    exact Nat.lt_succ_of_le ((Nat.le_log2 hD).mpr
      ((Nat.log2_self_le (by have hh:=mem_Icc.mp hq; omega)).trans (mem_Icc.mp hq).2))
  have howner (t : ℕ × ℕ × ℕ) (ht : t∈T) : owner t∈B := by
    obtain ⟨ha,hbc⟩ := mem_product.mp ht
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    exact mem_product.mpr ⟨hidx ha,mem_product.mpr ⟨hidx hb,hidx hc⟩⟩
  have hcell (i : ℕ × ℕ × ℕ) :
      (d.halfOpenModulusBox i).signedError =
        ∑ t∈T.filter (fun t => owner t=i),H t := by
    let a := d.halfOpenModulusBox i
    let R := T.filter (fun t => owner t=i)
    have hsub : R⊆a.complexFactorLabels := by
      intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂₃⟩ := mem_product.mp ht
      obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
      have h₁' := mem_Icc.mp h₁
      have h₂' := mem_Icc.mp h₂
      have h₃' := mem_Icc.mp h₃
      have hl₁ : Nat.log2 t.1=i.1 := congrArg Prod.fst he
      have hl₂ : Nat.log2 t.2.1=i.2.1 := congrArg (fun p => p.2.1) he
      have hl₃ : Nat.log2 t.2.2=i.2.2 := congrArg (fun p => p.2.2) he
      exact mem_product.mpr ⟨owner_mem_factorCarrier (by omega) hl₁,
        mem_product.mpr ⟨owner_mem_factorCarrier (by omega) hl₂,
          owner_mem_factorCarrier (by omega) hl₃⟩⟩
    have hzero (t : ℕ × ℕ × ℕ) (_ht : t∈a.complexFactorLabels) (hn : t∉R) :
        a.complexFactorGamma t*a.discrepancy (complexFactorModulus t)=0 := by
      by_contra h
      have hg : a.complexFactorGamma t≠0 := (mul_ne_zero_iff.mp h).1
      have hg' : a.gamma1 t.1*a.gamma2 t.2.1*a.gamma3 t.2.2≠0 := hg
      obtain ⟨h₁₂,h₃⟩ := mul_ne_zero_iff.mp hg'
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₁₂
      have ho₁ : 0<t.1 ∧ Nat.log2 t.1=i.1 := by
        by_contra hh
        exact h₁ (if_neg hh)
      have ho₂ : 0<t.2.1 ∧ Nat.log2 t.2.1=i.2.1 := by
        by_contra hh
        exact h₂ (if_neg hh)
      have ho₃ : 0<t.2.2 ∧ Nat.log2 t.2.2=i.2.2 := by
        by_contra hh
        exact h₃ (if_neg hh)
      have hm₁ : d.gamma1 t.1≠0 := by
        intro hh
        apply h₁
        change (if 0<t.1 ∧ Nat.log2 t.1=i.1 then d.gamma1 t.1 else 0)=0
        rw [if_pos ho₁,hh]
      have hm₂ : d.gamma2 t.2.1≠0 := by
        intro hh
        apply h₂
        change (if 0<t.2.1 ∧ Nat.log2 t.2.1=i.2.1 then d.gamma2 t.2.1 else 0)=0
        rw [if_pos ho₂,hh]
      have hm₃ : d.gamma3 t.2.2≠0 := by
        intro hh
        apply h₃
        change (if 0<t.2.2 ∧ Nat.log2 t.2.2=i.2.2 then d.gamma3 t.2.2 else 0)=0
        rw [if_pos ho₃,hh]
      exact hn (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr (h1 _ hm₁),mem_product.mpr
          ⟨mem_Icc.mpr (h2 _ hm₂),mem_Icc.mpr (h3 _ hm₃)⟩⟩,
        Prod.ext ho₁.2 (Prod.ext ho₂.2 ho₃.2)⟩)
    change a.signedError=∑ t∈R,H t
    calc
      _ = ∑ t∈a.complexFactorLabels,a.complexFactorGamma t*a.discrepancy (complexFactorModulus t) := by
        simp only [MediumAtom.signedError,MediumAtom.complexFactorLabels,
          MediumAtom.complexFactorGamma,complexFactorModulus,sum_product]
      _ = ∑ t∈R,a.complexFactorGamma t*a.discrepancy (complexFactorModulus t) :=
        (sum_subset hsub hzero).symm
      _ = _ := by
        apply sum_congr rfl
        intro t ht
        obtain ⟨hm,he⟩ := mem_filter.mp ht
        obtain ⟨ha,hbc⟩ := mem_product.mp hm
        obtain ⟨hb,hc⟩ := mem_product.mp hbc
        have ho₁ : 0<t.1 ∧ Nat.log2 t.1=i.1 :=
          ⟨(mem_Icc.mp ha).1,congrArg Prod.fst he⟩
        have ho₂ : 0<t.2.1 ∧ Nat.log2 t.2.1=i.2.1 :=
          ⟨(mem_Icc.mp hb).1,congrArg (fun p => p.2.1) he⟩
        have ho₃ : 0<t.2.2 ∧ Nat.log2 t.2.2=i.2.2 :=
          ⟨(mem_Icc.mp hc).1,congrArg (fun p => p.2.2) he⟩
        have hd : a.discrepancy (complexFactorModulus t)=d.discrepancy (complexFactorModulus t) := rfl
        rw [hd]
        simp only [a,MediumAtom.complexFactorGamma,MediumAtom.halfOpenModulusBox,
          if_pos ho₁,if_pos ho₂,if_pos ho₃,H]
  calc
    _ = ∑ i∈B,(d.halfOpenModulusBox i).signedError := by
      simp only [B,sum_product]
    _ = ∑ i∈B,∑ t∈T.filter (fun t => owner t=i),H t := sum_congr rfl (fun i _ => hcell i)
    _ = ∑ t∈T,H t := sum_fiberwise_of_maps_to howner H
    _ = _ := by simp only [T,H,sum_product,MediumAtom.complexFactorGamma,complexFactorModulus]

end
end ImbalancedChen.Part3

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Apply the actual occupied-box licence BEFORE the owner masks. It is
not enough to use cancellation of the unmasked signed sum. A nonzero
masked box supplies a nonzero witness in every unmasked group, so the
original four strict inequalities apply to precisely these lengths. -/
theorem MediumAtom.halfOpenModulusBox_admissible_or_zero
    (d : MediumAtom) (i : ℕ × ℕ × ℕ) (B : ℕ) (sigma kap c0 : ℝ)
    (hlic :
      let a : MediumAtom := { d with
        Q1 := ((2^i.1:ℕ):ℝ)
        Q2 := ((2^i.2.1:ℕ):ℝ)
        Q3 := ((2^i.2.2:ℕ):ℝ) }
      (∃ q∈factorCarrier a.Q1,a.gamma1 q≠0) →
      (∃ q∈factorCarrier a.Q2,a.gamma2 q≠0) →
      (∃ q∈factorCarrier a.Q3,a.gamma3 q≠0) →
      MediumAdmissible B sigma kap c0 a) :
    let b := d.halfOpenModulusBox i
    b.signedError=0 ∨ MediumAdmissible B sigma kap c0 b := by
  intro b
  let a : MediumAtom := { d with
    Q1 := ((2^i.1:ℕ):ℝ)
    Q2 := ((2^i.2.1:ℕ):ℝ)
    Q3 := ((2^i.2.2:ℕ):ℝ) }
  have nonzero {g : ℂ} {P : Prop} [Decidable P] (h : (if P then g else 0)≠0) : g≠0 := by
    intro hz
    exact h (by simp [hz])
  by_cases h1 : ∃ q∈factorCarrier b.Q1,b.gamma1 q≠0
  · by_cases h2 : ∃ q∈factorCarrier b.Q2,b.gamma2 q≠0
    · by_cases h3 : ∃ q∈factorCarrier b.Q3,b.gamma3 q≠0
      · right
        obtain ⟨q1,hq1,hn1⟩ := h1
        obtain ⟨q2,hq2,hn2⟩ := h2
        obtain ⟨q3,hq3,hn3⟩ := h3
        have hh1 : a.gamma1 q1≠0 := nonzero hn1
        have hh2 : a.gamma2 q2≠0 := nonzero hn2
        have hh3 : a.gamma3 q3≠0 := nonzero hn3
        obtain ⟨hU,hV,hQ1,hQ2,hQ3,hx,hlo,hhi,hg1,hg2,hg3,hg4,ha,hr,hb,hγ1,hγ2,hγ3⟩ :=
          hlic ⟨q1,hq1,hh1⟩ ⟨q2,hq2,hh2⟩ ⟨q3,hq3,hh3⟩
        have mask {g : ℂ} {q N : ℕ} {P : Prop} [Decidable P]
            (h : ‖g‖≤1 ∧ (g≠0 → Nat.Coprime q N)) :
            ‖(if P then g else 0)‖≤1 ∧ ((if P then g else 0)≠0 → Nat.Coprime q N) := by
          by_cases hp : P
          · simpa only [if_pos hp] using h
          · simp only [if_neg hp,norm_zero,zero_le_one,ne_eq,not_true_eq_false,false_implies,and_self]
        exact ⟨hU,hV,hQ1,hQ2,hQ3,hx,hlo,hhi,hg1,hg2,hg3,hg4,ha,hr,hb,
          fun q hq => mask (hγ1 q hq),fun q hq => mask (hγ2 q hq),
          fun q hq => mask (hγ3 q hq)⟩
      · left
        unfold MediumAtom.signedError
        apply sum_eq_zero
        intro q1 hq1
        apply sum_eq_zero
        intro q2 hq2
        apply sum_eq_zero
        intro q3 hq3
        have hz : b.gamma3 q3=0 := by by_contra hn; exact h3 ⟨q3,hq3,hn⟩
        rw [hz,mul_zero,zero_mul]
    · left
      unfold MediumAtom.signedError
      apply sum_eq_zero
      intro q1 hq1
      apply sum_eq_zero
      intro q2 hq2
      apply sum_eq_zero
      intro q3 hq3
      have hz : b.gamma2 q2=0 := by by_contra hn; exact h2 ⟨q2,hq2,hn⟩
      rw [hz,mul_zero,zero_mul,zero_mul]
  · left
    unfold MediumAtom.signedError
    apply sum_eq_zero
    intro q1 hq1
    apply sum_eq_zero
    intro q2 hq2
    apply sum_eq_zero
    intro q3 hq3
    have hz : b.gamma1 q1=0 := by by_contra hn; exact h1 ⟨q1,hq1,hn⟩
    rw [hz,zero_mul,zero_mul,zero_mul]

end
end ImbalancedChen.Part3
