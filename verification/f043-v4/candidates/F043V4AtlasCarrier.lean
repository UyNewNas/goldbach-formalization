import ImbalancedChen.F043V4AtlasRowDictionary

/-!
F043.11.rev1. SOURCE CANDIDATE.
Extract the actual fullEval carrier, not a hypothetical rectangle
family. This is a finite support dictionary; no rearrangement of
the signed HB weights or Fourier integration is claimed here.
-/
namespace ImbalancedChen.P5Z.F043V4AtlasCarrier
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen
open PerGroupIntegerHBAtlasPushforward
open HBRightClosedDyadicRoles (Block Owns)
open ActualHBDyadicOccurrenceFamily (blockWords blockWords_spec)
open ActualRoughHeathBrownWords (Role roles roles_length roughTupleWeight)
open ActualHBPostModulusLogCutoff (hbSlots completeProduct)
open OrderedFactorTupleRectangleReindex
open AllGroupOrderedRectangleReindex (fullEval)
open F043V4AtlasRowDictionary
open P4BUpperPairOrderedRowGeometry (roughTupleWeight_ofFn)
open ActualHBMediumBranchPartition (firstMedium)

/-- The recursive carrier uses EXACTLY the three nested ranges of
fullEval, with the original chart index consumed before its tail. -/
def carrier : List ℕ → Finset (List Row)
  | [] => {[]}
  | cj::js => (Finset.range 3).biUnion fun j =>
      (blockWords (hbCap cj) (2*(j+1))).biUnion fun bs =>
        (rectangle (blockVector (2*(j+1)) bs)).biUnion fun n =>
          (carrier js).image fun rs =>
            ({order := j, blocks := bs, factors := List.ofFn n} : Row)::rs

def RowValid (r : Row) : Prop :=
  r.order<3 ∧ r.factors.length=2*(r.order+1) ∧
    r.blocks.length=r.factors.length ∧ List.Forall₂ Owns r.blocks r.factors

theorem carrier_cons_intro {cj : ℕ} {js : List ℕ} {j : ℕ}
    {bs : List Block} {n : Fin (2*(j+1)) → ℕ} {rs : List Row}
    (hj : j∈Finset.range 3) (hb : bs∈blockWords (hbCap cj) (2*(j+1)))
    (hn : n∈rectangle (blockVector (2*(j+1)) bs)) (hr : rs∈carrier js) :
    ({order:=j,blocks:=bs,factors:=List.ofFn n} : Row)::rs ∈ carrier (cj::js) := by
  exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr
    ⟨bs,hb,Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_image.mpr ⟨rs,hr,rfl⟩⟩⟩⟩

/-- Actual membership proves rank and all positional ownership conditions. -/
theorem carrier_valid : ∀ js : List ℕ, ∀ rs∈carrier js,
    rs.length=js.length ∧ ∀ r∈rs,RowValid r := by
  intro js
  induction js with
  | nil =>
    intro rs h
    have he : rs=[] := by simpa [carrier] using h
    subst rs
    simp
  | cons cj js ih =>
    intro rows h
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨bs,hbs,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨n,hn,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨rs,hrs,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hlen,hvalid⟩ := ih rs hrs
    have hb := (blockWords_spec (hbCap cj) _ bs hbs).1
    have ho : List.Forall₂ Owns bs (List.ofFn n) :=
      (owns_word_iff hb (List.length_ofFn n)).mpr
        (by simpa only [wordVector_ofFn] using (mem_rectangle _ _).mp hn)
    refine ⟨by simp [hlen],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with he | hr
    · subst r
      exact ⟨Finset.mem_range.mp hj,List.length_ofFn n,by simpa using hb,ho⟩
    · exact hvalid r hr

/-- The actual fullEval functional depends only on its actual recursive
carrier. Proved directly from the original nested sums. -/
theorem fullEval_congr_carrier (chi : ℝ → ℝ) (Z : ℝ) :
    ∀ (js : List ℕ) (F G : List Row → ℂ),
      (∀ rs∈carrier js,F rs=G rs) →
      fullEval chi Z js F = fullEval chi Z js G := by
  intro js
  induction js with
  | nil =>
    intro F G h
    exact h [] (by simp [carrier])
  | cons cj js ih =>
    intro F G h
    simp only [fullEval]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    apply Finset.sum_congr rfl
    intro bs hb
    apply Finset.sum_congr rfl
    intro n hn
    congr 2
    apply ih
    intro rs hrs
    exact h _ (carrier_cons_intro hj hb hn hrs)

theorem actual_carrier_rectangle {js : List ℕ} {rs : List Row}
    (h : rs∈carrier js) :
    factors rs ∈ rectangle (blocks rs) :=
  factors_mem_rectangle rs (fun r hr =>
    ⟨((carrier_valid js rs h).2 r hr).2.2.1,
      ((carrier_valid js rs h).2 r hr).2.2.2⟩)

theorem actual_carrier_dimension {js : List ℕ} {rs : List Row}
    (h : rs∈carrier js) : size rs≤6*js.length := by
  obtain ⟨hlen,hv⟩ := carrier_valid js rs h
  rw [←hlen]
  exact size_le_six_rank rs (fun r hr => ⟨(hv r hr).1,(hv r hr).2.1⟩)

/-- The original first-medium test sees the very same ordered blocks. -/
theorem actual_carrier_firstMedium {js : List ℕ} {rs : List Row}
    (h : rs∈carrier js) (lo hi : ℝ) :
    firstMedium lo hi (List.ofFn (blocks rs)) =
      firstMedium lo hi (rs.flatMap Row.blocks) := by
  rw [blocks_ofFn rs (fun r hr => ((carrier_valid js rs h).2 r hr).2.2.1)]

/-- Original role list, including repeated Mobius/log/one roles. -/
theorem rowRole_ofFn : ∀ rs : List Row, (∀ r∈rs,RowValid r) →
    List.ofFn (rowRole rs) = rs.flatMap (fun r => roles r.order) := by
  intro rs
  induction rs with
  | nil => intro h; simp [rowRole]
  | cons r rs ih =>
    intro h
    have hr := (h r (by simp)).2.1
    have hhead : List.ofFn (fun i : Fin r.factors.length =>
        (roles r.order).getD i.val .mobius) = roles r.order := by
      apply List.ext_getElem
      · rw [List.length_ofFn,roles_length,hr]
      · intro i hi hj
        simp only [List.getElem_ofFn]
        exact List.getD_eq_getElem _ _ hj
    rw [rowRole,List.ofFn_fin_append,hhead,
      ih (fun q hq => h q (List.mem_cons_of_mem r hq))]
    rfl

/-- Independent real chart cutoff for every occurrence of every row. -/
theorem cutoffs_ofFn : ∀ (rs : List Row) (js : List ℕ),
    rs.length=js.length →
    List.ofFn (cutoffs rs js) =
      (rs.zip js).flatMap (fun p => List.replicate p.1.factors.length (hbCutoff p.2)) := by
  intro rs
  induction rs with
  | nil => intro js h; simp [cutoffs]
  | cons r rs ih =>
    intro js h
    cases js with
    | nil => simp at h
    | cons cj js =>
      rw [cutoffs,List.ofFn_fin_append]
      simp only [List.getD_cons_zero,List.tail_cons,List.zip_cons_cons,List.flatMap_cons]
      rw [ih js (by simpa using h)]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hj; simp

/-- The exact original per-row HB factor weight, with no permutation
factor, is the product of the flattened ordered occurrence weights. -/
def originalRowWeight (Z : ℝ) : List Row → List ℕ → ℂ
  | [],[] => 1
  | r::rs,cj::js => roughTupleWeight Z (hbCutoff cj) (roles r.order) r.factors *
      originalRowWeight Z rs js
  | _,_ => 0

theorem originalRowWeight_eq_hbSlots (Z : ℝ) :
    ∀ (rs : List Row) (js : List ℕ), rs.length=js.length →
      (∀ r∈rs,RowValid r) →
      originalRowWeight Z rs js = hbSlots Z (cutoffs rs js) (rowRole rs) (factors rs) := by
  intro rs
  induction rs with
  | nil =>
    intro js h hv
    have he : js=[] := List.length_eq_zero.mp h.symm
    subst js
    simp [originalRowWeight,hbSlots,size]
  | cons r rs ih =>
    intro js h hv
    cases js with
    | nil => simp at h
    | cons cj js =>
      have hr := (hv r (by simp)).2.1
      let a : Fin r.factors.length → Role :=
        fun i => (roles r.order).getD i.val .mobius
      let b : Fin r.factors.length → ℕ := fun i => r.factors.get i
      have ha : List.ofFn a=roles r.order := by
        apply List.ext_getElem
        · simp [hr,roles_length]
        · intro i hi hj
          simp only [List.getElem_ofFn,a]
          exact List.getD_eq_getElem _ _ hj
      have hb : List.ofFn b=r.factors := by
        apply List.ext_getElem
        · simp
        · intro i hi hj; simp [b]
      rw [originalRowWeight,←ha,←hb,roughTupleWeight_ofFn,
        ih js (by simpa using h) (fun q hq => hv q (List.mem_cons_of_mem r hq))]
      rw [hbSlots,cutoffs,rowRole,factors,Fin.prod_univ_add]
      simp only [Fin.append_left,Fin.append_right,List.getD_cons_zero,List.tail_cons]
      rfl

#print axioms carrier_cons_intro
#print axioms carrier_valid
#print axioms fullEval_congr_carrier
#print axioms actual_carrier_rectangle
#print axioms actual_carrier_dimension
#print axioms actual_carrier_firstMedium
#print axioms rowRole_ofFn
#print axioms cutoffs_ofFn
#print axioms originalRowWeight_eq_hbSlots
end
end ImbalancedChen.P5Z.F043V4AtlasCarrier
