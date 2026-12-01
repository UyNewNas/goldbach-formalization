import ImbalancedChen.P5OriginalRestoreStream

/-! F073 sparse certificate. Every code decodes a literal source grid
box. The selected finite sum is a lower bound for the complete source
sum because all omitted integer floors are natural numbers. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators

def decodeRestoreCode (n : ℕ) : RestoreBox :=
  ![n/2097152,(n/16384)%128,(n/128)%128,n%128]

private def encodeRestoreCode (box : RestoreBox) : ℕ :=
  2097152*box 0+16384*box 1+128*box 2+box 3

theorem encode_decodeRestoreCode (n : ℕ) :
    encodeRestoreCode (decodeRestoreCode n) = n := by
  change 2097152*(n/2097152)+16384*(n/16384%128)+
    128*(n/128%128)+n%128=n
  omega

theorem decodeRestoreCode_injective : Function.Injective decodeRestoreCode := by
  intro a b h
  simpa only [encode_decodeRestoreCode] using congrArg encodeRestoreCode h

def validRestoreCode (n : ℕ) : Bool :=
  let b := decodeRestoreCode n
  decide (36≤b 3 ∧ b 3<b 2 ∧ b 2<b 1 ∧ b 1<b 0 ∧ b 0<121)

theorem validRestoreCode_mem (n : ℕ) (h : validRestoreCode n=true) :
    decodeRestoreCode n ∈ sourceGrid := by
  have hc : 36≤decodeRestoreCode n 3 ∧ decodeRestoreCode n 3<decodeRestoreCode n 2 ∧
      decodeRestoreCode n 2<decodeRestoreCode n 1 ∧ decodeRestoreCode n 1<decodeRestoreCode n 0 ∧
      decodeRestoreCode n 0<121 := of_decide_eq_true h
  apply (sourceGrid_mem_iff _).mpr
  refine ⟨hc.1,hc.2.2.2.2,Fin.strictAnti_iff_succ_lt.mpr ?_⟩
  intro i
  fin_cases i
  · exact hc.2.2.2.1
  · exact hc.2.2.1
  · exact hc.2.1

/-- Linear duplicate checking for increasing packed codes. -/
def restoreCodesAbove (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs => decide (a<b) && restoreCodesAbove b bs

private theorem restoreCodesAbove_sound (a : ℕ) (bs : List ℕ)
    (h : restoreCodesAbove a bs=true) :
    (∀ b∈bs,a<b) ∧ bs.Pairwise (·<·) := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
      have hb : a<b ∧ restoreCodesAbove b bs=true := by
        simpa only [restoreCodesAbove,Bool.and_eq_true,decide_eq_true_eq] using h
      obtain ⟨hbound,hpair⟩ := ih b hb.2
      refine ⟨?_,List.pairwise_cons.mpr ⟨hbound,hpair⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hb.1
      · exact hb.1.trans (hbound x hx)

def sparseRestoreCheck (xs : List ℕ) : Bool :=
  restoreCodesAbove 0 xs && xs.all validRestoreCode

def sparseRestoreFloor (xs : List ℕ) : ℕ :=
  (xs.map (fun n => fastBoxFloor (decodeRestoreCode n))).sum

/-- No rejected box is evaluated, and no selected code can contribute
twice. The finite grid membership test is the exact sourceGrid theorem. -/
theorem sparseRestoreFloor_le (xs : List ℕ) (h : sparseRestoreCheck xs=true) :
    sparseRestoreFloor xs ≤ sourceRestoreTotal := by
  classical
  have hh : restoreCodesAbove 0 xs = true ∧ xs.all validRestoreCode = true := by
    simpa only [sparseRestoreCheck, Bool.and_eq_true] using h
  have hn : xs.Nodup := (restoreCodesAbove_sound 0 xs hh.1).2.nodup
  have hsub : xs.toFinset.image decodeRestoreCode ⊆ sourceGrid := by
    intro box hbox
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hbox
    exact validRestoreCode_mem n ((List.all_eq_true.mp hh.2) n (List.mem_toFinset.mp hn))
  rw [sourceRestoreTotal_integer, sparseRestoreFloor, ← List.sum_toFinset _ hn,
    ← Finset.sum_image (f:=fastBoxFloor) decodeRestoreCode_injective.injOn]
  exact Finset.sum_le_sum_of_subset hsub

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

