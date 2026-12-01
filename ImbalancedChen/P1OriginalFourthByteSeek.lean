import ImbalancedChen.P1HistoricalFifthOriginalByteLiteral

/-!
A verified layout supplies each left subtree size from the total byte
length. Seeking follows only subtrees intersecting the requested window.
-/
namespace ImbalancedChen.P1OriginalFourthByteSeek

open P1HistoricalFifthOriginalByteLiteral
open P1HistoricalFifthSigned64Payload

def splitLength (size : ℕ) : ℕ := 2 ^ (size - 1).log2

/-- The split sizes and block sizes agree with the actual tree. Packed
byte values play no role in this shape check. -/
def layoutCheck : ByteLiteral → ℕ → Bool
  | .empty, size => decide (0 = size)
  | .block n _, size => decide (n = size)
  | .node l r, size =>
    let cut := splitLength size
    decide (cut ≤ size) && (layoutCheck l cut && layoutCheck r (size - cut))

private theorem layout_children {l r : ByteLiteral} {size : ℕ}
    (h : layoutCheck (.node l r) size = true) :
    splitLength size ≤ size ∧ layoutCheck l (splitLength size) = true ∧
      layoutCheck r (size - splitLength size) = true := by
  have hc := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hc.1, Bool.and_eq_true_iff.mp hc.2⟩

theorem layout_length (tree : ByteLiteral) (size : ℕ)
    (h : layoutCheck tree size = true) : tree.byteLength = size := by
  induction tree generalizing size with
  | empty => exact of_decide_eq_true h
  | block n p => exact of_decide_eq_true h
  | node l r il ir =>
    obtain ⟨hcut, hl, hr⟩ := layout_children h
    rw [ByteLiteral.byteLength, il _ hl, ir _ hr]
    omega

private theorem bytes_append (left right : ByteLiteral) :
    (ByteLiteral.node left right).bytes = left.bytes ++ right.bytes := by
  have h (tree : ByteLiteral) (tail : List ℕ) :
      tree.prependBytes tail = tree.bytes ++ tail := by
    induction tree generalizing tail with
    | empty => rfl
    | block n packed => simp [ByteLiteral.prependBytes, ByteLiteral.bytes]
    | node l r il ir =>
      change l.prependBytes (r.prependBytes tail) =
        l.prependBytes (r.prependBytes []) ++ tail
      rw [il (r.prependBytes tail), ir tail, il (r.prependBytes []), ir []]
      simp [List.append_assoc]
  change left.prependBytes (right.prependBytes []) = _
  exact h left _

private theorem splitLength_pow (depth : ℕ) :
    splitLength (2 ^ (depth + 1)) = 2 ^ depth := by
  have hpos : 0 < (2 : ℕ) ^ depth := by positivity
  have he : (2 : ℕ) ^ (depth + 1) = 2 ^ depth * 2 := by rw [Nat.pow_succ]
  have hne : (2 : ℕ) ^ (depth + 1) - 1 ≠ 0 := by rw [he]; omega
  have hlog : ((2 : ℕ) ^ (depth + 1) - 1).log2 = depth :=
    (Nat.log2_eq_iff hne).mpr (by rw [he]; omega)
  simp only [splitLength, hlog]

/-- Fully occupied subtrees use the known common depth. The verifier
therefore only reads the constructor and byte count at each leaf. -/
private def full256 : ℕ → ByteLiteral → Bool
  | 0, .block n _ => decide (n = 256)
  | depth + 1, .node l r => full256 depth l && full256 depth r
  | _, _ => false

private theorem full256_sound (depth : ℕ) (tree : ByteLiteral)
    (h : full256 depth tree = true) : layoutCheck tree (2 ^ (depth + 8)) = true := by
  induction depth generalizing tree with
  | zero =>
    cases tree with
    | empty => contradiction
    | node => contradiction
    | block n p => exact h
  | succ depth ih =>
    cases tree with
    | empty => contradiction
    | block => contradiction
    | node l r =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      have hpow : (2 : ℕ) ^ (depth + 1 + 8) = 2 ^ (depth + 8) * 2 := by
        rw [show depth + 1 + 8 = (depth + 8) + 1 by omega, Nat.pow_succ]
      have hsplit : splitLength (2 ^ (depth + 1 + 8)) = 2 ^ (depth + 8) := by
        rw [show depth + 1 + 8 = (depth + 8) + 1 by omega, splitLength_pow]
      have hrest : (2 : ℕ) ^ (depth + 1 + 8) - 2 ^ (depth + 8) = 2 ^ (depth + 8) := by
        rw [hpow]
        omega
      have hle : (2 : ℕ) ^ (depth + 8) ≤ 2 ^ (depth + 1 + 8) := by
        rw [hpow]
        omega
      simp only [layoutCheck, hsplit, hrest, ih l hl, ih r hr, hle, decide_true, Bool.and_self]

/-- Only the partially occupied right spine computes logarithms. The
left siblings are certified by their perfect 256-byte-block layout. -/
def fastLayoutCheck : ByteLiteral → ℕ → Bool
  | .empty, size => decide (0 = size)
  | .block n _, size => decide (n = size)
  | .node l r, size =>
    let depth := (size - 1).log2
    let cut := 2 ^ depth
    decide (8 ≤ depth) &&
      (decide (cut ≤ size) && (full256 (depth - 8) l && fastLayoutCheck r (size - cut)))

theorem fastLayoutCheck_sound (tree : ByteLiteral) (size : ℕ)
    (h : fastLayoutCheck tree size = true) : layoutCheck tree size = true := by
  induction tree generalizing size with
  | empty => exact h
  | block => exact h
  | node l r _ ir =>
    let depth := (size - 1).log2
    change (decide (8 ≤ depth) &&
      (decide (2 ^ depth ≤ size) &&
        (full256 (depth - 8) l && fastLayoutCheck r (size - 2 ^ depth)))) = true at h
    obtain ⟨hdepth, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp hrest
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hs
    have hdepth' : 8 ≤ depth := of_decide_eq_true hdepth
    have hpow : depth - 8 + 8 = depth := by omega
    have hL := full256_sound (depth - 8) l hl
    rw [hpow] at hL
    exact Bool.and_eq_true_iff.mpr ⟨hc, Bool.and_eq_true_iff.mpr ⟨hL, ir _ hr⟩⟩

noncomputable def seek : ByteLiteral → ℕ → ℕ → ℕ → List ℕ
  | .empty, _, _, _ => []
  | .block n packed, _, start, count => ((encodeNatLE n packed).drop start).take count
  | .node l r, size, start, count =>
    let cut := splitLength size
    if cut ≤ start then seek r (size - cut) (start - cut) count
    else if count ≤ cut - start then seek l cut start count
    else seek l cut start (cut - start) ++ seek r (size - cut) 0 (count - (cut - start))

theorem seek_eq (tree : ByteLiteral) (size start count : ℕ)
    (h : layoutCheck tree size = true) :
    seek tree size start count = (tree.bytes.drop start).take count := by
  induction tree generalizing size start count with
  | empty => simp [seek, ByteLiteral.bytes, ByteLiteral.prependBytes]
  | block n packed => simp [seek, ByteLiteral.bytes, ByteLiteral.prependBytes]
  | node l r il ir =>
    obtain ⟨_, hl, hr⟩ := layout_children h
    have hlen : l.bytes.length = splitLength size :=
      l.bytes_length.trans (layout_length l _ hl)
    have hdrop : (l.bytes.drop start).length = splitLength size - start := by
      rw [List.length_drop, hlen]
    rw [seek, bytes_append]
    split_ifs with hstart hcount
    · have hnil : l.bytes.drop start = [] :=
        List.drop_eq_nil_of_le (by rw [hlen]; exact hstart)
      rw [ir _ _ _ hr, List.drop_append, hnil, List.nil_append, hlen]
    · rw [il _ _ _ hl, List.drop_append_of_le_length (by rw [hlen]; omega),
        List.take_append_of_le_length (by rw [hdrop]; exact hcount)]
    · rw [il _ _ _ hl, ir _ _ _ hr, List.drop_zero,
        List.drop_append_of_le_length (by rw [hlen]; omega), List.take_append, hdrop]
      have hleft : (l.bytes.drop start).take (splitLength size - start) = l.bytes.drop start :=
        List.take_of_length_le (by rw [hdrop])
      have hright : (l.bytes.drop start).take count = l.bytes.drop start :=
        List.take_of_length_le (by rw [hdrop]; omega)
      rw [hleft, hright]

end ImbalancedChen.P1OriginalFourthByteSeek
