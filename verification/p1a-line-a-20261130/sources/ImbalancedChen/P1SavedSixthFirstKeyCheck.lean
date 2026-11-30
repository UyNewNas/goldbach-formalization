import ImbalancedChen.P1HistoricalFifthOriginalByteLiteral

/-! Original saved-sixth NPY first-key scan. The checker reads only
the signed64 first-coordinate column at its original byte offsets.
It does not recompute the 632104 geometry/weight certificates. -/
namespace ImbalancedChen.P1SavedSixthFirstKeyCheck
open P1HistoricalFifthOriginalByteLiteral P1HistoricalFifthSigned64Payload

private theorem drop_encode (n p k : ℕ) :
    (encodeNatLE n p).drop k = encodeNatLE (n-k) (p/256^k) := by
  induction k generalizing n p with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [encodeNatLE]
    | succ n =>
      rw [encodeNatLE,List.drop_succ_cons,ih,Nat.succ_sub_succ_eq_sub,
        Nat.div_div_eq_div_mul,pow_succ,mul_comm 256]

private theorem take_encode (n p k : ℕ) :
    (encodeNatLE n p).take k = encodeNatLE (min n k) p := by
  induction k generalizing n p with
  | zero => simp [encodeNatLE]
  | succ k ih =>
    cases n with
    | zero => simp [encodeNatLE]
    | succ n =>
      rw [encodeNatLE,List.take_succ_cons,ih]
      simp only [Nat.succ_min_succ,encodeNatLE]

private theorem encode_mod (n p : ℕ) :
    encodeNatLE n (p % 256^n) = encodeNatLE n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,mul_comm (256^n) 256]
    simp only [encodeNatLE,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,ih]

private theorem decode_eight (n p k : ℕ) (h : k+8 ≤ n) :
    unsignedLE (((encodeNatLE n p).drop k).take 8) = p/256^k % 256^8 := by
  rw [drop_encode,take_encode,min_eq_right (by omega : 8 ≤ n-k)]
  rw [←encode_mod 8 (p/256^k)]
  exact unsignedLE_encodeNatLE 8 _ (Nat.mod_lt _ (by decide))

/-- The first-coordinate key begins at byte 136 of the original NPY,
then advances by exactly 88 bytes. -/
def firstKey (o : ℕ) : ℕ :=
  if o ≤ 136 then 136-o else (48+88-o%88)%88

private theorem key_in_scan (o n k : ℕ)
    (hk : k+8 ≤ n) (hstart : 136 ≤ o+k) (hmod : (o+k)%88=48) :
    ∃ j < n/88+1, k = firstKey o+88*j := by
  have H : firstKey o ≤ k ∧ (k-firstKey o)%88=0 := by
    unfold firstKey
    split_ifs with ho <;> omega
  refine ⟨(k-firstKey o)/88,by omega,by omega⟩

/-- Scan the exact packed unsigned64 word. The bound 77 is sufficient
for the original grid400 upper endpoint 78/400 < mu. -/
def checkBlock (o n p : ℕ) : Bool :=
  (n%8 == 0) && ((List.range (n/88+1)).all fun j =>
    let k := firstKey o + 88*j
    if k+8 ≤ n then decide (p/256^k % 256^8 ≤ 77) else true)

def checkTree : ByteLiteral → ℕ → Bool
  | .empty, _ => true
  | .block n p, o => checkBlock o n p
  | .node l r, o => checkTree l o && checkTree r (o+l.byteLength)

/-- Soundness is expressed on the original sequential byte slice,
not on a separately generated list of first-coordinate values. -/
def Valid (x : ByteLiteral) (o : ℕ) : Prop :=
  x.byteLength % 8 = 0 ∧ ∀ k : ℕ, k+8 ≤ x.byteLength →
    k%8 = 0 → 136 ≤ o+k → (o+k)%88 = 48 →
    unsignedLE ((x.bytes.drop k).take 8) ≤ 77

private theorem bytes_append (l r : ByteLiteral) :
    (ByteLiteral.node l r).bytes = l.bytes ++ r.bytes := by
  have H (x : ByteLiteral) (xs : List ℕ) : x.prependBytes xs = x.bytes ++ xs := by
    induction x generalizing xs with
    | empty => rfl
    | block n v => simp [ByteLiteral.prependBytes,ByteLiteral.bytes]
    | node a b ia ib =>
      change a.prependBytes (b.prependBytes xs) = a.prependBytes (b.prependBytes []) ++ xs
      rw [ia (b.prependBytes xs),ib xs,ia (b.prependBytes []),ib []]
      simp [List.append_assoc]
  change l.prependBytes (r.prependBytes []) = _
  exact H l _

theorem valid_node {l r : ByteLiteral} {o : ℕ}
    (hl : Valid l o) (hr : Valid r (o+l.byteLength)) :
    Valid (.node l r) o := by
  obtain ⟨hla,hL⟩ := hl
  obtain ⟨hra,hR⟩ := hr
  refine ⟨by simp only [ByteLiteral.byteLength]; omega,?_⟩
  intro k hk ha hs hm
  change k+8 ≤ l.byteLength+r.byteLength at hk
  rw [bytes_append]
  by_cases h : k < l.byteLength
  · have h8 : k+8 ≤ l.byteLength := by omega
    rw [List.drop_append_of_le_length (by rw [ByteLiteral.bytes_length]; omega),
      List.take_append_of_le_length (by rw [List.length_drop,ByteLiteral.bytes_length]; omega)]
    exact hL k h8 ha hs hm
  · have hle : l.byteLength ≤ k := by omega
    rw [List.drop_append,ByteLiteral.bytes_length,
      List.drop_eq_nil_of_le (by rw [ByteLiteral.bytes_length]; exact hle),List.nil_append]
    exact hR (k-l.byteLength) (by omega) (by omega) (by omega) (by omega)

theorem checkTree_sound (x : ByteLiteral) (o : ℕ) (h : checkTree x o = true) :
    Valid x o := by
  induction x generalizing o with
  | empty => exact ⟨rfl,by intro k hk; simp [ByteLiteral.byteLength] at hk⟩
  | block n p =>
    have hh : (n%8 == 0) = true ∧
      ((List.range (n/88+1)).all fun j =>
        let k := firstKey o+88*j
        if k+8 ≤ n then decide (p/256^k % 256^8 ≤ 77) else true) = true :=
      Bool.and_eq_true_iff.mp h
    refine ⟨by simpa [ByteLiteral.byteLength] using hh.1,?_⟩
    intro k hk ha hs hm
    change k+8 ≤ n at hk
    obtain ⟨j,hj,he⟩ := key_in_scan o n k hk hs hm
    have H := List.all_eq_true.mp hh.2 j (List.mem_range.mpr hj)
    dsimp only at H
    rw [←he,if_pos hk] at H
    change unsignedLE (((encodeNatLE n p ++ []).drop k).take 8) ≤ 77
    rw [List.append_nil,decode_eight n p k hk]
    exact of_decide_eq_true H
  | node l r il ir =>
    have H : checkTree l o = true ∧ checkTree r (o+l.byteLength) = true :=
      Bool.and_eq_true_iff.mp h
    exact valid_node (il o H.1) (ir _ H.2)

end ImbalancedChen.P1SavedSixthFirstKeyCheck
