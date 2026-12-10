import PointPrefixProvider

/-! DESIGN DRAFT ONLY. Source proof bodies copied from the pinned historical
CheckedRows blob 2115cd428b51b909c9c07432aaf40be85a54b431.
Not compiled or accepted. No concrete production data. -/
namespace F031V31
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows

theorem endpoint_congr_local (a b : Reader) (i : ℕ) (hi : i ≤ 163840)
    (h : a (32768+i)=b (32768+i)) :
    endpointWith a i=endpointWith b i := by
  unfold endpointWith pointWith
  have hn : ¬(32768+(i:ℤ)>12*16384) := by omega
  by_cases hz : 32768+(i:ℤ)≤2*16384
  · simp only [if_pos hz]
  · simp only [if_neg hz,if_neg hn,numerator]
    have hq : queryIndex 16384 (32768+(i:ℤ)) 16384=32768+i := by
      unfold queryIndex
      omega
    have hr : queryResidual 16384 (32768+(i:ℤ)) 16384=0 := by
      unfold queryResidual
      omega
    simp only [hq,hr,h,if_true]

theorem midpoint_congr_local (a b : Reader) (i : ℕ) (hi : i < 163840)
    (h0 : a (32768+i)=b (32768+i))
    (h1 : a (32768+i+1)=b (32768+i+1)) :
    midWith a i=midWith b i := by
  unfold midWith pointWith
  have hz : ¬(65537+2*(i:ℤ)≤2*32768) := by omega
  have hn : ¬(65537+2*(i:ℤ)>12*32768) := by omega
  simp only [if_neg hz,if_neg hn,numerator]
  have hq : queryIndex 16384 (65537+2*(i:ℤ)) 32768=32768+i := by
    unfold queryIndex
    omega
  have hr : queryResidual 16384 (65537+2*(i:ℤ)) 32768=16384 := by
    unfold queryResidual
    omega
  simp only [hq,hr,if_neg (by norm_num : (16384:ℤ)≠0),h0,h1]

theorem advance_congr_local (a b : Reader) (i : ℕ) (hi : i < 163840)
    (h0 : a (32768+i)=b (32768+i))
    (h1 : a (32768+i+1)=b (32768+i+1)) (p : ℤ × ℤ) :
    advance a i p=advance b i p := by
  unfold advance
  rw [endpoint_congr_local a b i hi.le h0,endpoint_congr_local a b (i+1) (by omega)
      (by simpa only [Nat.add_assoc] using h1),midpoint_congr_local a b i hi h0 h1]


-- Use a bounded reader with only the two actual values.
def localPairReader (i : ℕ) (u v : HistoricNode) : Reader :=
  fun j => if j = 32768+i then u else v

def localAdvance (i : ℕ) (p : Pair) (u v : HistoricNode) : Pair :=
  advance (localPairReader i u v) i p

theorem localAdvance_bind (r : Reader) (i : ℕ) (hi : i < 163840)
    (p : Pair) (u v : HistoricNode)
    (hu : r (32768+i)=u) (hv : r (32768+i+1)=v) :
    advance r i p = localAdvance i p u v := by
  unfold localAdvance
  apply advance_congr_local r (localPairReader i u v) i hi _ _ p
  · simpa [localPairReader] using hu
  · have hn : 32768+i+1 ≠ 32768+i := by omega
    simpa [localPairReader, hn] using hv

-- This function is the local finite check; actual bindings are explicit.
def prefixCellCheck (i : ℕ) (p q : Pair) (u v : HistoricNode) : Bool :=
  decide (q = localAdvance i p u v)

theorem prefixCellCheck_sound (r : Reader) (a : ℕ → Pair) (i : ℕ)
    (hi : i < 163840) (p q : Pair) (u v : HistoricNode)
    (hp : a i=p) (hq : a (i+1)=q)
    (hu : r (32768+i)=u) (hv : r (32768+i+1)=v)
    (hc : prefixCellCheck i p q u v=true) :
    a (i+1)=advance r i (a i) := by
  have he : q=localAdvance i p u v := of_decide_eq_true hc
  rw [hp,hq,localAdvance_bind r i hi p u v hu hv]
  exact he

end F031V31
#print axioms F031V31.endpoint_congr_local
#print axioms F031V31.midpoint_congr_local
#print axioms F031V31.advance_congr_local
#print axioms F031V31.localAdvance_bind
#print axioms F031V31.prefixCellCheck_sound
