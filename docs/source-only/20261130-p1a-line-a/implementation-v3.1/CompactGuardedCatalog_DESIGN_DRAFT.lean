import GuardedReaderBinding
import CanonicalRootContract
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
namespace F031V31

def tableKeyGuarded (T : ℕ → Array HistoricNode) (e : ℕ × HistoricNode) : Bool :=
  if e.1 ≤ 32768 then baseTableReadGuarded e
  else decide (e.1 ≤ 196608) &&
    tableReadGuarded (T ((e.1-32769)/128)) ((e.1-32769)%128,e.2)

theorem tableKeyGuarded_sound (T : ℕ → Array HistoricNode)
    (e : ℕ × HistoricNode) (h : tableKeyGuarded T e=true) :
    e.1 ≤ 196608 ∧ tileReader T e.1=e.2 := by
  by_cases hi : e.1 ≤ 32768
  · exact baseTableReadGuarded_sound T e (by simpa only [tableKeyGuarded,if_pos hi] using h)
  · simp only [tableKeyGuarded,if_neg hi,Bool.and_eq_true,decide_eq_true_eq] at h
    let b := (e.1-32769)/128
    let k := (e.1-32769)%128
    obtain ⟨_,hk,hv⟩ := tableReadGuarded_sound (T b) (k,e.2) h.2
    have he : idx b k=e.1 := by unfold idx; dsimp [b,k]; omega
    have hv' : lookup (T b) k=e.2 := by simp [lookup,hv]
    exact ⟨h.1,tableRead_bind T b k e.1 (T b) e.2 hk he rfl hv'⟩

def prefixKeyGuarded (A : ℕ → Array Pair) (e : ℕ × Pair) : Bool :=
  if e.1=163840 then prefixReadGuarded (A 1279) (128,e.2)
  else decide (e.1 < 163840) &&
    prefixReadGuarded (A (e.1/128)) (e.1%128,e.2)

theorem prefixKeyGuarded_sound (A : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (e : ℕ × Pair) (h : prefixKeyGuarded A e=true) :
    e.1 ≤ 163840 ∧ prefixReader A e.1=e.2 := by
  by_cases hi : e.1=163840
  · have hh : prefixReadGuarded (A 1279) (128,e.2)=true := by
      simpa only [prefixKeyGuarded,if_pos hi] using h
    obtain ⟨_,hk,hv⟩ := prefixReadGuarded_sound _ _ hh
    have hv' : (A 1279)[128]?.getD (0,0)=e.2 := by simp [hv]
    exact ⟨by omega,prefixRead_bind A hJoin 1279 128 e.1 (A 1279) e.2
      (by decide) hk (by omega) rfl hv'⟩
  · simp only [prefixKeyGuarded,if_neg hi,Bool.and_eq_true,decide_eq_true_eq] at h
    let b := e.1/128
    let k := e.1%128
    obtain ⟨_,hk,hv⟩ := prefixReadGuarded_sound (A b) (k,e.2) h.2
    have hb : b < 1280 := by dsimp [b]; omega
    have he : 128*b+k=e.1 := by dsimp [b,k]; omega
    have hv' : (A b)[k]?.getD (0,0)=e.2 := by simp [hv]
    exact ⟨by omega,prefixRead_bind A hJoin b k e.1 (A b) e.2 hb hk he rfl hv'⟩

theorem tableCatalogGuarded_sound (T : ℕ → Array HistoricNode)
    (xs : List (ℕ × HistoricNode)) (h : xs.all (tableKeyGuarded T)=true) :
    ∀ e ∈ xs, e.1 ≤ 196608 ∧ tileReader T e.1=e.2 := by
  intro e he
  exact tableKeyGuarded_sound T e ((List.all_eq_true.mp h) e he)

theorem prefixCatalogGuarded_sound (A : ℕ → Array Pair)
    (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary A b)
    (xs : List (ℕ × Pair)) (h : xs.all (prefixKeyGuarded A)=true) :
    ∀ e ∈ xs, e.1 ≤ 163840 ∧ prefixReader A e.1=e.2 := by
  intro e he
  exact prefixKeyGuarded_sound A hJoin e ((List.all_eq_true.mp h) e he)

example : tableKeyGuarded (fun _ => #[]) (32768,initial)=true := by decide +kernel
example : tableKeyGuarded (fun _ => #[]) (32769,initial)=false := by decide +kernel
example : tableKeyGuarded (fun _ => Array.replicate 128 initial) (196609,initial)=false := by decide +kernel
example : prefixKeyGuarded (fun _ => #[]) (163840,(0,0))=false := by decide +kernel
example : prefixKeyGuarded (fun _ => Array.replicate 129 (0,0)) (163841,(0,0))=false := by decide +kernel
example : prefixKeyGuarded (fun _ => Array.replicate 129 (0,0)) (163840,(0,0))=true := by decide +kernel

end F031V31
#print axioms F031V31.tableKeyGuarded_sound
#print axioms F031V31.prefixKeyGuarded_sound
#print axioms F031V31.tableCatalogGuarded_sound
#print axioms F031V31.prefixCatalogGuarded_sound
